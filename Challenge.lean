module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Tactic

@[expose] public section

structure RootedPhylogeneticTree {α : Type*} [DecidableEq α] (leaves : Finset α) where
  clusters : Finset (Finset α)
  root_mem : leaves ∈ clusters
  empty_notMem : ∅ ∉ clusters
  cluster_subset : ∀ C ∈ clusters, C ⊆ leaves
  singleton_mem : ∀ a ∈ leaves, {a} ∈ clusters
  laminar : ∀ A ∈ clusters, ∀ B ∈ clusters, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

namespace RootedPhylogeneticTree

def mapClusters {α β : Type*} (e : α ↪ β) (clusters : Finset (Finset α)) :
    Finset (Finset β) :=
  clusters.map (Finset.mapEmbedding e).toEmbedding

def IsBinary {α : Type*} [DecidableEq α] {leaves : Finset α}
    (T : RootedPhylogeneticTree leaves) : Prop :=
  ∀ A ∈ T.clusters, 1 < A.card →
    ∃ B ∈ T.clusters, ∃ C ∈ T.clusters, Disjoint B C ∧ B ∪ C = A ∧
      ∀ D ∈ T.clusters, D ⊂ A → D ⊆ B ∨ D ⊆ C

def restrictClusters {α : Type*} [DecidableEq α] {leaves : Finset α}
    (T : RootedPhylogeneticTree leaves) (S : Finset α) : Finset (Finset α) :=
  (T.clusters.image fun C ↦ C ∩ S).erase ∅

end RootedPhylogeneticTree

open RootedPhylogeneticTree

structure Tanglegram (α : Type*) [Fintype α] [DecidableEq α] where
  left : RootedPhylogeneticTree (Finset.univ : Finset α)
  right : RootedPhylogeneticTree (Finset.univ : Finset α)
  left_binary : left.IsBinary
  right_binary : right.IsBinary

namespace Tanglegram

variable {α : Type*} [Fintype α] [DecidableEq α]

def Isomorphic (T U : Tanglegram α) : Prop :=
  ∃ e : Equiv.Perm α,
    mapClusters e.toEmbedding T.left.clusters = U.left.clusters ∧
    mapClusters e.toEmbedding T.right.clusters = U.right.clusters

def CardIsomorphic (T U : Tanglegram α) (a b : α) : Prop :=
  ∃ e : Equiv.Perm α, e a = b ∧
    mapClusters e.toEmbedding (T.left.restrictClusters (Finset.univ.erase a)) =
      U.left.restrictClusters (Finset.univ.erase b) ∧
    mapClusters e.toEmbedding (T.right.restrictClusters (Finset.univ.erase a)) =
      U.right.restrictClusters (Finset.univ.erase b)

def HasSameMultideck (T U : Tanglegram α) : Prop :=
  ∃ e : Equiv.Perm α, ∀ a, T.CardIsomorphic U a (e a)

end Tanglegram

namespace TanglegramReconstruction

abbrev Tree (α : Type*) [Fintype α] [DecidableEq α] :=
  RootedPhylogeneticTree (Finset.univ : Finset α)

abbrev cut {α : Type*} [Fintype α] [DecidableEq α] (T : Tree α) (a : α) :=
  T.restrictClusters (Finset.univ.erase a)

def Aligned {α : Type*} [Fintype α] [DecidableEq α] (T U : Tanglegram α) (e : Equiv.Perm α) (a : α) : Prop :=
  mapClusters e.toEmbedding (cut T.left a) = cut U.left (e a) ∧
  mapClusters e.toEmbedding (cut T.right a) = cut U.right (e a)

end TanglegramReconstruction

namespace TanglegramReconstruction

theorem six_collision :
    ∃ T U : Tanglegram (Fin 6),
      ¬ T.Isomorphic U ∧ T.HasSameMultideck U ∧
      ∃ p q : Equiv.Perm (Fin 6), ∀ a, Aligned T U p a ∨ Aligned T U q a := by
  sorry

theorem seven_overlap :
    ∃ T U : Tanglegram (Fin 7),
      ¬ T.Isomorphic U ∧ ¬ T.HasSameMultideck U ∧
      ∃ p : Equiv.Perm (Fin 7), ∀ a, a ≠ 6 → T.CardIsomorphic U a (p a) := by
  sorry

theorem threshold_lower_bound (N : ℕ)
    (h : ∀ n ≥ N, ∀ T U : Tanglegram (Fin n),
      T.HasSameMultideck U → T.Isomorphic U) :
    7 ≤ N := by
  sorry

end TanglegramReconstruction
