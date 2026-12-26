module

public import TanglegramMultideckThreshold.Defs

@[expose] public section

open RootedPhylogeneticTree

namespace TanglegramReconstruction

variable {α : Type*} [Fintype α] [DecidableEq α]

def Carries (e : Equiv.Perm α) (F G : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, A.map e.toEmbedding ∈ G

theorem point_map (e : Equiv.Perm α) (A : Finset α) (x : α) :
    e x ∈ A.map e.toEmbedding ↔ x ∈ A := by
  rw [Finset.mem_map]
  constructor
  · rintro ⟨y, hy, h⟩
    exact (e.injective h) ▸ hy
  · intro hx
    exact ⟨x, hx, rfl⟩

theorem map_criterion (e : Equiv.Perm α) (F G : Finset (Finset α)) :
    mapClusters e.toEmbedding F = G ↔ Carries e F G ∧ Carries e.symm G F := by
  have undo (p : Equiv.Perm α) (A : Finset α) :
      (A.map p.toEmbedding).map p.symm.toEmbedding = A := by
    ext x
    have h := point_map p.symm (A.map p.toEmbedding) (p x)
    rw [p.symm_apply_apply, point_map] at h
    exact h
  unfold mapClusters
  constructor
  · intro h
    subst G
    refine ⟨fun A hA => Finset.mem_map.mpr ⟨A, hA, rfl⟩, fun B hB => ?_⟩
    obtain ⟨A, hA, rfl⟩ := Finset.mem_map.mp hB
    change (A.map e.toEmbedding).map e.symm.toEmbedding ∈ F
    rwa [undo]
  · rintro ⟨hf, hb⟩
    apply Finset.Subset.antisymm
    · intro B hB
      obtain ⟨A, hA, rfl⟩ := Finset.mem_map.mp hB
      exact hf A hA
    · intro B hB
      exact Finset.mem_map.mpr ⟨B.map e.symm.toEmbedding, hb B hB, undo e.symm B⟩

theorem cut_mem (T : Tree α) (a : α) (A : Finset α) :
    A ∈ cut T a ↔ A.Nonempty ∧ ∃ C ∈ T.clusters, C.erase a = A := by
  have eq (C : Finset α) : C ∩ Finset.univ.erase a = C.erase a := by
    ext x; simp [and_comm]
  simp only [cut, restrictClusters, Finset.mem_erase, Finset.mem_image,
    eq, Finset.nonempty_iff_ne_empty]

theorem lift_cluster (T U : Tree α) (e : Equiv.Perm α)
    (a : α) (h : Carries e (cut T a) (cut U (e a)))
    (A : Finset α) (hA : A ∈ T.clusters) (hne : (A.erase a).Nonempty) :
    ∃ B ∈ U.clusters, ∀ z, z ≠ a → (e z ∈ B ↔ z ∈ A) := by
  have ha := (cut_mem T a (A.erase a)).mpr ⟨hne, A, hA, rfl⟩
  obtain ⟨_, B, hB, heq⟩ := (cut_mem U (e a) _).mp (h _ ha)
  refine ⟨B, hB, fun z hz => ?_⟩
  have h' := point_map e (A.erase a) z
  rw [← heq] at h'
  simpa [hz] using h'

/-- Under an aligned deletion `a`, any subcluster avoiding `a` inside a broken ancestor
cluster of `a` is carried intact into `U`. -/
theorem subcluster_intact_of_notMem (T U : Tree α) (e : Equiv.Perm α) (a : α)
    (h : Carries e (cut T a) (cut U (e a)))
    {A D : Finset α} (hA : A ∈ T.clusters) (hD : D ∈ T.clusters)
    (hsub : D ⊆ A) (haA : a ∈ A) (haD : a ∉ D)
    (hmissA : A.map e.toEmbedding ∉ U.clusters) :
    D.map e.toEmbedding ∈ U.clusters := by
  by_contra hmissD
  obtain ⟨x, hxD⟩ := Finset.nonempty_iff_ne_empty.mpr
    (show D ≠ ∅ from fun h0 => T.empty_notMem (h0 ▸ hD))
  have hxa : x ≠ a := fun hEq => haD (hEq ▸ hxD)
  obtain ⟨B, hB, hagB⟩ := lift_cluster T U e a h A hA
    ⟨x, Finset.mem_erase.mpr ⟨hxa, hsub hxD⟩⟩
  obtain ⟨C, hC, hagC⟩ := lift_cluster T U e a h D hD
    ⟨x, Finset.mem_erase.mpr ⟨hxa, hxD⟩⟩
  have heaB : e a ∉ B := by
    intro hea
    have hEq : A.map e.toEmbedding = B := by
      ext y; obtain ⟨z, rfl⟩ := e.surjective y; rw [point_map]
      by_cases hza : z = a
      · subst z; exact ⟨fun _ => hea, fun _ => haA⟩
      · exact (hagB z hza).symm
    rw [← hEq] at hB; exact hmissA hB
  have heaC : e a ∈ C := by
    by_contra hea
    have hEq : D.map e.toEmbedding = C := by
      ext y; obtain ⟨z, rfl⟩ := e.surjective y; rw [point_map]
      by_cases hza : z = a
      · subst z; exact ⟨fun h1 => False.elim (haD h1), fun h2 => False.elim (hea h2)⟩
      · exact (hagC z hza).symm
    rw [← hEq] at hC; exact hmissD hC
  rcases U.laminar B hB C hC with hBC | hCB | hdis
  · have hEq : A.map e.toEmbedding = C := by
      ext y; obtain ⟨z, rfl⟩ := e.surjective y; rw [point_map]
      by_cases hza : z = a
      · subst z; exact ⟨fun _ => heaC, fun _ => haA⟩
      · exact ⟨fun hzA => hBC ((hagB z hza).mpr hzA),
          fun hzC => hsub ((hagC z hza).mp hzC)⟩
    rw [← hEq] at hC; exact hmissA hC
  · exact heaB (hCB heaC)
  · exact Finset.disjoint_left.mp hdis
      ((hagB x hxa).mpr (hsub hxD)) ((hagC x hxa).mpr hxD)

/-- Under an aligned deletion `a`, all broken clusters avoiding `a` form a single nested chain
disjoint from every broken ancestor cluster of `a`. -/
theorem broken_regraft_chains (T U : Tree α) (e : Equiv.Perm α) (a : α)
    (h : Carries e (cut T a) (cut U (e a))) :
    (∀ D₁ ∈ T.clusters, ∀ D₂ ∈ T.clusters,
      a ∉ D₁ → a ∉ D₂ →
      D₁.map e.toEmbedding ∉ U.clusters →
      D₂.map e.toEmbedding ∉ U.clusters →
      D₁ ⊆ D₂ ∨ D₂ ⊆ D₁) ∧
    (∀ A ∈ T.clusters, ∀ D ∈ T.clusters,
      a ∈ A → a ∉ D →
      A.map e.toEmbedding ∉ U.clusters →
      D.map e.toEmbedding ∉ U.clusters →
      Disjoint A D) := by
  have liftOut : ∀ D ∈ T.clusters, a ∉ D → D.map e.toEmbedding ∉ U.clusters →
      ∃ C ∈ U.clusters, e a ∈ C ∧ ∀ z, z ≠ a → (e z ∈ C ↔ z ∈ D) := by
    intro D hD haD hmissD
    obtain ⟨x, hxD⟩ := Finset.nonempty_iff_ne_empty.mpr
      (show D ≠ ∅ from fun h0 => T.empty_notMem (h0 ▸ hD))
    have hxa : x ≠ a := fun hEq => haD (hEq ▸ hxD)
    obtain ⟨C, hC, hagC⟩ := lift_cluster T U e a h D hD
      ⟨x, Finset.mem_erase.mpr ⟨hxa, hxD⟩⟩
    refine ⟨C, hC, ?_, hagC⟩
    by_contra hea
    have hEq : D.map e.toEmbedding = C := by
      ext y; obtain ⟨z, rfl⟩ := e.surjective y; rw [point_map]
      by_cases hza : z = a
      · subst z; exact ⟨fun h1 => False.elim (haD h1), fun h2 => False.elim (hea h2)⟩
      · exact (hagC z hza).symm
    rw [← hEq] at hC; exact hmissD hC
  refine ⟨fun D₁ hD₁ D₂ hD₂ ha₁ ha₂ hm₁ hm₂ => ?_, fun A hA D hD haA haD hmA hmD => ?_⟩
  · obtain ⟨C₁, hC₁, hea₁, hag₁⟩ := liftOut D₁ hD₁ ha₁ hm₁
    obtain ⟨C₂, hC₂, hea₂, hag₂⟩ := liftOut D₂ hD₂ ha₂ hm₂
    rcases U.laminar C₁ hC₁ C₂ hC₂ with hsub | hsub | hdis
    · left; intro z hz
      have hza : z ≠ a := fun hEq => ha₁ (hEq ▸ hz)
      exact (hag₂ z hza).mp (hsub ((hag₁ z hza).mpr hz))
    · right; intro z hz
      have hza : z ≠ a := fun hEq => ha₂ (hEq ▸ hz)
      exact (hag₁ z hza).mp (hsub ((hag₂ z hza).mpr hz))
    · exact False.elim (Finset.disjoint_left.mp hdis hea₁ hea₂)
  · rcases T.laminar A hA D hD with hAD | hDA | hdis
    · exact False.elim (haD (hAD haA))
    · exact False.elim (hmD (subcluster_intact_of_notMem T U e a h hA hD hDA haA haD hmA))
    · exact hdis

theorem recover_inclusion (T U : Tree α) (e : Equiv.Perm α)
    (s : Finset α) (hs : 3 < s.card)
    (h : ∀ a ∈ s, Carries e (cut T a) (cut U (e a))) :
    Carries e T.clusters U.clusters := by
  intro A hA
  obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr
    (show A ≠ ∅ from fun ha => T.empty_notMem (ha ▸ hA))
  by_contra hmiss
  have lift (a : α) (ha : a ∈ s.erase x) :
      ∃ B ∈ U.clusters,
        (∀ z, z ≠ a → (e z ∈ B ↔ z ∈ A)) ∧ (e a ∈ B ↔ a ∉ A) := by
    obtain ⟨hne, has⟩ := Finset.mem_erase.mp ha
    obtain ⟨B, hB, hag⟩ := lift_cluster T U e a (h a has) A hA
      ⟨x, Finset.mem_erase.mpr ⟨hne.symm, hx⟩⟩
    refine ⟨B, hB, hag, ?_⟩
    have hd : ¬ (e a ∈ B ↔ a ∈ A) := by
      intro he
      have heq : A.map e.toEmbedding = B := by
        ext y; obtain ⟨z, rfl⟩ := e.surjective y; rw [point_map]
        by_cases hz : z = a
        · subst z; exact he.symm
        · exact (hag z hz).symm
      exact hmiss (heq.symm ▸ hB)
    tauto
  let f : α → Bool := fun a => decide (a ∈ A)
  have hinj : Set.InjOn f (↑(s.erase x) : Set α) := by
    intro a ha b hb he
    have same : a ∈ A ↔ b ∈ A := by
      calc a ∈ A ↔ f a = true := decide_eq_true_iff.symm
        _ ↔ f b = true := by rw [he]
        _ ↔ b ∈ A := decide_eq_true_iff
    by_contra hab
    obtain ⟨B, hB, hBa, hBb⟩ := lift a ha
    obtain ⟨C, hC, hCa, hCb⟩ := lift b hb
    have hxB := (hBa x (Finset.mem_erase.mp ha).1.symm).mpr hx
    have hxC := (hCa x (Finset.mem_erase.mp hb).1.symm).mpr hx
    have hba := hBa b (fun h => hab h.symm)
    have hca := hCa a hab
    rcases U.laminar B hB C hC with hsub | hsub | hdis
    · by_cases hm : a ∈ A
      · exact (hCb.mp (hsub (hba.mpr (same.mp hm)))) (same.mp hm)
      · exact hm (hca.mp (hsub (hBb.mpr hm)))
    · by_cases hm : b ∈ A
      · exact (hBb.mp (hsub (hca.mpr (same.mpr hm)))) (same.mpr hm)
      · exact hm (hba.mp (hsub (hCb.mpr hm)))
    · exact Finset.disjoint_left.mp hdis hxB hxC
  have hsmall : (s.erase x).card ≤ 2 := by
    rw [← Finset.card_image_of_injOn hinj]
    exact (Finset.card_le_univ _).trans (by decide)
  have hsub : s ⊆ insert x (s.erase x) := by
    intro a ha
    by_cases hax : a = x
    · exact Finset.mem_insert.mpr (Or.inl hax)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hax, ha⟩))
  have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le x (s.erase x))
  omega

theorem recover_tree (T U : Tree α) (e : Equiv.Perm α)
    (s : Finset α) (hs : 3 < s.card)
    (h : ∀ a ∈ s, mapClusters e.toEmbedding (cut T a) = cut U (e a)) :
    mapClusters e.toEmbedding T.clusters = U.clusters := by
  apply (map_criterion e _ _).mpr
  refine ⟨recover_inclusion T U e s hs (fun a ha => ((map_criterion e _ _).mp (h a ha)).1), ?_⟩
  apply recover_inclusion U T e.symm (s.map e.toEmbedding) (by simpa using hs)
  intro b hb
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hb
  change Carries e.symm (cut U (e a)) (cut T (e.symm (e a)))
  rw [e.symm_apply_apply]
  exact ((map_criterion e _ _).mp (h a ha)).2

/-- Four distinct deletions with a common witness determine the full tanglegram. -/
theorem four_aligned_reconstruction (T U : Tanglegram α) (e : Equiv.Perm α)
    (s : Finset α) (hs : 3 < s.card) (h : ∀ a ∈ s, Aligned T U e a) :
    T.Isomorphic U :=
  ⟨e, recover_tree T.left U.left e s hs (fun a ha => (h a ha).1),
      recover_tree T.right U.right e s hs (fun a ha => (h a ha).2)⟩

/-- A nonisomorphic pair admits at most three aligned deletions per permutation. -/
theorem alignment_bound (T U : Tanglegram α) (hne : ¬ T.Isomorphic U)
    (e : Equiv.Perm α) (s : Finset α) (h : ∀ a ∈ s, Aligned T U e a) :
    s.card ≤ 3 := by
  by_contra! hs
  exact hne (four_aligned_reconstruction T U e s hs h)

/-- Any finite family covering all deletions has cardinality at least n/3. -/
theorem witness_capacity (T U : Tanglegram α) (hne : ¬ T.Isomorphic U)
    (P : Finset (Equiv.Perm α)) (h : ∀ a, ∃ e ∈ P, Aligned T U e a) :
    Fintype.card α ≤ 3 * P.card := by
  classical
  let S : Equiv.Perm α → Finset α := fun e => Finset.univ.filter (Aligned T U e)
  have bound (e : Equiv.Perm α) : (S e).card ≤ 3 :=
    alignment_bound T U hne e _ (fun _ ha => (Finset.mem_filter.mp ha).2)
  have aux (Q : Finset (Equiv.Perm α)) : (Q.biUnion S).card ≤ 3 * Q.card := by
    induction Q using Finset.induction_on with
    | empty => simp
    | @insert e Q he ih =>
      rw [Finset.biUnion_insert, Finset.card_insert_of_notMem he]
      have hu := Finset.card_union_le (S e) (Q.biUnion S)
      have hb := bound e
      omega
  have sub : (Finset.univ : Finset α) ⊆ P.biUnion S := by
    intro a _
    obtain ⟨e, he, ha⟩ := h a
    exact Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
  simpa using (Finset.card_le_card sub).trans (aux P)

/-- Reconstruction above six leaves when two permutations cover all deletions. -/
theorem two_permutation_reconstruction (T U : Tanglegram α)
    (p q : Equiv.Perm α) (hn : 7 ≤ Fintype.card α)
    (h : ∀ a, Aligned T U p a ∨ Aligned T U q a) :
    T.Isomorphic U := by
  classical
  by_contra hne
  have hc := witness_capacity T U hne {p, q} (by
    intro a; rcases h a with hp | hq
    · exact ⟨p, by simp, hp⟩
    · exact ⟨q, by simp, hq⟩)
  have hb : ({p, q} : Finset (Equiv.Perm α)).card ≤ 2 := by
    simpa using Finset.card_insert_le p ({q} : Finset (Equiv.Perm α))
  omega

/-- A nonisomorphic multideck collision requires at least n/3 distinct card witnesses. -/
theorem multideck_witness_bound (T U : Tanglegram α)
    (hd : T.HasSameMultideck U) (hne : ¬ T.Isomorphic U) :
    ∃ (p : Equiv.Perm α) (w : α → Equiv.Perm α),
      (∀ a, w a a = p a ∧ Aligned T U (w a) a) ∧
      Fintype.card α ≤ 3 * (Finset.univ.image w).card := by
  classical
  obtain ⟨p, hp⟩ := hd
  have hex (a : α) : ∃ e : Equiv.Perm α, e a = p a ∧ Aligned T U e a := by
    obtain ⟨e, he, hl, hr⟩ := hp a
    exact ⟨e, he, by unfold Aligned; rw [he]; exact ⟨hl, hr⟩⟩
  choose w hw using hex
  refine ⟨p, w, hw, witness_capacity T U hne _ fun a => ?_⟩
  exact ⟨w a, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩, (hw a).2⟩

def Bare (F : Finset (Finset α)) (x : α) : Prop :=
  ∀ y, x ≠ y → ({x, y} : Finset α) ∉ F

def Blocked (L R : Finset (Finset α)) : Prop :=
  ∀ x y : α, x ≠ y → ({x, y} : Finset α) ∈ L → Bare R x → Bare R y → False

theorem pair_transport {F G : Finset (Finset α)} {e : Equiv.Perm α}
    (h : Carries e F G) (x y : α) (hp : ({x, y} : Finset α) ∈ F) :
    ({e x, e y} : Finset α) ∈ G := by
  have ht := h _ hp
  rwa [Finset.map_insert, Finset.map_singleton] at ht

theorem bare_transport {F G : Finset (Finset α)} (e : Equiv.Perm α)
    (h : Carries e.symm G F) (x : α) (hx : Bare F x) : Bare G (e x) := by
  intro y hxy hp
  have ht := pair_transport h (e x) y hp
  rw [e.symm_apply_apply] at ht
  exact hx (e.symm y) (fun he => hxy (by rw [he, e.apply_symm_apply])) ht

theorem obstruction {L R L' R' : Finset (Finset α)} (x y : α)
    (hs : x ≠ y ∧ ({x, y} : Finset α) ∈ L ∧ Bare R x ∧ Bare R y)
    (ht : Blocked L' R') (e : Equiv.Perm α)
    (hl : mapClusters e.toEmbedding L = L')
    (hr : mapClusters e.toEmbedding R = R') : False := by
  obtain ⟨hxy, hp, hx, hy⟩ := hs
  exact ht (e x) (e y) (e.injective.ne hxy)
    (pair_transport ((map_criterion e _ _).mp hl).1 x y hp)
    (bare_transport e ((map_criterion e _ _).mp hr).2 x hx)
    (bare_transport e ((map_criterion e _ _).mp hr).2 y hy)

def Valid {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  Finset.univ ∈ F ∧ ∅ ∉ F ∧ (∀ C ∈ F, C ⊆ Finset.univ) ∧
  (∀ a ∈ (Finset.univ : Finset (Fin n)), ({a} : Finset (Fin n)) ∈ F) ∧
  (∀ A ∈ F, ∀ B ∈ F, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B) ∧
  (∀ A ∈ F, 1 < A.card → ∃ B ∈ F, ∃ C ∈ F, Disjoint B C ∧ B ∪ C = A ∧
    ∀ D ∈ F, D ⊂ A → D ⊆ B ∨ D ⊆ C)

def makeTree {n : ℕ} (F : Finset (Finset (Fin n))) (h : Valid F) : Tree (Fin n) :=
  ⟨F, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

def singles (n : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin n)).image fun x => ({x} : Finset (Fin n))

def leftData (n : ℕ) [NeZero n] : Finset (Finset (Fin n)) :=
  singles n ∪ {Finset.univ, {0, 1, 2, 3, 4, 5}, {0, 1}, {2, 3}, {4, 5}, {2, 3, 4, 5}}

def rightData (n : ℕ) [NeZero n] (b : Bool) : Finset (Finset (Fin n)) :=
  singles n ∪ {Finset.univ, {0, 1, 2, 3, 4, 5}, {0, 2}, {0, 2, 4},
    {1, if b then 5 else 3}, {1, 3, 5}}

def sample (n : ℕ) [NeZero n] (b : Bool)
    (h : Valid (leftData n) ∧ Valid (rightData n b)) : Tanglegram (Fin n) where
  left := makeTree _ h.1
  right := makeTree _ h.2
  left_binary := h.1.2.2.2.2.2
  right_binary := h.2.2.2.2.2.2

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

set_option synthInstance.maxSize 4096 in
theorem valid_samples :
    (Valid (leftData 6) ∧ Valid (rightData 6 false) ∧ Valid (rightData 6 true)) ∧
    (Valid (leftData 7) ∧ Valid (rightData 7 false) ∧ Valid (rightData 7 true)) := by
  have proper {n : ℕ} (A B : Finset (Fin n)) :
      A ⊂ B ↔ A ⊆ B ∧ ¬ B ⊆ A := Iff.rfl
  have incl {n : ℕ} (A B : Finset (Fin n)) :
      A ⊆ B ↔ ∀ x ∈ A, x ∈ B := Iff.rfl
  have apart {n : ℕ} (A B : Finset (Fin n)) :
      Disjoint A B ↔ ∀ x ∈ A, x ∉ B := by
    constructor
    · intro h x hx
      exact Finset.disjoint_left.mp h hx
    · intro h
      exact Finset.disjoint_left.mpr (fun {x} hx => h x hx)
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  all_goals
    simp only [Valid, proper, incl, apart]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

def T6 : Tanglegram (Fin 6) :=
  sample 6 false ⟨valid_samples.1.1, valid_samples.1.2.1⟩

def U6 : Tanglegram (Fin 6) :=
  sample 6 true ⟨valid_samples.1.1, valid_samples.1.2.2⟩

def T7 : Tanglegram (Fin 7) :=
  sample 7 false ⟨valid_samples.2.1, valid_samples.2.2.1⟩

def U7 : Tanglegram (Fin 7) :=
  sample 7 true ⟨valid_samples.2.1, valid_samples.2.2.2⟩

def twist (n : ℕ) [NeZero n] : Equiv.Perm (Fin n) :=
  (Equiv.swap 2 4).trans (Equiv.swap 3 5)

def Works (T U : Tanglegram α) (p q f : Equiv.Perm α) (a : α) : Prop :=
  (p a = f a ∧ Aligned T U p a) ∨ (q a = f a ∧ Aligned T U q a)

theorem works_card (T U : Tanglegram α) (p q f : Equiv.Perm α)
    (a : α) (h : Works T U p q f a) : T.CardIsomorphic U a (f a) := by
  rcases h with ⟨he, ha⟩ | ⟨he, ha⟩
  · exact ⟨p, he, by rw [← he]; exact ha⟩
  · exact ⟨q, he, by rw [← he]; exact ha⟩

theorem cert6 :
    ∀ a : Fin 6, Works T6 U6 (twist 6) (Equiv.refl _) (Equiv.swap 2 4) a := by
  unfold Works Aligned; decide +kernel

theorem cert7 :
    ∀ a : Fin 7, a ≠ 6 → Works T7 U7 (twist 7) (Equiv.refl _) (Equiv.swap 2 4) a := by
  unfold Works Aligned; decide +kernel

/-- Six leaves realize a collision covered by two permutations. -/
theorem six_collision :
    ∃ T U : Tanglegram (Fin 6),
      ¬ T.Isomorphic U ∧ T.HasSameMultideck U ∧
      ∃ p q : Equiv.Perm (Fin 6), ∀ a, Aligned T U p a ∨ Aligned T U q a := by
  refine ⟨T6, U6, ?_, ⟨Equiv.swap 2 4, fun a => works_card _ _ _ _ _ a (cert6 a)⟩,
    twist 6, Equiv.refl _, fun a => (cert6 a).imp And.right And.right⟩
  rintro ⟨e, hl, hr⟩
  exact obstruction (4 : Fin 6) 5 (by unfold Bare; decide +kernel)
    (by unfold Blocked Bare; decide +kernel) e hl hr

/-- A seven-leaf nonisomorphic pair shares six of seven cards with distinct multidecks. -/
theorem seven_overlap :
    ∃ T U : Tanglegram (Fin 7),
      ¬ T.Isomorphic U ∧ ¬ T.HasSameMultideck U ∧
      ∃ p : Equiv.Perm (Fin 7), ∀ a, a ≠ 6 → T.CardIsomorphic U a (p a) := by
  refine ⟨T7, U7, ?_, ?_, Equiv.swap 2 4, fun a ha => works_card _ _ _ _ _ a (cert7 a ha)⟩
  · rintro ⟨e, hl, hr⟩
    exact obstruction (4 : Fin 7) 5 (by unfold Bare; decide +kernel)
      (by unfold Blocked Bare; decide +kernel) e hl hr
  · rintro ⟨p, hp⟩
    obtain ⟨e, _, hl, hr⟩ := hp 6
    have hb : ∀ b : Fin 7, Blocked (cut U7.left b) (cut U7.right b) := by
      unfold Blocked Bare; decide +kernel
    exact obstruction (4 : Fin 7) 5 (by unfold Bare; decide +kernel) (hb (p 6)) e hl hr

/-- Every unrestricted reconstruction threshold is at least seven. -/
theorem threshold_lower_bound (N : ℕ)
    (h : ∀ n ≥ N, ∀ T U : Tanglegram (Fin n),
      T.HasSameMultideck U → T.Isomorphic U) :
    7 ≤ N := by
  obtain ⟨T, U, hne, hd, _⟩ := six_collision
  by_contra! hn
  exact hne (h 6 (by omega) T U hd)

end TanglegramReconstruction
