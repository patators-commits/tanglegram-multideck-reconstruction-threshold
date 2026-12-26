# Six-Leaf Host-Parasite Tanglegram Multideck Collision and Lower Threshold N >= 7 for Phylogenetic Reconstruction

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25664144.svg)](https://doi.org/10.5281/zenodo.25664144)
[![ORCID 0009-0001-8385-9704](https://img.shields.io/badge/ORCID-0009--0001--8385--9704-a6ce39)](https://orcid.org/0009-0001-8385-9704)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Unconditional Lean 4.37.1 + Mathlib v4.37.1 formalization (zero sorry, zero native_decide) constructing an explicit pair of non-isomorphic 6-leaf binary phylogenetic tanglegrams with identical single-leaf-deletion multidecks (establishing the sharp threshold bound N >= 7 in the Wagner-Szekely tanglegram reconstruction problem), together with a 6-of-7 card overlap witness at n = 7 and unique two-permutation reconstruction for n >= 7.

## Verified Theorems (`Lean 4.37.1`, `0 sorry`, `0 native_decide`)

- `TanglegramReconstruction.six_collision`
- `TanglegramReconstruction.seven_overlap`
- `TanglegramReconstruction.threshold_lower_bound`
