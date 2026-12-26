# Sharp Maximum Diversity Bound C(n - 3, k - 2) for Intersecting k-Uniform Families (2 <= k <= 4, 4k < n)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25649636.svg)](https://doi.org/10.5281/zenodo.25649636)
[![ORCID 0009-0001-8385-9704](https://img.shields.io/badge/ORCID-0009--0001--8385--9704-a6ce39)](https://orcid.org/0009-0001-8385-9704)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Unconditional **Lean 4.37.1 + Mathlib v4.37.1** (`0 sorry`, `0 native_decide`) proof of `diversity_le_choose_k_le_four`: for every intersecting `k`-uniform family `ℱ ⊆ C([n], k)` with `2 ≤ k ≤ 4` and `4 * k < n`,
$$\operatorname{diversity}(\mathcal{F}) := |\mathcal{F}| - \max_{x \in [n]} |\{F \in \mathcal{F} : x \in F\}| \le \binom{n - 3}{k - 2}.$$
