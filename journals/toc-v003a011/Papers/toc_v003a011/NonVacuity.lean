/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source attribution: Johan Håstad and Avi Wigderson, "The Randomized Communication Complexity of
Set Disjointness", Theory of Computing, Vol. 3 (2007), pp. 211-219,
DOI 10.4086/toc.2007.v003a011, licensed under CC-BY-ND-2.0.
-/
module

public import Papers.toc_v003a011.IntroBounds
public import Papers.toc_v003a011.Simultaneous
public import Papers.toc_v003a011.DownwardReduction
public import Papers.toc_v003a011.NewmanAndPrivate
public import Papers.toc_v003a011.LasVegasNotDisjoint

/-!
# Non-Vacuity Witnesses

Unconditional joint-hypothesis witnesses instantiating the main theorems and communication
complexity models for concrete parameters.
-/

public section

namespace Papers.toc_v003a011

example : ∃ T : CommunicationComplexity.CommTree (Fin 3 → Bool) (Fin 3 → Bool) Bool,
    T.Computes (disjFull 3) ∧ T.depth ≤ 4 :=
  thm_1_1_full_upper 3

example : ∃ T : CommunicationComplexity.CommTree (KSubset 4 2) (KSubset 4 2) Bool,
    T.Computes (disjK 4 2) ∧ T.depth ≤ Nat.clog 2 (Nat.choose 4 2) + 1 :=
  thm_1_1_k_upper 4 2

example : ∃ P : SimultaneousProtocol (KSubset 4 2) (KSubset 4 2) Bool,
    P.cA + P.cB ≤ 4 * 2 ^ 4 ∧
      P.toPublicCoin.worstCost ≤ 4 * 2 ^ 4 ∧
      P.toPublicCoin.ComputesWithError (disjK 4 2) (1 / 3) :=
  thm_3_1 4 2

example : ∃ P : LasVegasProtocol (KSubset 4 2) (KSubset 4 2) Bool (disjK 4 2),
    ∀ x y, Disjoint x.1 y.1 → P.expectedCost x y ≤ 4000 * 2 + 1 := by
  rcases thm_1_5 4 2 (by norm_num) with ⟨P, hdisj, _⟩
  exact ⟨P, hdisj⟩

end Papers.toc_v003a011
