/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

This file was modified.
-/
module

public import OAI.NumberTheory.ABC.Basic
import OAI.NumberTheory.ABC.Rational.ProbesGrouping
import OAI.NumberTheory.ABC.Rational.Reduction
import OAI.NumberTheory.ABC.FiniteObstruction

/-!
# *abc* conjecture

*Reference:* [Wikipedia](https://en.wikipedia.org/wiki/Abc_conjecture)
-/

@[expose] public section

namespace OAI.NumberTheory.ABC

open Rational.Probes (radical_pos)

/--
Quality `q(a, b, c)` of the triple `(a, b, c)` is defined as `q(a,b,c) = log (c) / log (rad(abc))`.
-/
noncomputable def quality (a b c : ℕ) : ℝ := (c : ℝ).log / (radical <| a * b * c : ℝ).log

/--
For every positive real number `ε`, there exists a constant `K_ε` such that for all triples
`(a, b, c)` of coprime positive integers with `a + b = c` we have `c < K_ε rad(abc)^(1+ε)`.
-/
theorem abc.variants.lt_constant_mul (ε : ℝ) (hε : 0 < ε) : ∃ K,
    ∀ (a b c : ℕ), 0 < a → 0 < b → 0 < c → ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
    c < K * (radical <| a * b * c : ℝ)^(1 + ε) := by
  obtain ⟨K, _, bound⟩ := Rational.reduction finite_obstruction ε hε
  refine ⟨K + 1, ?_⟩
  intro a b c ha hb hc hp hs
  -- The set may identify a and b, but a and c are always distinct.
  have hac : Nat.Coprime a c := hp (by simp) (by simp) (by omega)
  rw [← hs, Nat.coprime_self_add_right] at hac
  have hR : 0 < (radical (a * b * c) : ℝ) := Nat.cast_pos.mpr (radical_pos _)
  exact lt_of_le_of_lt (bound a b c ha hb hc hs hac)
    (mul_lt_mul_of_pos_right (lt_add_one K) (Real.rpow_pos_of_pos hR _))

/--
For every positive real number `ε`, there exist only finitely many triples `(a, b, c)` of coprime
positive integers with `a + b = c` such that `c > rad(abc)^(1+ε)`.
-/
theorem abc (ε : ℝ) (hε : 0 < ε) :
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
    a + b = c ∧ (radical <| a * b * c : ℝ)^(1 + ε) < c}.Finite := by
  -- At exponent ε / 2 the uniform bound forces every exception to have bounded radical.
  have hδ : 0 < ε / 2 := by positivity
  obtain ⟨K, bound⟩ := abc.variants.lt_constant_mul (ε / 2) hδ
  obtain ⟨N, hN⟩ := exists_nat_gt (K * (K ^ (ε / 2)⁻¹) ^ (1 + ε / 2))
  refine (Set.finite_Iic (N, N, N)).subset ?_
  rintro ⟨a, b, c⟩ ⟨ha, hb, hc, hp, hs, he⟩
  let R : ℝ := radical (a * b * c)
  have hR : 0 < R := Nat.cast_pos.mpr (radical_pos _)
  have hbound : (c : ℝ) < K * R ^ (1 + ε / 2) := bound a b c ha hb hc hp hs
  have hK : 0 < K :=
    pos_of_mul_pos_left ((Nat.cast_pos.mpr hc).trans hbound) (Real.rpow_pos_of_pos hR _).le
  have hsmall : R < K ^ (ε / 2)⁻¹ := by
    apply (Real.lt_rpow_inv_iff_of_pos hR.le hK.le hδ).mpr
    apply lt_of_mul_lt_mul_right _ (Real.rpow_pos_of_pos hR (1 + ε / 2)).le
    rw [← Real.rpow_add hR, show ε / 2 + (1 + ε / 2) = 1 + ε by ring]
    exact lt_trans he hbound
  have hcN : c < N := Nat.cast_lt.mp <| calc
    (c : ℝ) < K * R ^ (1 + ε / 2) := hbound
    _ < K * (K ^ (ε / 2)⁻¹) ^ (1 + ε / 2) :=
      mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hR.le hsmall (by positivity)) hK
    _ < N := hN
  exact ⟨show a ≤ N by omega, show b ≤ N by omega, hcN.le⟩

/--
For every positive real number `ε`, there exist only finitely many triples `(a, b, c)` of coprime
positive integers with `a + b = c` such that `q(a, b, c) > 1 + ε`.
-/
theorem abc.variants.quality (ε : ℝ) (hε : 0 < ε) :
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
    a + b = c ∧ quality a b c > (1 + ε)}.Finite := by
  apply (abc ε hε).subset
  rintro ⟨a, b, c⟩ ⟨ha, hb, hc, hp, hs, hq⟩
  refine ⟨ha, hb, hc, hp, hs, ?_⟩
  unfold OAI.NumberTheory.ABC.quality at hq
  have hR : 0 < (radical (a * b * c) : ℝ) := Nat.cast_pos.mpr (radical_pos _)
  have hlog : 0 < Real.log (c : ℝ) :=
    Real.log_pos (Nat.one_lt_cast.mpr (by omega : 1 < c))
  have hden : 0 < Real.log (radical (a * b * c) : ℝ) :=
    (div_pos_iff_of_pos_left hlog).mp (lt_trans (by positivity) hq)
  apply (Real.log_lt_log_iff (Real.rpow_pos_of_pos hR _) (Nat.cast_pos.mpr hc)).mp
  rw [Real.log_rpow hR]
  exact (lt_div_iff₀ hden).mp hq

end OAI.NumberTheory.ABC
