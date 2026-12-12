module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Int
public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Norm

/-!
# Naming polynomial 1-jets

To interpret algebraic charts with bounded degrees and small coefficients in a
model, we'll name their values and derivatives compositionally. This file defines
a predicate in ordinary arithmetic giving *existence* of such a polynomial with
bounds and specified jet coordinates, and proves the needed ring-operation laws.
-/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World

open MvPolynomial Real OAI.NumberTheory.Transcendence.Arith
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

def Whole (q : ℚ) : Prop := ∃ z : ℤ, ↑z = q

theorem abs_le_exp {z : ℤ} {L : ℝ} (h : height (z : ℚ) ≤ L) : |(z : ℝ)| ≤ exp L := by
  rw [height_intCast, log_le_iff_le_exp (by positivity), Int.norm_eq_abs] at h
  exact le_trans (le_max_right ..) h

abbrev ev {d : ℕ} (x : ℕ → ℚ) : MvPolynomial (Fin d) ℤ →ₐ[ℤ] ℚ :=
  aeval (fun j => x j.val)

def diff {d : ℕ} (x ξ : ℕ → ℚ) (P : MvPolynomial (Fin d) ℤ) : ℚ :=
  ∑ j : Fin d, ξ j * ev x (pderiv j P)

/-- A polynomial bound `D` on degree and `L` on log ℓ¹-size, and its value `v`
and directional derivatives `t` at `x` in directions `ξ`. -/
def Jet (d : ℕ) (x : ℕ → ℚ) (ξ : ℕ → ℕ → ℚ) (D L : ℝ)
    (v : ℚ) (t : ℕ → ℚ) : Prop :=
  ∃ P : MvPolynomial (Fin d) ℤ, P.totalDegree ≤ D ∧ ‖P‖ ≤ exp L ∧
    ev x P = v ∧ ∀ j < d, diff x (ξ j) P = t j

variable {d : ℕ} {x : ℕ → ℚ} {ξ : ℕ → ℕ → ℚ} {D D' L L' : ℝ} {v w : ℚ} {t t₁ t₂ : ℕ → ℚ}

theorem Jet.mono (h : Jet d x ξ D L v t) (hd : D ≤ D') (hl : L ≤ L') :
    Jet d x ξ D' L' v t := by
  obtain ⟨P, hdP, hlP, rest⟩ := h
  exact ⟨P, hdP.trans hd, hlP.trans (exp_le_exp.mpr hl), rest⟩

theorem jet_const (hv : Whole v) (ht : ∀ j < d, t j = 0) :
    Jet d x ξ 0 (height v) v t := by
  obtain ⟨z, rfl⟩ := hv
  refine ⟨C z, by rw [totalDegree_C, Nat.cast_zero], ?_, by simp [ev], ?_⟩
  · rw [norm_C, Int.norm_eq_abs]
    exact abs_le_exp le_rfl
  · intro j hj
    simp [diff, ht j hj]

theorem jet_coord {i : ℕ} (hi : i < d) (ht : ∀ j < d, t j = ξ j i) :
    Jet d x ξ 1 0 (x i) t := by
  refine ⟨X ⟨i, hi⟩, by simp, by simp, by simp [ev], ?_⟩
  intro j hj
  simp [diff, ht j hj, pderiv_X, Pi.single_apply, apply_ite]

theorem Jet.neg (hv : Jet d x ξ D L v t₁) (ht : ∀ j < d, t j = -t₁ j) :
    Jet d x ξ D L (-v) t := by
  obtain ⟨P, hd, hl, rfl, hp⟩ := hv
  refine ⟨-P, by simpa using hd, by simpa using hl, map_neg _ _, fun j hj => ?_⟩
  rw [ht j hj, ← hp j hj]
  simp [diff]

theorem Jet.add (hv : Jet d x ξ D L v t₁) (hw : Jet d x ξ D' L' w t₂)
    (ht : ∀ j < d, t j = t₁ j + t₂ j) :
    Jet d x ξ (max D D') (1 + max L L') (v + w) t := by
  obtain ⟨P, hd, hl, rfl, hp⟩ := hv
  obtain ⟨Q, hd', hl', rfl, hq⟩ := hw
  refine ⟨P + Q, ?_, (norm_add_le ..).trans ?_, map_add _ _ _, fun j hj => ?_⟩
  · apply le_trans (Nat.cast_le.mpr (totalDegree_add ..))
    rw [Nat.cast_max]
    exact max_le_max hd hd'
  · rw [exp_add]
    apply le_trans _ (mul_le_mul_of_nonneg_right (add_one_le_exp 1) (exp_pos _).le)
    rw [add_mul, one_mul]
    exact add_le_add
      (hl.trans <| exp_le_exp.mpr (le_max_left ..))
      (hl'.trans <| exp_le_exp.mpr (le_max_right ..))
  · rw [ht j hj, ← hp j hj, ← hq j hj]
    simp [diff, mul_add, Finset.sum_add_distrib]

theorem Jet.mul (hv : Jet d x ξ D L v t₁) (hw : Jet d x ξ D' L' w t₂)
    (ht : ∀ j < d, t j = v * t₂ j + w * t₁ j) :
    Jet d x ξ (D + D') (L + L') (v * w) t := by
  obtain ⟨P, hd, hl, rfl, hp⟩ := hv
  obtain ⟨Q, hd', hl', rfl, hq⟩ := hw
  refine ⟨P * Q, ?_, (norm_mul_le ..).trans ?_, map_mul _ _ _, fun j hj => ?_⟩
  · apply le_trans (Nat.cast_le.mpr (totalDegree_mul ..))
    rw [Nat.cast_add]
    exact add_le_add hd hd'
  · rw [exp_add]
    exact mul_le_mul hl hl' (norm_nonneg _) (exp_pos _).le
  · rw [ht j hj, ← hp j hj, ← hq j hj]
    simp only [diff, pderiv_mul, map_add, map_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring

end OAI.NumberTheory.EffectiveVojta.Transfer.Rational.World
