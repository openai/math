module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Binomial.Actor
public import Mathlib.Algebra.MvPolynomial.Variables

/-!
# Letter syntax

On each arithmetic axis, append `Letter` to the Script alphabet.
`Letter.support ≤ n` indicates localization to the first n markers
(on that axis). `Letter.fee` assigns shifts on the arithmetic and its
marker axes, lower bounds always zero.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Binomial

open MPoly MvPolynomial

abbrev Film := Poly ℕ

def need (f : Film) : ℕ := f.vars.sup (·+1)

def widthVec (f : Film) : ℕ →₀ ℝ := by
  classical
  exact Finsupp.onFinset f.vars (width f) (fun i hi => by
    rw [mem_vars_iff_degreeOf_ne_zero]
    exact fun hz => hi (by rw [width, hz, Nat.cast_zero]))

/-- Indices of required unit-correction letters. -/
inductive Edit where
  | one (r : ℚ)
  | product (f g : Film) (r : ℚ)
  | both (f : Film) (r s : ℚ)
  | scalar (a : K) (r : ℚ)
  | marker (j : ℕ) (r : ℚ)

def Edit.support : Edit → ℕ
  | .product f g _ => max (need f) (need g)
  | .both f .. => need f
  | .marker j _ => j+1
  | .one .. | .scalar .. => 0

inductive Letter where
  | code (f : Film) (r : ℚ)
  | correction (e : Edit) (inv : Bool)
  | tail (f g : Film) (r : ℚ) (d : ℕ) (i : Fin (d+1))

def Letter.support : Letter → ℕ
  | .code f _ => need f
  | .correction e _ => e.support
  | .tail f g .. => max (need f) (need g)

/-- Costs are nonnegative. Clamp amounts to nonnegative to give a harmless
fee even on inputs not subject to any equations. -/
def Letter.fee : Letter → ℝ × (ℕ →₀ ℝ)
  | .code f r => (((max r 0 : ℚ) : ℝ) * rate f, ((max r 0 : ℚ) : ℝ) • widthVec f)
  | .correction .. => 0
  | .tail f g r d _ =>
      (tailRate f g (max r 0),
        (((max r 0 : ℚ):ℝ) * gap d) • (widthVec f ⊔ widthVec g))

variable {f g : Film}

lemma widthVec_apply (f : Film) (i : ℕ) : widthVec f i = width f i := by
  simp [widthVec]
lemma widthVec_nonneg (f : Film) : 0 ≤ widthVec f := by
  intro i
  rw [widthVec_apply]
  exact width_nonneg f i
lemma need_C (a : K) : need (C a) = 0 := by simp [need]
lemma need_zero : need 0 = 0 := by simp [need]
lemma need_one : need 1 = 0 := by simp [need]
lemma need_X (i : ℕ) : need (X i) = i+1 := by simp [need]

lemma need_add (f g : Film) : need (f+g) ≤ max (need f) (need g) := by
  unfold need
  rw [← Finset.sup_union]
  exact Finset.sup_mono (vars_add_subset ..)

lemma need_mul (f g : Film) : need (f*g) ≤ max (need f) (need g) := by
  unfold need
  rw [← Finset.sup_union]
  exact Finset.sup_mono (vars_mul ..)

lemma lt_need {i : ℕ} (hi : i ∈ f.vars) : i < need f :=
  Finset.le_sup (f := (·+1)) hi

lemma widthVec_eq_zero {i : ℕ} (hi : need f ≤ i) : widthVec f i = 0 := by
  rw [widthVec_apply, width]
  have hm : i ∉ f.vars := fun h => hi.not_gt (lt_need h)
  rw [mem_vars_iff_degreeOf_ne_zero, not_ne_iff] at hm
  rw [hm, Nat.cast_zero]

lemma Letter.fee_nonneg (l : Letter) : 0 ≤ l.fee := by
  cases l with
  | code f r =>
    have h : (0 : ℝ) ≤ ((max r 0 : ℚ) : ℝ) := Rat.cast_nonneg.mpr (le_max_right ..)
    exact ⟨mul_nonneg h (rate_nonneg _), smul_nonneg h (widthVec_nonneg _)⟩
  | tail f g r d i =>
    have h : (0 : ℝ) ≤ ((max r 0 : ℚ) : ℝ) := Rat.cast_nonneg.mpr (le_max_right ..)
    exact ⟨mul_nonneg h (add_nonneg ((rate_nonneg _).trans (le_max_left ..)) zero_le_one),
      smul_nonneg (mul_nonneg h (Rat.cast_nonneg.mpr (gap_pos d).le))
        ((widthVec_nonneg _).trans le_sup_left)⟩
  | correction => exact le_rfl

lemma Letter.fee_eq_zero {l : Letter} {i : ℕ} (hi : l.support ≤ i) :
    l.fee.2 i = 0 := by
  cases l with
  | code f r => simp [Letter.fee, widthVec_eq_zero (f := f) hi]
  | tail f g r d j =>
    have hf : need f ≤ i := (le_max_left ..).trans hi
    have hg : need g ≤ i := (le_max_right ..).trans hi
    simp [Letter.fee, widthVec_eq_zero hf, widthVec_eq_zero hg]
  | correction => rfl

end OAI.NumberTheory.Langlands.BlochKato.TP.Binomial
