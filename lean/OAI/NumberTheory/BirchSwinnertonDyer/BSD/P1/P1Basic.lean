module

public import Mathlib.Analysis.Complex.Basic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
open scoped ComplexConjugate

def InStrip (s : ℂ) : Prop := 0 < s.re ∧ s.re < 1

@[simp] theorem inStrip_conj {s : ℂ} : InStrip (conj s) ↔ InStrip s := Iff.rfl

@[simp] theorem inStrip_one_sub {s : ℂ} : InStrip (1 - s) ↔ InStrip s := by
  simp only [InStrip, Complex.sub_re, Complex.one_re, sub_pos, sub_lt_self_iff]
  exact and_comm

def center (y : ℝ) : ℂ := 1 / 2 + Complex.I * y

@[simp] theorem center_re (y : ℝ) : (center y).re = 1 / 2 := by
  simp [center]

@[simp] theorem center_im (y : ℝ) : (center y).im = y := by
  simp [center]

@[simp] theorem conj_center (y : ℝ) : conj (center y) = center (-y) := by
  apply Complex.ext <;> simp

@[simp] theorem one_sub_center (y : ℝ) : 1 - center y = center (-y) := by
  apply Complex.ext <;> norm_num

@[simp] theorem inStrip_center (y : ℝ) : InStrip (center y) := by
  norm_num [InStrip]

theorem center_im_eq {s : ℂ} (hs : s.re = 1 / 2) : center s.im = s := by
  apply Complex.ext <;> simp [hs]

theorem center_injective : Function.Injective center :=
  Function.LeftInverse.injective center_im

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
