module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Output
public import OAI.NumberTheory.Langlands.BlochKato.TP.Band.Mass
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Closed formula for mass. -/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec

theorem bandMass_eq {I : Band} (h : I.Pos) {d : ℕ} (hd : 0 < d) :
    bandMass I d = I.mass d := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  let f (x : ℝ) := -(x ^ d.succ)⁻¹ / (d.succ : ℝ)
  have D (x : ℝ) (hx : x ∈ Set.uIcc I.lo I.hi) :
      HasDerivAt f (x ^ (d.succ + 1))⁻¹ x := by
    rw [Set.uIcc_of_le I.lo_le_hi] at hx
    have hxp := h.pos hx
    convert! ((hasDerivAt_pow d.succ x).inv (pow_pos hxp _).ne').neg.div_const (d.succ : ℝ) using 1
    simp only [Nat.add_one_sub_one,pow_succ]
    field_simp
  calc
    _ = f I.hi - f I.lo := by unfold f bandMass; ring
    _ = _ := (intervalIntegral.integral_eq_sub_of_hasDerivAt D
      (Band.intervalIntegrable (h.continuousOn_inv_pow _))).symm

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec
