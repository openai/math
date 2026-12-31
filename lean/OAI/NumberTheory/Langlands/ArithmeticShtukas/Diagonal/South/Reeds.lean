module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Calibration reeds -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.South
open ArithmeticIntersections

structure Pitch (i j : Box (1/50)) (a ε : ℝ) : Prop where
  band : i.band = j.band
  lt : i.age < j.age
  short : a < (j.age - i.age) * j.band.lower
  moment : i.age * j.moment ≤ (a+ε) * i.mass
  long : ∃ t, j.age < t ∧ (t+i.age)*i.band.upper < a+ε

private theorem pinch (a r : ℝ) (rpos : 0 < r) :
    ∃ b : FBand (1/50), b.upper = 1 ∧ b.moment ≤ b.len ∧ a < (a+r) * b.lower := by
  open Filter Topology in
    have h : ∀ᶠ x in 𝓝[<] (0 : ℝ), -(1/50) ≤ x ∧ x < 0 ∧ a < (a+r)*Real.exp x := by
      refine Eventually.and ?_ (Eventually.and self_mem_nhdsWithin ?_)
      · exact mem_nhdsWithin_of_mem_nhds (le_mem_nhds (by norm_num : -(1/50) < (0:ℝ)))
      · exact ((continuous_const (y := a+r)).mul Real.continuous_exp).continuousWithinAt
          (lt_mem_nhds (show a < (a+r)*Real.exp 0 by simpa using rpos))
  obtain ⟨x,hx,n,q⟩ := h.exists
  refine ⟨⟨x,0,n,by linarith⟩, Real.exp_zero, ?_, q⟩
  change Real.exp 0 - Real.exp x ≤ 0-x
  rw [Real.exp_zero]
  linarith [Real.add_one_le_exp x]

theorem reeds {a ε : ℝ} (ha : 0 < a) (he : 0 < ε) :
    ∃ i j, Pitch i j a ε := by
  let r := ε / 5
  have p : 0 < r := by unfold r; positivity
  obtain ⟨b,h,m,q⟩ := pinch a r p
  refine ⟨⟨b,r,p⟩, ⟨b,a+r+r,by positivity⟩, rfl, ?_, ?_, ?_, a+r+r+r, ?_, ?_⟩
  · exact lt_add_of_pos_left _ (by exact add_pos ha p)
  · simpa
  · change r*((a+r+r)*b.moment) ≤ (a+ε)*(r*b.len)
    rw [mul_left_comm]
    exact mul_le_mul (by unfold r; linarith) (mul_le_mul_of_nonneg_left m p.le)
      (mul_nonneg p.le b.moment_pos.le) (by positivity)
  · exact lt_add_of_pos_right _ p
  · change (a+r+r+r+r) * b.upper < a+ε
    rw [h]
    unfold r
    linarith

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.South
