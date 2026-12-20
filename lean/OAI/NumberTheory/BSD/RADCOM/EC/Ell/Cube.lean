module
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Poincare
import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Four
import Mathlib.Tactic.LinearCombination

/-! Cube law from the four-wall identity. -/

namespace OAI.NumberTheory.BSD.RADCOM

open CategoryTheory AG AG.Space

public theorem cubeLaw : CubeLaw where
  pic_add_right := by
    intro E A _ _ Y x y z
    have h := Curve.Triple.four_walls x y z
    have h₁ := Curve.Triple.four_walls x y 0
    have h₂ := Curve.Triple.four_walls x z 0
    have h₃ := Curve.Triple.four_walls y z 0
    dsimp only at h h₁ h₂ h₃
    simp only [add_zero, sub_zero, Curve.pic_theta_zero] at h₁ h₂ h₃
    rw [E.pic_poincare, E.pic_poincare, E.pic_poincare, ← add_assoc x]
    linear_combination (norm := abel) h₁ + h₂ + h₃ - h

end OAI.NumberTheory.BSD.RADCOM
