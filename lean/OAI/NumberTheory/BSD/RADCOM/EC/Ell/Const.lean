module
public import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Space
public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Const
import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Basis

/-! All regular functions are constant on the curve. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Curve

open AG.Space

instance (E : Curve) (A : Type) [CommRing A] : (E.X A).ProperConnected where
  base_const := by
    intro B _ φ s hs R x y
    obtain ⟨a,h⟩ := E.reg_scalar B hs
    change s = _ at h
    subst s
    rfl

end OAI.NumberTheory.BSD.RADCOM.Curve
