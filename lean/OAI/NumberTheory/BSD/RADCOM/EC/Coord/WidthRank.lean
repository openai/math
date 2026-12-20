module

public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Defs
public import OAI.NumberTheory.BSD.RADCOM.HMat.Det

/-! # Dimension on the global axes

Support restriction plus finite-dimensional Riemann-Roch.
Used for horizontal frames and literal multipliers etc.
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.RADCOM.Curve

open AG

/-- Finiteness for width sections even on arbitrary axes.
For positive definite standard width, dimension formula. -/
class WidthRank : Prop where
  finite (E : Curve) {F : Type} [Field F] [E.Smooth F] (I : OptI F)
    {ι : Type} (c : ι → Color) (W : HMat ι) :
    Module.Finite F (E.width I c W).sects
  finrank (E : Curve) {F : Type} [Field F] [E.Smooth F] (I : OptI F)
    {ι : Type} {c : ι → Color} {W : HMat ι} {s : Finset ι}
    (hW : W.Standard I.isSome c) (hs : W.On s) (hp : W.PosDefOn s) :
    (Module.finrank F (E.width I c W).sects : ℝ) = (W.restr s).det

end OAI.NumberTheory.BSD.RADCOM.Curve
