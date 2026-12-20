module
public import OAI.NumberTheory.BSD.RADCOM.C08.Approx.Spec
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.ProductDefs

/-!
# Assembly interfaces
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C08.Approx

class SplitTask : Prop where
  split (C : Sheet) [C.Ab] [C.Tensor] [C.Biexact] [C.Rectangle] [C.PureRects]
    [C.Length] [C.Ranked] [C.ProductLength]
    (scale : ∀ r : ℝ, 0 < r → ∃ S : C.Ob, S.rk = r) :
    ApproxSplit C

class CommTask : Prop where
  approx (C : Sheet) [C.Ab] [C.Tensor] [C.Biexact] [C.Rectangle] [C.PureRects]
    [C.Length] [C.Ranked] [C.ProductLength]
    (scale : ∀ r : ℝ, 0 < r → ∃ S : C.Ob, S.rk = r) (h : ℚ →+* (1 : C.Ob).End) :
    ApproxComm C

end OAI.NumberTheory.BSD.RADCOM.C08.Approx
