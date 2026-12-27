module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Pair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.NullData
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Bridge.BridgeProof
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Bridge.PairProof


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Rect

open Log

attribute [local instance 2000] Preorder.smallCategory


open SharedCat

section

variable {C : Type*} [Category* C] [Abelian C] [Length C] [Length.Complete C]
  {C' : Type*} [Category* C'] [Abelian C'] [Length C'] [SubobjectComplete C']
  {W : PairSheet C} {c : ℝ}

theorem sharp_after (h : W.IsSharp c)
    {V : Net (Bool → Pole) C'} (F : C ⥤ C')
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (d : ℝ) (s : ∀ X, len (F.obj X) = d * len X)
    (e : pairNet V ≅ W.toFunctor ⋙ F) :
    Sharp (d*c) V := by
  exact Bridge.sharper e h d s

theorem sharp_pres (h : W.IsSharp c)
    {V : Net (Bool → Pole) C'} {F : C ⥤ C'}
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (s : F.LenPres)
    (e : pairNet V ≅ W.toFunctor ⋙ F) :
    Sharp c V := by
  rw [← one_mul c]; exact sharp_after h F 1 (fun X => by rw [s X, one_mul]) e

theorem sharp (h : W.IsSharp c)
    {V : Net (Bool → Pole) C} (e : pairNet V ≅ W.toFunctor) :
    Sharp c V :=
  sharp_pres h .id e

end

variable {D : Type*} {C : D → Type*} [∀ d, Category* (C d)] [∀ d, Abelian (C d)]
  [∀ d, Length (C d)] [∀ d, Length.Complete (C d)]
variable {A R : Type*} [Ring R] {r : Pole}
  {L : Plot R} {M : Support A R}
  {W : Scalar (RectLayout A Seam r) L M}
  {V : Scalar (NullLayout A Seam r) L M}
  {F : SensorSystem R C}

theorem nullData (n : NullLaw V) (out : ∀ d, NullOutputs W V (F.eval d))
    (s : ∀ d, SharpInputs W (F.eval d)) (hr : 0 ≤ mass r) :
    (V.restrict (wideNull_le_null hr)).NullData F ⊥ := by
  exact Bridge.nullData n out s hr

end BSD.P2.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
