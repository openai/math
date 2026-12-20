module

public import OAI.NumberTheory.BSD.C14.Register.Frames
public import OAI.NumberTheory.BSD.C14.Cost.Purse
public import OAI.NumberTheory.BSD.C14.Cost.Defs
public import OAI.NumberTheory.BSD.C03.Slope.Conv

/-!
# Interface between finite lift cost and abstract purse
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C14
open HeckeWeil.AR ShaFiniteness Stage Obj
open scoped HeckeWeil.AR.DualLen

variable {A : AC} [A.Tensor] {w : Word A}

/-- Purse realizing lift cost in every frame. -/
structure Frames.Lifted (F : Frames w) (v : A.Place) (t : ℝ) (p : Purse F.B) : Prop where
  wt : v.n = 1
  pos : 0 < t
  sound : p.Sound
  weigh_send {B S} (f : F.Frame B S) (X : B.DCut) :
    p.weigh (f.send X) = liftPrice v t B X
  sector [A.TorsionComplete] {B S} {ι : Type} [Fintype ι] (f : F.Frame B S)
      (b : Blocks B.DCut ι) (bank : Blocks F.B.L ι)
      (hs : (⨆ i, v.dspec t B (b.block i)) = ⊤)
      (h : ∀ i, f.send (b.block i) = bank.block i) :
    p.Sector S bank

/-- Existence of a purse realizing lift cost. -/
class LiftTheorem : Prop where
  exists_lifted {A : AC} [A.Tensor] [A.Ambient] {w : Word A} (F : Frames w)
      (v : A.Place) (hv : v.n = 1) (t : ℝ) (ht : 0 < t) :
    ∃ p, F.Lifted v t p

end OAI.NumberTheory.BSD.C14
