module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Station
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ShortWorks
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Restr
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station.Works
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.RegularSES
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Conjugation

/-!
# Exactness for designated sequences

`ses_plus`: the leg sheaf respects designated short exact sequences,
for a positive letter, by checking exactness on ordinary slices.
Also `ses_qslot`: SES property descends at slots.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat Log

namespace WX
variable {C : Context} (W : WX C)

theorem ses_plus (A B E : Primary) {f : A.obj ⟶ B.obj} {g : B.obj ⟶ E.obj}
    (h : Coeff.Designated f g)
    (x : W.I) {c : W.α → ℝ} (hc : Bound.Lin W.b.u c) (hb : W.b.Light) :
    IsSES (W.station.evalX0 (fun i => WOp.mapPlus A B f x (c i)))
      (W.station.evalX0 (fun i => WOp.mapPlus B E g x (c i))) := by
  exact W.straight A B E h x hc hb

end WX

namespace Station.Has

variable {α I : Type} {R : Realization} [R.World] {b : Budget α} {B : α → AxBlock ℝ I}
variable {T : Type} [AddCommGroup T] [PartialOrder T] [IsOrderedAddMonoid T]
variable [Finite I] [LinearOrder I] {D : Dial b I T}
variable {S : Station R B D} {x y z : α → Wrd I}
variable {f : ∀ i, WOp (x i) (y i)} {g : ∀ i, WOp (y i) (z i)}

theorem ses_qslot (hf : S.Has [] 0 f) (hg : S.Has [] 0 g)
    (h : IsSES (S.evalX0 f) (S.evalX0 g))
    {ps : List (Cut T)} (hx : S.Slot ps x) (hy : S.Slot ps y) (hz : S.Slot ps z) :
    IsSES (S.eval0 ps f) (S.eval0 ps g) := by
  unfold Station.eval0
  rw [← hf.evalX_qslot hx hy, ← hg.evalX_qslot hy hz, Sat.nat_qslot, Sat.nat_qslot]
  exact hz.reg.ses h

end Station.Has
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
