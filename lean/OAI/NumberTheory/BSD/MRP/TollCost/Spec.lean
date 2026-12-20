module
public import OAI.NumberTheory.BSD.MRP.Toll
public import OAI.NumberTheory.BSD.MRP.Move
public import OAI.NumberTheory.BSD.MRP.Match.Defs
public import OAI.NumberTheory.BSD.C05.Sep.PermCost
public import OAI.NumberTheory.BSD.C08.Slot.Core

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.MRP

open ShaFiniteness Stage Stage.Obj HeckeWeil.AR

/-- An initial sector flag with bounded coordinate shifts determines
a toll on all banks. Using price unit `w` at least shift times
root number of positions, the toll costs are the RMS displacements
of the joint actions divided by `w`. (The displacement function used
in the formula is intended to be meaningful on units.) The bit budget
is twice the similarly normalized bit displacement. -/
class ConcreteToll : Prop where
  produce {C : Stage} [C.Full] [C.Tensor] [C.TensorFlat] [C.TensorVol] [Slot.Core C]
      {S ι : Type} [Fintype S] [Fintype ι]
      {X : S → C.Obj} (π : S → Equiv.Perm ι) (F : (C.pi X).Flt)
      (hx : 0 < (C.pi X).vol)
      {L w : ℝ} (hL : 0 < L) (hw : 0 < w) (hscale : L * √(Fintype.card ι) ≤ w)
      (hlag : ∀ i j t, (maskHom X {s | π s i = j}).map (cut F t) ≤ cut F (t - L)) :
    ∃ T : Toll C ι, T.bit = 2 * √(permCost π F) / √(C.pi X).vol / w ∧
      ∀ (B : Bank C ι) (u : B.End),
        move (pushF B.obj.tensRight.cut F) (B.actAll X π u) =
          T.cost u * w * √((C.pi X).vol * B.obj.vol)

end OAI.NumberTheory.BSD.MRP
