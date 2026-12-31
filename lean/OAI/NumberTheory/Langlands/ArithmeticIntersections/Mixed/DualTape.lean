module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.DualSpindle
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle.Color
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Color.Clustered.Clusters
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.ReversalAPI
public import OAI.NumberTheory.Langlands.ArtinWitness

/-!
# Both tapes associated with a dual spindle
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

variable {B : Base}

namespace DualSpindle

variable (d : DualSpindle B)

abbrev etape : ETape d.E.P 0.54 := d.s.complete d.E.P 1
abbrev color (F : GField) : d.etape.Color F := d.s.color d.E.P 1 F

abbrev tape : Tape B.P 0.54 := d.etape.rev d.r B.P
abbrev label (F : GField) : d.tape.Label F.G := (d.color F).rev d.r B.P

structure Laws : Prop where
  parts : (d.s.parts d.E.P 1).Good d.E.P 1
  etape : d.etape.Valid
  color (F) : (d.color F).Valid
  cell (F) {w} (hw : 0 ≤ w) (H : Box 0.54) {s} (hs : MeasurableSet s) :
    (d.etape.evG H w).push ((d.color F).cell H w s) = d.s.slot w F (H.bar hs)
  refines {F K} (h : F ≤ K) : (d.color K).Refines (d.color F) h
  clustered (F) : (d.color F).Clustered (d.E.pal F)
  localAt (F) {p} (hp : p ∈ (d.E.artin F).retained) :
    (d.color F).LocalAt p ((d.E.artin F).h p)
  turns : d.etape.Turns d.r B.P
  artin (F) : (d.label F).Artin F
  kernel (F) {w} (hw : 0 ≤ w) (f) :
    (d.label F).kernel w f = d.r.cut (d.s.slot w F f)

end DualSpindle

class DualSpindleAPI : Prop where
  laws {B : Base} {d : DualSpindle B} : d.Good → d.Laws

theorem DualSpindle.Good.laws [DualSpindleAPI] {d : DualSpindle B} (h : d.Good) : d.Laws :=
  DualSpindleAPI.laws h

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
