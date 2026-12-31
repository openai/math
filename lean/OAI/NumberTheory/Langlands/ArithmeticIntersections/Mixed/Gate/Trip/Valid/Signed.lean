module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Gate.IntervalMark
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Gate.Trip.Valid.MarkEmit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Gate.Trip.DryAt
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Gate.Dike
import OAI.NumberTheory.Langlands.Tilt.TiltClosed

/-!
# The dry path is signed
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Gate.Trip

open ArithmeticGeometry.Langlands
open Arith First

variable [HaveSun] {B : Base} [B.Valid] {T : PlaceTower} {k : ℕ}
  {z : Stage B T k} {p : Nat.Primes} {F : GField} {s : Trip z p F}

open Jensen Rack
variable [Digit.API] [BoxBranchAPI] [ShowsAPI] [DeleteAPI.{0,0}]
  [NatTransferWorks.{0,0}] [TransferAPI.{0,0}]

theorem Valid.signed (h : s.Valid) {v} (hm : s.Matches v) (joint : z.D.marking.Joint)
    (i) (e : (B.prime p).Eval)
    {S : Study (Tilt p (Cp p))} {V} (dom : S.Domain V) {c : Cue p}
    (hc : c.Good S V s.q.b) :
    SignedOn e.system V (z.D.marking p e S V) .neg
      (fun x => s.dryAt i e (c.y x) (c.t x)) := by
  have he : MarkOn e.system V (z.D.marking p e S V)
      (fun x => s.emitAt i e (c.y x) (c.t x)) := by
    obtain ⟨a,_,speed⟩ := h.emit_speed hm i
    exact interval_mark dom.isOpen s.q.b.high (fun _ hx => speed e _ (hc.thick hx))
      (h.mark_fixed i e dom hc s.q.b.zero joint)
      (h.mark_fixed i e dom hc ⟨s.q.b.high.le,le_rfl⟩ joint) hc.harm (fun _ => hc.height)
  exact cropCap_signed (z.d.crop i) e (he.signed .neg) hc.harm

theorem Valid.dike (h : s.Valid) {v} (hm : s.Matches v) (joint : z.D.marking.Joint)
    (i) (e : (B.prime p).Eval) : Dike s.q.r s.q.ι s.q.b (s.dryAt i e) where
  cont := h.dryAt_cont hm i e
  same := s.dryAt_same i e
  cues dom hc := ⟨_,joint p e dom,h.signed hm joint i e dom hc⟩

end Gate.Trip

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
