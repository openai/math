module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Gate.Flood
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Gate.Trip.Valid.Signed
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Gate.Trip.Tail
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Gate.Trip.Valid.Print
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking.FlueAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Stream.AtStamp

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Gate.Ink
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.FlowTrial
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SampleAPI

/-!
# The flood for the dock
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Gate.Trip

open ArithmeticGeometry.Langlands
open Arith First

variable [HaveSun] {B : Base} [B.Valid] {T : PlaceTower} {k : ℕ}
  {z : Stage B T k} {p : Nat.Primes} {F : GField} {s : Trip z p F}

def sampleLink {e : (B.prime p).Eval} (w : (z.r.prime p).Sample e)
    (hx : 0 < z.d.X.rank) :
    w.flue.Link (fun i => (z.d.crop i).out) (z.d.X.row hx) := z.d.bridge

theorem Valid.rel (h : s.Valid) {e : (B.prime p).Eval} (w : (z.r.prime p).Sample e)
    (hx : 0 < z.d.X.rank) {y t} (ok : s.OK y t) :
    w.flue.Rel (sampleLink w hx) (fun j => s.dryAt j.1 j.2 y t ⊔ 0)
      (s.stream.act e hx y t) := by
  simp only [← h.eval_filled ok]
  exact w.reaches_grow (A := fun i => (z.d.crop i).out) (B := z.d.X.row hx)
    z.d.bridge ok.mem.1 (fun i => s.filled i y t)

variable [Marking.FlueAPI] [Digit.API] [BoxBranchAPI] [ShowsAPI] [WithLine]
  [Rack.DeleteAPI.{0,0}] [Rack.TransferAPI.{0,0}] [Rack.NatTransferWorks.{0,0}]
  [GoodModelAPI] [B.R.GroupingKit] [SystemGrouping B.R] [EvalRank]

theorem Valid.flood (h : s.Valid) (tail : s.Tail) (joint : z.D.marking.Joint)
    {e : (B.prime p).Eval} (hm : B.Matches T e s.q.ι)
    (w : (z.r.prime p).Sample e) (hx : 0 < z.d.X.rank) :
    Flood e hx s.q.r s.q.ι s.q.a s.q.b (sampleLink w hx) s.stream
      (z.hub.taper p s.q.r s.q.u) (fun j => s.dryAt j.1 j.2) := by
  obtain ⟨v,hv,he⟩ := matching hm
  exact {
    valid := Marking.FlueAPI.valid w
    widen := h.task.widen
    rel hy ht := h.rel w hx ⟨hy,ht⟩
    same hy hz cl ht le j := s.dryAt_same _ _ hy hz cl ht le
    touch ht := s.stream.atStamp e hx (h.good_ramp _ _) _ ht.mem.1 (h.stamp hm hx ht)
    tail ht := tail hv he w ht
    test_gap _ := (h.dike hv joint _ _).test_gap
    test_rank _ := (h.dike hv joint _ _).test_rank
  }

theorem Valid.trial [SampleAPI] (h : s.Valid) (tail : s.Tail) (joint : z.D.marking.Joint)
    (hx : 0 < z.d.X.rank) {m : Marking B} (le : z.D.marking ≤ m) :
    s.stream.Trial (ink z.r (fun _ => m)) T s.q.ι s.q.r
      (z.hub.taper p s.q.r s.q.u) s.q.a 0 where
  pos := hx
  meets {e} hm := by
    obtain ⟨w⟩ := SampleAPI.sample (z.r.prime p) e
    exact (h.flood tail joint hm w hx).meets
  visible hm _ _ dom _ hc _ w := by
    obtain ⟨_,fit⟩ := h.task.plan.fit
    refine (h.flood tail joint hm w hx).lift fit h.task.plan.atLoc dom hc (.of_forall ?_)
    obtain ⟨_,hv,_⟩ := matching hm
    intro j
    exact Or.inr ((h.signed hv joint j.1 j.2 dom (hc.mono h.task.widen.le)).of_le
      (le _ _ _ _))

end Gate.Trip

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
