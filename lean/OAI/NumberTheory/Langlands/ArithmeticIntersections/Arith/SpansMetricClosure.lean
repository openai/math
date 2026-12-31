module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.SegmentBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpansMetricAPI.SegmentMetricAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.Sq.SqLength

/-!
# Metric properties from a spanning family
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

variable {R : Arith} {X Y : R.G} {L : Form X} {M : Form Y}

namespace Form

theorem Segment.rational_push {q : Sq X Y} (h : L.Segment M q)
    {U : Sb X} (hu : L.Rational U) : M.Rational (q.push U) := by
  rw [← h.rational_pull, q.pull_push]
  exact Bundle.Rational.sup
    (Bundle.Rational.inf hu (d_ne_bot.mp h.hi)) (d_ne_bot.mp h.lo)

namespace Interval

theorem bounded (h : L.Interval M) (hb : ∃ c : ℝ, ∀ U, L.d U ≤ c) :
    ∃ c : ℝ, ∀ U, M.d U ≤ c := by
  obtain ⟨q,h⟩ := h
  obtain ⟨c,hc⟩ := hb
  let a := (L.d q.lo).toReal
  have ha : L.d q.lo = (a : EReal) := (EReal.coe_toReal (L.d_ne_top _) h.lo).symm
  refine ⟨c - a, fun U => ?_⟩
  have h' := hc (q.pull U)
  rw [h.d_pull, ha] at h'
  rw [← (EReal.addLECancellable_coe a).add_le_add_iff_left, ← EReal.coe_add]
  simpa using h'


theorem usc (h : L.Interval M) (hu : UpperSemicontinuous L.d) :
    UpperSemicontinuous M.d := by
  obtain ⟨q,h⟩ := h
  intro V c hc
  have s : StrictMono (fun x => L.d q.lo + x) := by
    rw [← EReal.coe_toReal (L.d_ne_top _) h.lo]
    intro x y he
    exact lt_of_not_ge fun h => he.not_ge ((EReal.addLECancellable_coe _) h)
  have hv : L.d (q.pull V) < L.d q.lo + c := by
    rw [h.d_pull]
    exact s hc
  have hi : ContinuousAt q.pull V := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    exact ⟨ε,hε,fun _ h => (q.dist_pull ..).trans_lt h⟩
  filter_upwards [hi.tendsto.eventually (hu _ _ hv)] with W hW
  rw [h.d_pull] at hW
  exact s.lt_iff_lt.mp hW

theorem dense (h : L.Interval M) (hd : Dense {U | L.Rational U}) :
    Dense {V | M.Rational V} := by
  obtain ⟨q,h⟩ := h
  intro V
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨U,hu,hU⟩ := Metric.mem_closure_iff.mp (hd (q.pull V)) ε hε
  refine ⟨q.push U,h.rational_push hu,?_⟩
  rw [← q.push_pull V]
  exact (q.dist_push_le ..).trans_lt hU

end Interval
end Form

theorem SpansMetricAPI.proved : SpansMetricAPI where
  coherent p hs hb hu := by
    refine { bounded := ?_, usc := ?_ }
    · intro A
      obtain ⟨_,_,hl,h⟩ := hs A.form
      simpa only [Bundle.d_form] using h.bounded (hb _ _ hl)

    · intro A
      obtain ⟨_,_,hl,h⟩ := hs A.form
      rw [← funext A.d_form]
      exact h.usc (hu _ _ hl)
  dense p hs hd := by
    constructor
    intro A
    obtain ⟨_,_,hl,h⟩ := hs A.form
    simpa only [Bundle.rational_form] using h.dense (by
      simpa only [Form.d_ne_bot] using hd _ _ hl)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
