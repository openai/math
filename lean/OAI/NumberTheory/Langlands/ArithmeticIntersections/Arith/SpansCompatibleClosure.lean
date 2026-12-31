module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpansCompatibleAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CompatibleOf
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormUnit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree
import OAI.NumberTheory.Langlands.SqReverse
import OAI.NumberTheory.Langlands.DegreeReverse

/-! Closure for spanning-form test. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

theorem spansCompatibleAPI : SpansCompatibleAPI := by
  constructor
  intro R _ p spread test
  have swap {X Y : R.G} {L : Form X} {M : Form Y} (h : L.Reverse M) :
      M.Reverse L := by
    apply h.braid
    intro U
    rw [← L.reframe_tBraid M]
    exact Form.d_reframe_push ..
  have descend {X X' Y : R.G} {L : Form X} {M : Form Y} {L' : Form X'}
      (h : L.Reverse M) (g : L.Interval L') :
      L'.Reverse M := by
    obtain ⟨q,hq⟩ := g
    exact q.reverse_left h hq.lo hq.hi hq.d_pull (hq.tensor M.segment_refl).d_pull
  apply Compatible.of_callUpper
  intro A B
  obtain ⟨_,_,hL,g⟩ := spread A.form
  obtain ⟨_,_,hM,k⟩ := spread B.form
  have h := descend (swap (descend (test _ _ _ _ hM hL) k)) g
  have d (C : R.Bundle) : C.form.degree = C.degree := by
    ext U
    exact C.d_form U
  unfold Form.Reverse at h
  rw [Bundle.tensor_form, d, d, d] at h
  exact h.callUpper

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
