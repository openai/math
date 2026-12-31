module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EnvelopeAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Gen.GenMeasure
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpansMetricAPI.SegmentMetricAPI

/-! # Metric hypotheses in the arithmetic envelope -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Envelope

variable {g : Gen} {P : ProtoTensor g} (E : Envelope P)

def Realized (X : E.R.G) (L : Form X) : Prop :=
  ∃ x, E.form x = L

theorem spans : Form.Spans E.Realized := by
  intro _ M
  obtain ⟨X,x,h⟩ := E.interval M
  exact ⟨X,E.form x,⟨x,rfl⟩,h⟩

theorem d {X} (x : P.Sym X) : (E.form x).d = P.d x := funext <| E.d_eq x

variable [SpansMetricAPI]

theorem coherent [LengthComplete g.G]
    (hb : ∀ X (x : P.Sym X), ∃ c : ℝ, ∀ U, P.d x U ≤ c)
    (hu : ∀ X (x : P.Sym X), UpperSemicontinuous (P.d x)) :
    Coherent E.R := by
  apply SpansMetricAPI.coherent _ E.spans
  · rintro X _ ⟨x,rfl⟩
    rw [E.d]
    exact hb X x
  · rintro X _ ⟨x,rfl⟩
    rw [E.d]
    exact hu X x

theorem dense (hd : ∀ X (x : P.Sym X), Dense {U | P.d x U ≠ ⊥}) :
    IsDense E.R := by
  apply SpansMetricAPI.dense _ E.spans
  rintro X _ ⟨x,rfl⟩
  rw [E.d]
  exact hd X x

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Envelope
