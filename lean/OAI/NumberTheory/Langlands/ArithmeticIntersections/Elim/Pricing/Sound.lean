module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Pricing.Unpack
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpansCompatibleAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpansMetricAPI.SegmentMetricAPI

/-!
# Conditions on the framed degrees

Given grid, density and the reverse criterion, we can apply the envelope
and the spanning-form tests. Paper 1.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Pricing

open scoped Ac
open Arith WireSys Symbols

variable {C : Ac.{0}} [Tensor C] {S : Symbols C} {W : WireSys C} (P : Pricing S W)

section
variable {D : Ac.{0}} [Tensor D] [Abel D] [Measured D] [TensorMeasured D]
  [LengthComplete D] {F : TFun C D} (e : W.EmbOver F (ofCategory D)) (he : e.FrameOnto)

/-- Grid, reverse criterion, density. -/
structure Sound : Prop extends P.FramedGrid e he where
  dense {X} (x : S.Framed F X) :
    Dense {p : Sb X | P.framedDegree e he x p ≠ ⊥}
  reverse {X Y} (x : S.Framed F X) (y : S.Framed F Y) :
    (Sb.pair X Y).Reverse (P.framedDegree e he x) (P.framedDegree e he y)
      (P.framedDegree e he (x.tensor y))

end

namespace Stamped

variable {P} {R : Arith} {F : TFun C R.G}
  {e : W.EmbOver F R.wireSys} {he : e.FrameOnto}
  (K : P.Stamped e he)

def range (X : R.G) (L : Form X) : Prop := ∃ x, K.form x = L

include K in
theorem trimmed (hF : F.SubquotDense) : Trimmed R where
  generated Y := by
    obtain ⟨A, Z, i, p, hi, hp⟩ := hF Y
    let d := i.range.incl_monic.iso hi i.range.range_incl
    exact ⟨(K.form (.of F (S.base A))).rep, i.range, d.hom ≫ₐ p, d.hom_epic.seq hp⟩

theorem degree_form [Coherent R] {X} (x : S.Framed F X) :
    (K.form x).degree = P.framedDegree e he x := Degree.ext (K.d x)

theorem compatible [SpansMetricAPI] [SpansCompatibleAPI] [lc : LengthComplete R.G]
    (h : P.Sound e he) (hs : Form.Spans K.range) : Compatible R ∧ IsDense R := by
  have : Coherent R := by
    apply SpansMetricAPI.coherent K.range hs
    · rintro X _ ⟨x, rfl⟩
      obtain ⟨c, hc⟩ := (P.framedDegree e he x).bounded
      exact ⟨c, fun U => (K.d x U).trans_le (hc _)⟩
    · rintro X _ ⟨x, rfl⟩
      rw [funext (K.d x)]
      exact (P.framedDegree e he x).usc
  constructor
  · apply SpansCompatibleAPI.compatible K.range hs
    rintro X Y _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    rw [Form.Reverse, ← K.tensor, K.degree_form, K.degree_form, K.degree_form]
    exact h.reverse x y
  · apply SpansMetricAPI.dense K.range hs
    rintro X _ ⟨x, rfl⟩
    rw [funext (K.d x)]
    exact h.dense x

end Stamped

/-- We can find an arithmetic realizing framed symbols with the metric properties
other than torsion completeness. -/
theorem sound_stamped {D : Ac.{0}} [Tensor D] [Abel D] [Measured D] [TensorMeasured D]
    [LengthComplete D] [QLinear D]
    [EnvelopeAPI] [SpansMetricAPI] [SpansCompatibleAPI]
    {F : TFun C D} (e : W.EmbOver F (ofCategory D)) (he : e.FrameOnto)
    (h : P.Sound e he) :
    ∃ T : (Gen.ofMeasured D).Over, Compatible T.toArith ∧ IsDense T.toArith ∧
      Nonempty (P.Stamped (R := T.toArith) e he) := by
  let E := (P.proto e he h.toFramedGrid).envelope
  let K := Stamped.ofEnvelope E
  have hs : Form.Spans K.range := by
    intro _ M
    obtain ⟨_, x, hx⟩ := E.interval M
    exact ⟨_, _, ⟨x, rfl⟩, hx⟩
  have hE := K.compatible (lc := inferInstanceAs (LengthComplete D)) h hs
  exact ⟨E.over, hE.1, hE.2, ⟨K⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Pricing
