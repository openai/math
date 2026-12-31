module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Chorus
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas

/-! # Slot crossing -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open CategoryTheory.Langlands

open FundamentalCurve Cyc

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [Evaluators T.K]
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [GenericKit.{0}] [TensorMeasured (FG C)]

open ArithmeticIntersections

def Rhythm (d : Donor T.K) {F : TFun B.R.N (FB C)}
    (f : Cantata d F) (A : T.Atlas) : Prop :=
  ∀ {z z'}, Good z → Good z' → ∀ {q}, Contact q z z' →
  ∀ {i j : Box (1/50)}, j.band = i.band → j.age < i.age →
  ∀ {s : Set T.K} (hs : MeasurableSet s), (∀ g ∈ d.good, ∀ x, x*g ∈ s ↔ x ∈ s) →
  ∀ {w}, d.P * i.age < w →
  ∀ (hw : (A.tape.T w).Neutral) (x y : (T.atLevel d.joined).sys.pred hw.inN),
  T.D.sub.incl ((T.atLevel d.joined).incl x) = A.label.kernel w (i.bar hs) →
  T.D.sub.incl ((T.atLevel d.joined).incl y) = A.label.kernel w (j.bar hs) →
  ∀ {t : ℝ}, 0 < t → t < (i.age - j.age) * i.band.lower * q →
  f.cut z t x ≤ f.cut z' t y

end OAI.NumberTheory.Langlands.ArithmeticShtukas
