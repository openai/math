module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Engine.ToSt
public import OAI.NumberTheory.Langlands.ED.Scalar.Calibration
public import OAI.NumberTheory.Langlands.ED.StrictGauge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import OAI.NumberTheory.Langlands.FundamentalCurve.Meter.Priced

/-!
# Frame API

Before specializing to Levels.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve
@[expose] public section

open ArithmeticIntersections ED Shadow Forms

/-- Unary calibration available. -/
class HaveFrameCalibration [Division] : Prop where
  arith {R : Arith} [R.Coherent] {s : Scalar R} (hs : s.Valid)
      {k : Type} [Field k] [Uncountable k] [Algebra K0 k] [Points k]
      [Points.HeightAPI k] [Points.FramesAPI k] (t : k →+* R.k) : s.Calibration t
  engine {R : Arith} [R.Coherent] {s : Scalar R} (hs : s.Valid)
      {G : Ground} {A : Arena G} {k : Type} [Field k] [Uncountable k]
      [Algebra K0 k] [Points k] [Points.HeightAPI k] [Points.FramesAPI k]
      {W : Wires A k} [W.Laws] {e : W.Engine R} (he : e.Valid)
      (hw : ∀ X, 0 < W.size X → (W.meter X).Priced) : e.Calibrated s

/-- Production of strict frames available. -/
class HaveStrictFraming [Division] : Prop where
  arith {R : Arith} {s : Scalar R} (hs : s.Valid)
      {k : Type} [Field k] [Algebra K0 k] {u : k →+* R.k}
      (he : ∀ a, R.kEnd (u (algebraMap K0 k a)) = s a) :
    s.StrictFraming u

/-- Isometric embedding of the visible subspace into stable vectors available.
Assumes calibration. -/
class HaveVisible [Division] : Prop where
  engine {R : Arith} [R.Coherent] {s : Scalar R} (hs : s.Valid)
      {G : Ground} {A : Arena G} {k : Type} [Field k]
      [Algebra K0 k] [Points k] [Points.FramesAPI k]
      {W : Wires A k} [W.Laws] {e : W.Engine R} (he : e.Valid)
      (ht : e.Tensorial) (ho : e.Over s) (hc : e.Calibrated s)
      (hr : ∀ X, 0 < W.size X → (W.meter X).Regular)
      {P : Pool W.Live} {M : Model k P} {F : W.Frame M} {m : Meter k M.R}
      (hw : F.WireStable m) : e.HasToSt s F m

end
end OAI.NumberTheory.Langlands.FundamentalCurve
