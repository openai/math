module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Evaluation

/-!
# Direct criteria: convolution conditions

This file isolates the definitions for two arithmetic conditions: finite
product tilt convolution and calibration of evaluation spaces.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Capsule

open Arith Filter MeasureTheory Set
open scoped Ac Topology

variable {R : Arith}

section
variable [Coherent R]

/-- Tilt charge, bonuses by layer pairing (use finite flags). -/
def bill (A : R.Bundle) (fs : List (Score A.Cut)) (X : A.Cut) : EReal :=
  A.d X + ((fs.map (fun F => ∫ t, R.rank (X ⊓ F.ge t).obj -
    (if t ≤ 0 then R.rank X.obj else 0))).sum : ℝ)

/-- Slope law by the variational call identity and moments. -/
structure Slope (A : R.Bundle) (fs : List (Score A.Cut)) (μ : Measure ℝ) : Prop where
  finite : IsFiniteMeasure μ
  integrable : Integrable id μ
  mass : μ.real univ = A.rank
  mean : ↑(∫ s, s ∂μ) = bill A fs ⊤
  call (t : ℝ) :
    IsGreatest (range fun X => bill A fs X - ↑(t * R.rank X.obj))
      ↑(∫ s, max (s - t) 0 ∂μ)

end

/-- Convolution, for every paired product of finite flags. -/
def Tilts (R : Arith) [Coherent R] : Prop :=
  ∀ (A B : R.Bundle) {fs gs hs},
    TensorList fs gs hs →
    (∀ F ∈ fs, F.FiniteStep) → (∀ G ∈ gs, G.FiniteStep) → (∀ H ∈ hs, H.FiniteStep) →
    ∀ (μ ν κ : Measure ℝ), Slope A fs μ → Slope B gs ν →
      Slope (A.tensor B) hs κ → κ = μ ∗ ν

variable {v : R.Place}

/-- Law of displacement **of y from x**. For each threshold,
witness a lattice sum (`z`); `i` exhibits the inclusion. -/
structure ShiftLaw (weight : R.C → ℝ) {A} (x y : v.Lat A) (μ : Measure ℝ) : Prop where
  finite : IsFiniteMeasure μ
  integrable : Integrable id μ
  mass : μ.real univ = A.rank
  call (t : ℝ) : ∃ z : v.Lat A, IsLUB {x.move t, y} z ∧
    let M := (x.move t).form.rep
    let N := z.form.rep
    ∃ i : Mor M.obj N.obj, M.map N i = aid _ ∧
      (∫ s, max (s - t) 0 ∂μ) = weight i.range.quot

/-- Evaluation space and its lengths; duplicate coordinates allowed. -/
structure Lens (v : R.Place) where
  Ω : Type
  [top : TopologicalSpace Ω]
  [meas : MeasurableSpace Ω]
  [borel : BorelSpace Ω]
  [t2 : T2Space Ω]
  [compact : CompactSpace Ω]
  law : Measure Ω
  [prob : IsProbabilityMeasure law]
  [regular : law.Regular]
  [pos : law.IsOpenPosMeasure]
  len : Ω → R.C → ℝ

attribute [instance] Lens.top Lens.meas Lens.borel Lens.t2 Lens.compact
  Lens.prob Lens.regular Lens.pos

/-- Ordinary length barycenter with displacement convolution. -/
structure Lens.Valid (D : Lens v) : Prop where
  state (e) : v.IsState (D.len e)
  continuous (X : R.C) : Continuous fun e => D.len e X
  integral : ∀ ⦃X⦄, v.IsLocal X → (∫ e, D.len e X ∂D.law) = v.len X
  conv (e) {A B : R.Bundle} (x y : v.Lat A) (u w : v.Lat B) (μ ν κ : Measure ℝ) :
    ShiftLaw (D.len e) x y μ → ShiftLaw (D.len e) u w ν →
    ShiftLaw (D.len e) (x.tensor u) (y.tensor w) κ →
    κ = μ ∗ ν

/-- View the evaluations chosen by our arithmetic formalization as a lens. -/
def expected (v : R.Place) : Lens v where
  Ω := v.Eval
  law := v.law
  len := Place.Eval.len

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Capsule
