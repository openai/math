module

public import OAI.NumberTheory.BSD.C05.Grid.Select.FinProb
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Topology.Compactification.StoneCech
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter MeasureTheory Topology
namespace OAI.NumberTheory.BSD.C05
universe u v

/-- A probability space with full support. -/
structure OpenProb where
  Ω : Type*
  [topo : TopologicalSpace Ω]
  [meas : MeasurableSpace Ω]
  [borel : BorelSpace Ω]
  μ : Measure Ω
  [prob : IsProbabilityMeasure μ]
  [pos : μ.IsOpenPosMeasure]

attribute [instance] OpenProb.topo OpenProb.meas OpenProb.borel OpenProb.prob OpenProb.pos

/-- A sequence of finite experiments. -/
structure Samples where
  stage : ℕ → FinProb.{u}

/-- The filter on stages. -/
abbrev sampleFilter : Filter ℕ := (hyperfilter ℕ).toFilter

namespace Samples
variable (S : Samples)

/-- The sample space combining all stages. -/
abbrev Space := (n : ℕ) × (S.stage n).Ω

/-- Stage expectations. -/
def expect (f : S.Space → ℝ) (n : ℕ) : ℝ := (S.stage n).E (fun i => f ⟨n, i⟩)

/-- Uniform integrability of a real observable along the ultrafilter on stages,
expressed as a mean excess bound. -/
def UI (f : S.Space → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 ≤ K ∧
    ∀ᶠ n in sampleFilter, S.expect (fun w => max (|f w| - K) 0) n ≤ ε

lemma expect_mono {f g : S.Space → ℝ} (h : ∀ w, f w ≤ g w) (n : ℕ) :
    S.expect f n ≤ S.expect g n :=
  FinProb.E_mono _ fun _ => h _

lemma expect_const (c : ℝ) (n : ℕ) : S.expect (fun _ => c) n = c := FinProb.E_const _ _

lemma expect_add (f g : S.Space → ℝ) (n : ℕ) :
    S.expect (fun w => f w + g w) n = S.expect f n + S.expect g n :=
  FinProb.E_add _ _ _

lemma expect_sub (f g : S.Space → ℝ) (n : ℕ) :
    S.expect (fun w => f w - g w) n = S.expect f n - S.expect g n :=
  FinProb.E_sub _ _ _

lemma expect_const_mul (c : ℝ) (f : S.Space → ℝ) (n : ℕ) :
    S.expect (fun w => c * f w) n = c * S.expect f n :=
  FinProb.E_const_mul _ _ _

lemma expect_nonneg {f : S.Space → ℝ} (h : ∀ w, 0 ≤ f w) (n : ℕ) :
    0 ≤ S.expect f n := by
  simpa only [expect_const] using expect_mono S h n

end Samples

/-- A probability law realizing the ultralimit. -/
structure Loeb (S : Samples.{u}) (P : OpenProb.{v}) where
  point : P.Ω → Ultrafilter S.Space
  continuous : Continuous point
  tendsto (g : Ultrafilter S.Space → ℝ) (hg : Continuous g) :
    Tendsto (S.expect (fun w => g (pure w))) sampleFilter (𝓝 (∫ x, g (point x) ∂P.μ))

namespace Loeb

/-- Observable has a given ultralimit everywhere in our realization. -/
def Realizes {S : Samples} {P : OpenProb} (L : Loeb S P)
    {X : Type*} [TopologicalSpace X] (f : S.Space → X) (F : P.Ω → X) : Prop :=
  ∀ x, Tendsto f (L.point x) (𝓝 (F x))

end Loeb

end OAI.NumberTheory.BSD.C05
