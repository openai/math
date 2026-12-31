module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Reward
public import OAI.NumberTheory.Langlands.BlochKato.OpticsDefs
public import OAI.NumberTheory.Langlands.UFrame.NSABasic

/-!
# Solar snapshots

Observation of a chart, at chosen phases and temperatures on a law.
Used through indicators from the calibration; also on activated charts.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal

open EN Lab Probability.Langlands.Cov Filter MeasureTheory
open scoped Topology

/-- Eye requirements where we observe the chart. No measurability will be
used here (thus the measure is hidden). -/
structure Resolves {Ω : Type} {X : Geo finiteKit} (e : Eye X Ω) : Prop where
  cone : IsCone X
  law : ∃ (_ : MeasurableSpace Ω) (μ : Measure Ω), e.Law μ
  prism : e.Prismatic

theorem Resolves.of {Ω : Type} [MeasurableSpace Ω] {X : Geo finiteKit} [IsCone X]
    {e : Eye X Ω} {μ : Measure Ω} (law : e.Law μ) (p : e.Prismatic) : Resolves e :=
  ⟨inferInstance, ⟨_, μ, law⟩, p⟩

variable {I m : Type} [Fintype m] [DecidableEq m]
  {L : I → Lab finiteKit} {X : I → Geo finiteKit} {Ω : I → Type}
  (U : UFrame I) (r : ℝ)
  (e : ∀ i, Eye (X i) (Ω i)) (w : ∀ i, Ω i)
  (x : ∀ i, Point m → State (X i) (L i))

/-- The normalized reward on a chart. -/
def snapshot : Reward L m :=
  fun t P => (limUnder U.f fun i => (e i).J (x i P) (t i) (w i) - (e i).J (x i 1) (t i) (w i))/r

/-- Metric and all solar distances asymptotically exact on the chart.
These suffice for JLaw, without ambient chart compatibility. -/
structure Exposure : Prop where
  pos : 0 < r
  resolves : ∀ᶠ i in U.f, Resolves (e i)
  metric (P Q) :
    Tendsto (fun i => dist (x i P) (x i Q)) U.f (𝓝 (√r * dist P Q))
  solar (P Q) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun i => (e i).δ (x i P) (x i Q) s (w i)) U.f (𝓝 (s * (√r * dist P Q)))

end OAI.NumberTheory.Langlands.BlochKato.Cal
