module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.Sun
public import Mathlib.MeasureTheory.Function.AEMeasurableOrder

/-!
# Phase measurability of reading in scopes

For fixed generic scores, joint distances of their solar images (and
aperture views) are ae-measurable, if the observations vary via
measurable heights. No countability or separability of scores is
assumed. Endpoints in the varying target room are otherwise taken
to be images of fixed raw points.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

namespace Scope

open MeasureTheory

variable {L W Ω : Type} [CompleteLattice L] [Ranked L] [Lattice W] [MeasurableSpace Ω]
variable (R : Ω → Scope L W) (μ : Measure Ω)

/-- Assumes the same seen worlds, and only countably many choices of
recipe (i.e. choice of a local unit), up to null sets. -/
structure Recorded : Prop where
  valid (ω) : (R ω).Valid
  sees (ω v) : (R ω).Sees = (R v).Sees
  good (ω v) : (R ω).Good = (R v).Good
  meas (u) : (∀ ω, (R ω).Sees u) → AEMeasurable (fun ω => (R ω).height u) μ
  split : ∃ c : Ω → ℕ, AEMeasurable c μ ∧ ∃ s : Set Ω,
    (∀ᵐ ω ∂μ, ω ∈ s) ∧ ∀ ω ∈ s, ∀ v ∈ s, c ω = c v →
      (R ω).base = (R v).base ∧ (R ω).slide = (R v).slide ∧ (R ω).strip = (R v).strip

/-- Scalar observables. -/
structure Observable : Prop where
  dist_pt (u v) : AEMeasurable (fun ω => dist ((R ω).pt u) ((R ω).pt v)) μ
  dist_sun_pt (x u) : AEMeasurable (fun ω => dist ((R ω).sun x) ((R ω).pt u)) μ
  dist_sun (x y) : AEMeasurable (fun ω => dist ((R ω).sun x) ((R ω).sun y)) μ
  J_pt (x u) : AEMeasurable (fun ω => (R ω).J x ((R ω).pt u)) μ
  J_sun (x y) : AEMeasurable (fun ω => (R ω).J x ((R ω).sun y)) μ
  dist_view (w x y) : AEMeasurable (fun ω => dist ((R ω).view w x) ((R ω).view w y)) μ

class MeasAPI : Prop where
  obs {L W Ω : Type} [CompleteLattice L] [Ranked L] [CutOK L] [Lattice W] [MeasurableSpace Ω]
    {R : Ω → Scope L W} {μ : Measure Ω} : Recorded R μ → Observable R μ

variable {R μ}

theorem Recorded.obs [CutOK L] [MeasAPI] (h : Recorded R μ) : Observable R μ :=
  MeasAPI.obs h

end Scope

end OAI.NumberTheory.Langlands.BlochKato.Section
