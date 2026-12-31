module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Exhibit
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Needle
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.Glass
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Basics
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Pins


open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.LayerGeneration

open Analysis.AsymptoticField Filter Purify

structure Needle.Valid (n : Needle) : Prop extends n.OK where
  aperture : Aperture n.p n.booth
  optical : Purify.Optical n.p n.booth
  upper : n.L ≤ n.p.tierBudget 110000

structure Zenith (p : TierBudgets) (k : ℕ) : Prop where
  /-- Prep theorem in the deployment geometry.

  Choice of reference motion and guaranteed chamber estimates. See
  `Plan.Ready` for the quantifiers (further inputs after setting the motion).
  -/
  prepare : ∀ n : Needle, n.p = p → n.Valid →
    ∃ pre P, n.Relates pre P ∧ P.Ready p k

/-- Ordinary preparation theorem: for any output derivative budget,
the preparation conclusion holds at sufficiently separated tiers. -/
class ZenithTheory : Prop where
  reaches (k : ℕ) : ∀ᶠ p in funded, Zenith p k

class Summit [Cache] : Prop where
  reaches : Ev i, Zenith (Cache.p i) 500

/-- Supply the theorem on a common cache fulfilling the pin specifications. -/
theorem summit [ZenithTheory] (c : ℝ) :
    ∀ᶠ (_q : Params) in separated, ∀ [Scale],
    ∃ _cache : Cache, (Ev i, c ≤ (Cache.p i).hard) ∧ Cache.Pins ∧ Summit := by
  filter_upwards [fund ((Tuned.hard_big c).and (ZenithTheory.reaches 500))] with q h
  intro _
  obtain ⟨f, hf⟩ := Eventually.choice h
  let cache : Cache := ⟨f⟩
  exact ⟨cache, hf.mono (fun _ h => h.2.1), ⟨hf.mono (fun _ h => h.1)⟩,
    ⟨hf.mono (fun _ h => h.2.2)⟩⟩

end VorticityPreparation.LayerGeneration

end

end OAI.MathematicalPhysics.NavierStokes
