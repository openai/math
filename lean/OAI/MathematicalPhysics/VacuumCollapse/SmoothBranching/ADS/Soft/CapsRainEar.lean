module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.CapsWind
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Yard
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Ray.Core

/-!
# Angular forcing

See ADS ysoft, especially the radial forcing and extraction of
a net kick. Here we specify window hypotheses, cost criteria,
and the integral used for testing against kernels.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft

set_option autoImplicit false

@[expose] public section
noncomputable section

open RM Ultra Micro Years WGeo

/-- Kernel evaluated on a ray, with momentum radius. -/
def sampleRay (K : ESU → S2 → ℂ) (t : ℝ) (p : Ray.Point) : ℂ :=
  rad p.2 • K (t, p.1) (sph.toSph p.2)

variable [Request] [Design] [Scene]

/-- Integrate a test along the marked rays and their mirrors,
against a windowed angular density. -/
def markIntegral [Yard] [UIdx] (γ : ℝ → Dens) (K : ESU → S2 → ℂ) : ℂ :=
  ∫ n : S2, (∫ t : ℝ, γ t n •
    (sampleRay K t (Ray.flow Yard.dome .pos 0 t (1, n.1)) +
     sampleRay K t (Ray.flow Yard.dome .pos 0 t (-1, -n.1)))) ∂area2

/-- A (possibly partial) density window at launch. -/
structure Drip (γ : Hy (ℝ → Dens)) : Prop where
  supp : Ev (∀ t ∉ Set.Icc (0 : ℝ) 100, γ t = 0)
  jets (t : Hy ℝ) (n : Hy S2) :
    AllJetAt puff 1 (fun x => γ x.1 (sph.toSph x.2)) (t, n.1)

/-- Basic unit cost. -/
structure RainCost (i : HPane) (x : Hy Wave) : Prop where
  score : Score 0.1 x
  near : Near x i
  price : OBall puff (full 0.01) x m

variable [Pace]

/-- Admissible day and density. -/
structure RainDay [Span] (j : Hy ℕ) (ρ : Hy Dens) : Prop where
  mem : Ev (j ∈ Finset.Ico 10 pulseDay)
  spray : Spray ρ
  dry : Ev (tT ≠ fullT) → Ev (ρ = 0)

/-- Launch window and regular day costs. -/
class RainOK [Rain] : Prop where
  zero [Span] [GoodSpan] : Ev (rainfall 0 = 0)
  drip [Span] [GoodSpan] {γ : Hy (ℝ → Dens)} :
    Drip γ → RainCost 0 (rainfall γ)
  day [Span] [GoodSpan] {j : Hy ℕ} {ρ : Hy Dens} :
    RainDay j ρ → RainCost (paneAt (date j)) (rain j ρ)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft
