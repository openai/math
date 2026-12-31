module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.AngularRank
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.AngularDonor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Probe

/-!
# Probe controls at excursion endpoints

Reflecting proof (ADS `iprice`). Demand probes for the donor construction.
This is similar to requesting rank in the lattice cells, but in the
non-satellite cases we request special probes with sharper control bounds.
We will need these for angular radiation and torque.

* `Tracking`: controls at an ordinary cell.
* `Suited`: a family of probes compatible with rotation to lattice sites,
  effective for local rank and with sharper estimates in ordinary cells.
* `TrackLaw`: existence of such a family.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Ultra Angle Mem Screen Donors

variable [Request] [Design] [Block] [Loom]

def tableTune (table : Word) : Key → Tune
  | (i, none) => .tap i (table i)
  | (i, some k) => .odd i k

def pod (x : Dye) (χ : Key → Signal) : Console :=
  ⟨x.stem, false, χ⟩

variable [Through] [Tide] [Chime]

/-- Controls cancel the detuning. -/
def Console.Kill (r : Console) (a : Aux) (y : Knobs) : Prop :=
  r.Supported y ∧ score (press y r.response) = -score a

/-- Sky controls: the worst cost is in the taps. -/
def SkyBound (y : Knobs) : Prop :=
  ∀ i, y (i, none) * K.sqrt K.logSize ≲ₖ[haze] 1 ∧ ∀ k, High 0 (y (i, some k))

structure Tracking (x : Dye) (χ : Key → Signal) (p : Port) (r : ℝ) (table : Word) : Prop where
  play {k} : (pod x χ).Live k → (tableTune table k).Play x.stem.can r p.ell (χ k)
  static : Tune.hush.Play x.stem.can r p.ell (χ (6, none))
  hush {y} : (pod x χ).Kill (x.stem.reply false .hush (χ (6, none))) y → High 0 y
  sky {y} : (pod x χ).Kill (x.stem.reply false .sky 0) y → SkyBound y
  shove {δ y} : (Tune.shove δ).Allowed x p →
    (pod x χ).Kill (x.stem.reply false (.shove δ) 0) y → High 0 y

variable [Palette] [PaletteAngle] [ProbeTone] [Script] [Keys]

abbrev stopDye (p : Port) (σ : K) : Dye := Palette.go p 1 σ 0

structure Suited (χ : Port → Key → Signal) : Prop where
  broad {p} : p ∈ all → ∀ r : ℝ, Low r p.ell → ∀ k, BroadAt r (χ p k)
  lifts (k) : LiftsOn (fun z => χ z.1 k z.2) (all ×ˢ Set.univ)
  probe_at {i} : i ≠ 0 → Script.t i = 1 → ∀ k t,
    Keys.probe i k t =
      Spectrum.observe (KS3.rotate (KS3.az (turnStep * i))).transpose (χ (Script.port i) k t)
  reach {p σ} : p ∈ all → σ ∈ pond → (pod (stopDye p σ) (χ p)).Reach
  track {p σ r} : p ∈ ordinary → σ ∈ pond → ExactPrice r p.ell →
    Tracking (stopDye p σ) (χ p) p r ProbeTone.table

class TrackLaw : Prop where
  suited : ∃ χ, Suited χ

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr
