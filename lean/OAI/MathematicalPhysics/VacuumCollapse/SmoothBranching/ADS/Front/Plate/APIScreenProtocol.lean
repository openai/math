module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Pack
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Plate.APIScreenRead
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Plate.APIScreenFreeze
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APIInputs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APILow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.CapsRainEar

/-!
# Paying the early radiation

Following ADS Y (source seen by low frequencies). Assuming a
ray model for the hard energy and accuracy on the screen, we
replace it by smooth radiation on the radial rays. This includes:

* a contribution from an incomplete pulse (during creation),
* a train with fixed angular density,
* probe calibration of that density.

We only use this protocol on full-duration trajectories.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Plate

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra RM Years Micro

open Action Null Soft Wave.WStable

variable [Request] [Design] [Scene] [Pace] [Dial] [Fleet] [Stage] [Strip.Seed]

section
variable [Voyage] [Shot]

/-- Agreement with the physical seed near the strip. -/
def OnStrip [UIdx] (v : StateField) : Prop :=
  ∃ f, CRep v f ∧ ∀ p : ESU,
    p.1 ∈ Set.Icc (Strip.time (-20)) (Strip.time 4) →
      f p = Pack.enc Pack.state (doubleState (paper (Strip.seed control)) p)

def Clear [Kit] (ψ : Hy Wave) : Prop :=
  ∃ v : Hy StateField, Ev (OnStrip v) ∧
    OBall faint 1 (v - injectU ψ) (Real.sqrt m * N ^ (-1.3 * eps))

end

variable [WGeo.Yard] [RawKit] [Kit] [Mosaic] [TieSym]

def weather [UIdx] [Horizon] (γ : ℝ → Dens) (ρ : Dens) (x : RunField) : ℂ :=
  markIntegral γ (lowKern x) +
    ∑ j ∈ Finset.Ico 10 pulseDay, markIntegral (pulse j ρ) (lowKern x)

variable [Paint] [Indicator]

/-- Radiation comparison with a probed density. -/
structure Report [Voyage] [Shot] [Span]
    (era : Hy Era) (γ : Hy (ℝ → Dens)) (ρ : Hy Dens) : Prop where
  drip : Drip γ
  spray : Spray ρ
  probe : target = flagship → Ev (control.1 = 1) → ∀ k : ℝ,
    Ev (∀ n : S2,
      |(ρ n - ρ (-n)) / 2 - scaleReading * palette.mix control.2.2.1 (n.1 2 / belt)| ≤
        d ^ k * |scaleReading|)
  matches_now {i : HPane} {x : Hy RunField} (hx : Player i x) :
    ‖Era.integral era (lowKern x) - weather γ ρ x‖ ≲[faint] N ^ (-eps / 10)

class Protocol [RakeData] : Prop where
  predict [Voyage] [Shot] [Span] [GoodSpan] [GoodShot]
      (long : Ev (tT = fullT))
      {era : Hy Era} {ψ : Hy Wave} {a : Hy ℝ}
      (pos : Ev (0 < a))
      (ha : a ≐[faint] m * N ^ (100 * Years.eta))
      (test : Tested 0 (a⁻¹ • wavePart† ψ))
      (real : Ev (cbar ψ = ψ))
      (law : EraLaw 0 ψ era)
      (cheap : Cheap era (WGeo.Ray.flow WGeo.Yard.dome))
      (frozen : Frozen era)
      (clear : Clear ψ) :
      ∃ γ ρ, Report era γ ρ

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Plate
