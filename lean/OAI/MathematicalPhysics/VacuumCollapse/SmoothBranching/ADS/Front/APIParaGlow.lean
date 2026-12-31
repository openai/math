module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Plate.APIScreenFreeze
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIParaWood

/-!
# Energy model of the combined leading wave

Compare ADS. We obtain the energy transport law on
the panes for the combined early leading wave. The single transporting
model works simultaneously for every observation shell. Charges
are assigned at launch and frozen (apart from taper and frequency),
rather than assigned by a wave packet measurement in the shell.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra RM Years Action Null

/-- Energy model for the combined wave. -/
class GlowAPI [Request] [Design] [Scene] [Pace] [WGeo.Yard] [Press] [Cups]
    [Lamp] [Stage] [RakeData] : Prop where
  pattern [Span] {v : Hy Veil} {φ : Hy (Bool → ℝ → SField WaveIx)}
      (h : Lamp.Blaze v φ)
      (hExtra : Ev (∀ t ∉ Set.Icc (Strip.time (-11)) (Strip.time 0.5), φ true t = 0)) :
    ∃ e : Hy Era, Cheap e (WGeo.Ray.flow WGeo.Yard.dome) ∧ Plate.Frozen e ∧
      ∀ i : HPane, EraLaw i (Wide i (Lamp.glow v φ)) e

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front
