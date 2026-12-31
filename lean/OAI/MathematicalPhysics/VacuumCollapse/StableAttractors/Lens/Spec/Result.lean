module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Beam
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Node
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Radar.Bridge -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Radar.BuildTable -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Radar.BuildMatch

-- internal

/-!
# Criterion for energy estimates through a focus

Our analogue of [V] L4–6: no witness near any node under the
K1.4-type harmonic expansion hypotheses.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Spec

set_option autoImplicit false

public section
noncomputable section

open ER

open Filter Topology

/-- Rules out witnesses in axis coordinates near a point on the axis.
This is the criterion used for local wave energy estimates in conjunction
with a smooth response hypothesis (already encoded into what counts as a witness). -/
theorem noWitnessNear
    {K : Scale} {U : Set Pt} {ax : Axis} {base : TenF}
    {g : ℋ TenF} {F : ℋ Series} {s : Frozen} {t : ℝ}
    (hs : Spec K U ax base g F (BeamEq s base))
    (hx : X.cons t 0 ∈ interior U)
    (ha : ax.GoodAt (tensor base) t)
    (hr : ∀ᶠ p in 𝓝 (ax.pos t),
      CAt ⊤ s.a p ∧ CAt ⊤ s.lam p ∧ CAt ⊤ s.f p) :
    Robust.NoWitnessNear K
      (fun u => s.linF g (u ∘ ax.localize) ∘ ax.lab)
      (X.cons t 0) := /-impl-/ by
  obtain ⟨r, rp, plan⟩ := Radar.construct hs hx ha hr
  refine ⟨r, rp, fun lead _ _ φ => ?_⟩
  obtain ⟨M, B, c, table, chart⟩ := plan lead
  exact Radar.no_witness table chart table.bridgeable

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.Spec
