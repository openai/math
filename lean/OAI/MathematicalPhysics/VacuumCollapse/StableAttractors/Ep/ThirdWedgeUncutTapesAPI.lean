module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutTapes
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutLedger
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutInner
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Studio.ThirdWedgeUncutDay

-- internal

/-!
# Coupled solutions of the uncut configuration problem

This is one of three main interfaces to the construction. See also `PlanBook`
(planning, focus).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

@[expose] public section
noncomputable section

open ER Wedge Ribbon Filter Topology

/-- The regular- and cusp-slow fields are recorded in the inner and part books.
The reel records the ribbon contributions, including their derived fields and
the forcings they input to the slow equation. -/
structure TapeBook [Epoch] (k : ℋ Knob) : Prop where
  inner {R : ℋ ℝ} : Ev (RI ≤ R ∧ R ≤ RSolver) → InnerBook (roll R) k
  part : PartBook k
  full : (uReel k).Full
  center : (uReel k).Center (fun _ => uLoomOn k) 1
  total : Ev (gUOn k = gHostOn k + uWavesOn k)
  periodic : Ev (Cyl.Periodic (uNoiseOn k) Δ ∧ Cyl.Periodic (uWavesOn k) Δ)
  echo : Ev (∀ i : Kit.Lens, i.Ok → ∀ j,
    uSeedOn k (i.shift j) = uSeedOn k i ∧
    uIncOn k (i.shift j) = uIncOn k i ∧
    uTubeOn k (i.shift j) = uTubeOn k i ∧
    uFieldsOn k (i.shift j) = uFieldsOn k i)
  residual (b : ℝ) : (roll RI).Force (fun _ => K.val ^ b)
    ((uDraftOn k).acc + uNoiseOn k ∘ chartOn k)
  residual_low {x : ℋ (X 4)} :
    Ev (x ∈ (drum 100).wedge) →
    Evap kAcc ((uDraftOn k).acc + uNoiseOn k ∘ chartOn k) x
  reg : Splits K.g (roll RI).slow kAcc (nTail - 1) 1
    (uDraftOn k).acc ((uDraftOn k).accPart (uPartOn k))
  cusp : Ev (∀ x ∈ (drum 95).punct,
    0.0005 * rimWidth * (drum 95).ρ x ≤ |(drum 95).v x| →
    (uDraftOn k).host =ᶠ[𝓝 x] (uDraftOn k).rem)
  clear : Ev (∀ x ∈ (drum 95).wedge ∩ (drum 95).punct,
    ‖(drum 95).rel x‖ ≤ rimDelta ^ (0.09 * α) →
    0.0005 * rimWidth * (drum 95).ρ x ≤ |(drum 95).v x| →
    (gUOn k ∘ chartOn k) =ᶠ[𝓝 x] (uDraftOn k).rem)

/-- Existence theorem including an internal selector, via retraction and
iteration using the station tangent right inverse. -/
theorem tapeBook : Usually (∀ k : ℋ Knob, Ev (‖k‖ ≤ 1) → TapeBook k) := /-impl-/ by
  refine Studio.today.mono ?_
  rintro _ ⟨ok, c, lad⟩ k hk
  have h : Studio.Seal k := ⟨ok, hk⟩
  exact ⟨h.inner, h.part, h.full, h.center, Ev.all (Studio.total_eq k),
    h.periodic, h.echo, h.residual, h.residual_low, h.seat.acc, h.cusp, h.clear⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
