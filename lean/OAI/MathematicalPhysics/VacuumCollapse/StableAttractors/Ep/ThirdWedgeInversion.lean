module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeSpool
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.ThirdWedgeTime
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.LinOrbit

/-!
# Tame linear inverse

Variant of ESlow.4, .5. Invert the station linearization (through trim) at
fixed rate, scale, messages. Inputs and outputs here in aligned
coordinates, except lab. Time weights can be steep; a rough past
monotonicity and local comparability suffice.

Proved in `Inverse`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

noncomputable section

open Wedge Cyl ER

@[expose] public section

/-- Fixed tolerated loss for slow inversion. -/
def slowLoss [Epoch] : ℋ ℝ := H.val ^ (0.0001 : ℝ)

/-- The inversion estimates. A right solution for each envelope:
not asserting e.g. a linear choice. -/
structure Inversion [Epoch] : Prop where
  /-- Right inverse of the trimmed linearization; periodic if input is,
  retarded weights allowed. -/
  right {S : Spool} {w : ℋ (ℝ → ℝ)} {f : ℋ TenF} :
    S.Ok → K.g.StepEnv w → S.Force w f →
    ∃ x : ℋ Draft,
      S.Small (fun t ↦ slowLoss * w t) x ∧
      Ev (x.msg = 0) ∧
      Ev (still.dtrim x = x) ∧
      Ev (Set.EqOn (still.dacc x) f (drum 100).wedge) ∧
      Ev (Cyl.Periodic f Δ → x.Periodic)
  /-- Periodic variation gives periodic acceleration. -/
  periodic_dacc {S : Spool} {x : ℋ Draft} {c : ℋ ℝ} :
    S.Ok → S.Small (fun _ ↦ c) x → Ev x.Periodic →
    Ev (Cyl.Periodic (still.dacc x) Δ)
  /-- Periodic left estimate on an already tame variation. -/
  left {S : Spool} {x : ℋ Draft} {c C : ℋ ℝ} :
    S.Ok → Ev x.Periodic → Ev (x.msg = 0) →
    S.Small (fun _ ↦ C) x →
    Ev (0 < c) → S.Force (fun _ ↦ c) (still.dacc x) →
    S.Small (fun _ ↦ slowLoss * c) (still.dtrim x)
  /-- Identification when using profile variations from the station construction. -/
  bridge {S : Spool} {x : ℋ Draft} {C : ℋ ℝ} {y : ℋ (Aug.Run cfg ℝ)} :
    S.Ok → Ev x.Periodic →
    S.Small (fun _ ↦ C) x →
    Ev (Set.EqOn (still.dacc x) 0 (drum 100).wedge) →
    Ev (Source.Valid x.msg) →
    Ev (station.orbit.LinOrbit (.ofProfile x.msg) y) →
    Ev (Set.EqOn (still.dlab x) y.g (still.chart '' (drum 100).wedge))

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
