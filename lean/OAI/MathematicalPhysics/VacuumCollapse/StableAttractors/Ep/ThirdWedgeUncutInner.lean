module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutDrafts
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutHost
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeForward

/-!
# Slow output specifications (EUncut)

Fits with ESlow. `InnerBook` describes the slow components at
any good knob. `PartBook` has some useful consequences about
alignment and the regular representative. `uPartOn` is chosen
**as** regular witness and close to the one in ESlow
(`stillPart`), through all orders in the regular-part estimate.

We intentionally do not
track *any* dependence of `uPartOn` on the knob. This isn't needed
for tuning or for variations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

@[expose] public section
noncomputable section

open Wedge Cyl ER

variable [Epoch]

/-- Output in the slow norms; the station difference estimate for
`host` is in a slightly lower depth order than that for the
remainder, just as in ESlow. -/
structure InnerBook (S : Spool) (k : ℋ Knob) : Prop where
  tiny : S.Tiny 1 (uDraftOn k) (uPartOn k)
  host : Splits K.g S.slow kRem (Source.m rates) 1 (uDraftOn k).host (uPartOn k)
  slots (t : ℋ ℝ) : K.g.Sym ⊤ (uDraftOn k).slots t (fun _ => S.R) 1
  close : S.Tiny (fun _ => H.val ^ (-0.60 : ℝ))
    (uDraftOn k - still) (uPartOn k - stillPart)
  host_close : Splits K.g S.slow kRem (Source.m rates)
    (fun _ => H.val ^ (-0.58 : ℝ))
    ((uDraftOn k).host - still.host) (uPartOn k - stillPart)
  slots_close (t : ℋ ℝ) : K.g.Sym ⊤ ((uDraftOn k).slots - station.slots) t
    (fun _ => S.R) (H.val ^ (-0.58 : ℝ))

/-- Frame velocity, slot velocity and alignment. -/
structure PartTracks (k : ℋ Knob) (G : ℋ TenF) : Prop where
  frame : Ev (∀ t, HasDerivAt (uframeOn k)
    (Source.frameVel (tensor G) rates t (uframeOn k t)) t)
  slots : Ev (∀ t, HasDerivAt (uDraftOn k).slots
    (Source.velocity (station.law .inner).base G rates t ((uDraftOn k).slots t)) t)
  aligned : Ev (∀ t, skew cfg rates
    (fun a => pullMetric (chartOn k) (tensor G) (X.cons t a)) = 0)

/-- Further output, including exact kinematics for host and regular part. -/
structure PartBook (k : ℋ Knob) : Prop where
  periodic : Ev (uDraftOn k).Periodic
  aligned : Ev (uDraftOn k).Aligned
  trim : Ev ((uDraftOn k).trim = uDraftOn k)
  per_host : Ev (Cyl.Periodic (uDraftOn k).host Δ)
  per_lab : Ev (Cyl.Periodic (uDraftOn k).lab Δ)
  per_acc : Ev (Cyl.Periodic (uDraftOn k).acc Δ)
  per_slots : Ev (Function.Periodic (uDraftOn k).slots Δ)
  per_part : Ev (Cyl.Periodic (uPartOn k) Δ)
  per_gPart : Ev (Cyl.Periodic (gPartOn k) Δ)
  extends_host : Ev (Set.EqOn (gHostOn k ∘ chartOn k) (uDraftOn k).host (drum 100).wedge)
  host_tracks : PartTracks k (gHostOn k)
  part_tracks : PartTracks k (gPartOn k)
  tape_eq : Ev (∀ x, chartInvOn k x ∈ Spool.plain.slow.under →
    tape kHost (gHostOn k) x = tape kHost (gPartOn k) x)
  axis_tape : Ev (∀ t, tape kHost (gHostOn k) (chartOn k (X.cons t focus)) =
    tape kHost (gPartOn k) (chartOn k (X.cons t focus)))
  frame_compact : ∃ s : Set (Source.Frame cfg), IsCompact s ∧ (∀ z ∈ s, z.Valid) ∧
    Ev (∀ t, uframeOn k t ∈ s)
  temporal : ∃ C : ℝ, Ev (∀ x, chartInvOn k x ∈ Spool.plain.slow.zone →
    Temporal (tensor (gPartOn k) x) ∧ temporalSize (tensor (gPartOn k) x) ≤ C)
  low {x : ℋ (X 4)} : Ev (x ∈ Spool.plain.slow.zone) →
    ordinary.Sym kHost (uPartOn k) x 1 1
  low_lab {x : ℋ (X 4)} : Ev (chartInvOn k x ∈ Spool.plain.slow.zone) →
    ordinary.Sym kHost (gPartOn k) x 1 1
  high {x : ℋ (X 4)} : Ev (x ∈ Spool.plain.slow.zone) →
    K.g.Sym ⊤ (uPartOn k) x (fun _ => RI) 1
  high_lab {x : ℋ (X 4)} : Ev (chartInvOn k x ∈ Spool.plain.slow.zone) →
    K.g.Sym ⊤ (gPartOn k) x (fun _ => RI) 1

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
