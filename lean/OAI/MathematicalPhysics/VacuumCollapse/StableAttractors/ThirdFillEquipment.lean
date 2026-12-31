module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdFillClimateDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdFillInstallDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeWorkshop
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.WaistIncoming
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.SolverInterface

/-!
# Installed tape data

Comparison with the host and actual fields on chamber points.

* `visible` is the set through which we keep the full tape decomposition,
  through the terminal taper also. This is the entire chamber for X,
  and the uncut part for I (down to the mild regions). We have
  negligible errors here; also, if no pocket hits the smoothing stencil,
  the actual and host agree *exactly* (values).
* On remaining chamber points in I we still compare
  actual-minus-host against playback through ten derivatives,
  with high accuracy at seen points.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open ER Cyl Ribbon

@[expose]
def Region.visible [Epoch] [Cur] : Region → Set (X 4)
  | .interior => Ep.Fill.uncut
  | R => R.chamber

namespace Ep.Fill

open Set

@[expose] section
variable [Epoch]

/-- Estimates on a single tape. -/
structure Rig (R : Region) (i : ℋ Kit.Lens) : Prop where
  inner : R = .interior → R.reed.Inner (R.path i)
  outer : R ≠ .interior → R.reed.Outer (R.path i)
  loaded : R.reed.Loaded (R.path i) (fun _ => uSeedOn tuned i)
  product : R.reed.Product (R.path i) (fun _ => uSeedOn tuned i)
  incoming : (R.test i).IncomingOK R.reed.p (fun _ => uIncOn tuned i)
  graph : (R.test i).Graph R.reed.p
    (fun _ => R.tapes i) (fun _ => uIncOn tuned i) (fun _ => R.fields i)
  strong : (R.test i).Strong R.reed.p
    (fun _ => R.tapes i) (fun _ => uIncOn tuned i) (fun _ => R.fields i)
  dispersed : (R.test i).Dispersed (R.tapes i)
    ((R.tapes i).chief (R.roster i).s (uIncOn tuned i))

/-- Description in terms of underlying ribbons, and comparison
at chamber points. `Rig`: per-tape estimates with incoming
prescription, for every valid lens index. `echo`: agreement
between period copies. `host`: host tracks the master metric
at tapes; `read`: actual tracks host plus playback, the sum
of waves. Estimates with `chamber` use a finite order of accuracy
to allow for filling in the interior case. -/
structure Installed (R : Region) : Prop where
  pose : Ev (R.loom.pose = (uLoomOn tuned).pose)
  rig (i : ℋ Kit.Lens) : Ev i.Ok → Rig R i
  sound : Ev (R.roster.Sound R.tapes)
  echo : Ev (∀ i : Kit.Lens, i.Ok → ∀ j,
    R.tapes (i.shift j) = R.tapes i ∧ R.fields (i.shift j) = R.fields i)
  periodic : Ev (Periodic R.played Δ)

  host : (View.of H (R.visible ∩ R.seen)).Null (R.host - R.bring R.loom.G)
  read : (View.of H R.visible).Null (R.actual - R.host - R.playback)
  off : Ev (∀ x ∈ R.visible, Disjoint (Metric.closedBall x glossRad) R.seen →
    R.actual x = R.host x)

  chamber : (View.of H R.chamber).Low 10 (-0.3) (R.actual - R.host - R.playback)
  chamber_host : (View.of H (R.chamber ∩ R.seen)).Low 10 (-100)
    (R.host - R.bring R.loom.G)
  chamber_read : (View.of H (R.chamber ∩ R.seen)).Low 10 (-100)
    (R.actual - R.host - R.playback)
  amplitude : (View.of H (R.chamber ∩ R.seen)).Bd (-0.7)
    (R.actual - R.bring R.loom.G)

end

end Ep.Fill

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
