module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Keyed
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabDeskStory
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Outputs
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Assets
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.World
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.MarkAPI
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab

open scoped Names

open_stabilization_methods

/-!
# Installing and continuing keys

This handles both the west kits and east devices.

* `KeyAPI.make`: Put an intrinsically marked program on the local
  reading devices. Allows footprint requests and ban sets to
  shield bridge readings (as in laser stages).
* `Stereo`: Execute readings both on the chamber fields and on
  the actual metrics; they agree, on a fixed local footprint.
  We use this to freely certify markings via one or the other.
* `KeyAPI.stereo`: Dual execution at a keyed site.
* `KeyAPI.drift`: Continue dual execution through a strong move.
  At zero detunings with outputs enforced, recover calibration.
  No access or stabilization requirements here.

For regularity of the readings themselves (including in cubes) see
`MR`. For invariance of rank (permitting change of keys) see
`Playable` and associated modules.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Stab

open Cal Set Filter SmoothBranching.Bichar SmoothBranching.Ultra
open scoped Topology Matrix.Norms.Elementwise

/-- The loss to read program devices in a legitimate environment.
Useful for numeric comparisons by rewriting and applying parameter
arithmetic. -/
lemma Legit.job_loss [SiteCore] {e : Env} (h : Legit e) (p : ℝ) :
    (e.job p).loss = e.θ.J + 4 * e.θ.a + 150 := by
  rw [← h.depth]
  rfl

/-- Program associated with a station move. This scans at zero slip
even if actually executing with slip; in that case we don't need
agreement with execution here. Inactive data are taken from `p`. -/
def playbill (p : Hb.Program) (s : Shell) (c : Cmd) : Hb.Program :=
  (c.kit.scan c.job s.i c.knobs 0).update c.job s.i c.knobs p

/-- Simultaneous reading on the actual and chamber fields. -/
structure Stereo (e : Env) (s : Console e.θ) : Prop where
  job : s.cmd.job = e.job s.P
  inactive : ∀ i, i ∉ s.cmd.active → s.cmd.knobs i = 0
  works : s.cmd.kit.Works s.cmd.job e.θ.S

  actual : s.cmd.kit.Accepts s.cmd.job keyhole s.site.i s.cmd.knobs s.cmd.slip
  accepts : s.cmd.kit.Accepts s.cmd.job keyhole s.I s.cmd.knobs s.cmd.slip
  source_actual : s.cmd.kit.source s.cmd.job s.site.i = s.site.shell.red 0
  source : s.cmd.kit.source s.cmd.job s.I = s.site.shell.red 0
  agrees : s.cmd.kit.Matches s.cmd.job s.site.i s.I
    s.cmd.knobs s.cmd.knobs s.cmd.slip s.cmd.slip

  east_works : s.cmd.device.Works (6 + s.cmd.job.loss)
  live_actual : s.cmd.device.Live s.site.e s.cmd.knobs
  live : s.cmd.device.Live s.E s.cmd.knobs
  pin : ∀ i ∈ s.cmd.device.rows,
    s.cmd.device.val s.site.e s.cmd.knobs i = s.outputs (.pin i)

namespace Stereo

/-- Also at zero controls, with calibration. -/
structure Zero (e : Env) (s : Console e.θ) : Prop where
  mounted : s.cmd.kit.Mounted s.cmd.job keyhole s.I s.cmd.knobs s.site.program
  detune : ∀ n ∈ s.cmd.job.c.nodes, s.detune n = 0
  row : ∀ r ∈ s.cmd.job.rows, s.outputs (.row r) = 0
  pin : ∀ i ∈ s.cmd.device.rows, s.outputs (.pin i) = 0

variable {e : Env} {s : Console e.θ} (h : Stereo e s)
include h

lemma detune {n} (hn : n ∈ s.cmd.job.c.nodes) :
    s.cmd.detune s.site.i n = s.detune n :=
  congrArg (· + s.cmd.opening n ^ 2) (h.agrees.detune n hn)

lemma row {r} (hr : r ∈ s.cmd.job.rows) : s.cmd.row s.site.i r = s.outputs (.row r) :=
  h.agrees.eval (v := s.cmd.tilt) (v' := s.cmd.tilt) (fun _ _ => rfl) hr

end Stereo

variable [SiteCore] [SiteData]

/-- Strong motion near a keyed story. We only require regularity and
convergence of the physical metrics. The program update after moving
is via `playbill`. -/
structure KeyDrift (e : Env) (laser : Bool) (s : Console e.θ) (t : Hy (Console e.θ)) :
    Prop where
  story₀ : Story e laser s.toShow
  marks₀ : SiteMarks e s.site
  keyed₀ : Keyed e s.site s.cmd
  story : Ev (Story e laser t.toShow)
  periodic : Ev (Function.Periodic t.I (tx t.P 0))
  shells : StrongShell e.farm uf (fun _ => t.site.shell) s.site.shell
  high : TendsCOn e.θ.display uf (fun _ => t.site.g) s.site.g Cyl.X
  dirty : Ev (t.site.shell.dirty ⊆ s.site.shell.dirty)
  job : Ev (t.cmd.job = s.cmd.job)
  kit : Ev (t.cmd.kit = s.cmd.kit)
  device : Ev (t.cmd.device = s.cmd.device)
  inactive : Ev (∀ i, i ∉ t.cmd.active → t.cmd.knobs i = 0)
  knobs : s.cmd.TendsKnobs uf (fun _ => t.cmd.knobs) s.cmd.knobs
  slip : Hb.TendsSlip s.cmd.job uf (fun _ => t.cmd.slip) s.cmd.slip
  program : Ev (t.site.program = playbill s.site.program t.site.shell t.cmd)
  move : Ev (t.site.shell = s.site.shell.move t.site.g)
  record : Ev (t.site.record = t.cmd.device.update t.site.e t.cmd.knobs s.site.record)

/-- Regularity and overlap covering the two footprints. -/
structure KeyCover (e : Env) (s : Show e.θ) : Prop where
  west : keyhole ⊆ {x | sp x ∈ Ha.ki}
  east : eastWindow ⊆ {x | sp x ∈ Ha.ke s.cap}
  agreeI : ∀ x ∈ keyhole, s.site.i =ᶠ[𝓝 x] s.I
  agreeE : EqOn s.site.e s.E eastWindow
  metricI : Hb.MetricOn e.θ.display keyhole s.I
  slicedE : ∀ x ∈ eastWindow, Sliced (s.E x)

/-- Dual execution and key restoration where applicable. -/
structure Rekey (e : Env) (t : Console e.θ) : Prop where
  stereo : Stereo e t
  west : t.cmd.slip = 0 → t.cmd.tilt = 0 →
    (∀ n ∈ t.cmd.job.c.nodes, t.detune n = 0) →
    (∀ r ∈ t.cmd.job.rows, t.outputs (.row r) = 0) →
    SiteMarks e t.site
  full : t.cmd.slip = 0 → t.cmd.tilt = 0 →
    (∀ n ∈ t.cmd.job.c.nodes, t.detune n = 0) →
    (∀ r ∈ t.cmd.job.rows, t.outputs (.row r) = 0) →
    (∀ i ∈ t.cmd.device.rows, t.outputs (.pin i) = 0) →
    Keyed e t.site t.cmd ∧ SiteMarks e t.site

class KeyAPI : Prop where
  /-- Installation, with aperture restrictions. -/
  make {e : Env} {s : Site} {a : Hb.Aperture}
      (hl : Legit e)
      (hm : Hb.IsMarked (e.job s.P) s.i s.program)
      (hg : PolicyGrade e s)
      (ht : e.policy.Supports s)
      (ha : a.Open (e.job s.P) s.i s.program) (haU : a.U ⊆ keyhole) :
    ∃ c, Keyed e s c ∧ c.kit.Mounted c.job a.U s.i c.knobs s.program ∧
      (∀ n ∈ c.job.c.nodes, (c.kit.setting n).keep ⊆ a.keep n) ∧
      e.policy.Special s c.device c.knobs
  exists_keyed {e : Env} {laser : Bool} {s : Show e.θ}
      (hs : Story e laser s)
      (hm : SiteMarks e s.site) (ht : e.policy.Supports s.site) :
    ∃ c, Keyed e s.site c

  playbill_self {e : Env} {s : Site} {c : Cmd} (h : Keyed e s c) :
    playbill s.program s.shell c = s.program

  grade {e : Env} {laser : Bool} {s : Show e.θ} (hs : Story e laser s) :
    PolicyGrade e s.site

  cover {e : Env} {laser : Bool} {s : Show e.θ} (hs : Story e laser s) :
    KeyCover e s

  stereo {e : Env} {laser : Bool} {s : Console e.θ}
      (hs : Story e laser s.toShow)
      (hm : SiteMarks e s.site) (hk : Keyed e s.site s.cmd)
      (hp : Function.Periodic s.I (tx s.P 0)) :
    Stereo e s ∧ Stereo.Zero e s

  drift {e : Env} {laser : Bool} {s : Console e.θ} {t : Hy (Console e.θ)}
      (h : KeyDrift e laser s t) :
    Tendsto (fun i => (@t i).site.program) uf (𝓝 s.site.program) ∧ Ev (Rekey e t)

namespace Keyed

export KeyAPI (playbill_self)
end Keyed

namespace Story

export KeyAPI (exists_keyed grade cover)
end Story

namespace KeyDrift

export KeyAPI (drift)
end KeyDrift

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab
