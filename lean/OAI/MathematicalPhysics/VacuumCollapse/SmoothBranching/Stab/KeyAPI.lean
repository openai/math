module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Keyed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabDeskStory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Outputs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteAssets
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteWorld
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.MarkAPI

/-!
# Installing and continuing keys

This handles the key apparatus (Hb6, Hc, Xm, Xo, Ah; also
E pin via `Pin.Device`). These are finite stations; we don't
need any algorithmic restrictions for this continuation.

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
* `KeyReady`: Installing keys with extra properties.

For regularity of the readings themselves (including in cubes) see
`MR`. For invariance of rank (permitting change of keys) see
`Playable` and associated modules.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Cal Set Filter Bichar Ultra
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

lemma playbill_playbill {p : Hb.Program} {s t : Shell} {c d : Cmd} (h : c.job = d.job) :
    playbill (playbill p s c) t d = playbill p t d := by
  unfold playbill
  rw [h]
  have f {α : Type} (P : Prop) [Decidable P] (a b c : α) :
      (if P then a else if P then b else c) = if P then a else c := by split <;> simp_all
  simp only [Hb.Readout.update, f]

/-- Simultaneous reading on the actual and chamber fields. Optional pin readings
at their respective (equal) periods. -/
structure Stereo (e : Env) (s : Console e.θ) : Prop where
  job : s.cmd.job = e.job s.P
  inactive : ∀ i, i ∉ s.cmd.job.keys → s.cmd.knobs i = 0
  works : s.cmd.kit.Works s.cmd.job e.θ.S

  actual : s.cmd.kit.Accepts s.cmd.job keyhole s.site.i s.cmd.knobs s.cmd.slip
  accepts : s.cmd.kit.Accepts s.cmd.job keyhole s.I s.cmd.knobs s.cmd.slip
  source_actual : s.cmd.kit.source s.cmd.job s.site.i = s.site.shell.red 0
  source : s.cmd.kit.source s.cmd.job s.I = s.site.shell.red 0
  agrees : s.cmd.kit.Matches s.cmd.job s.site.i s.I
    s.cmd.knobs s.cmd.knobs s.cmd.slip s.cmd.slip

  armed_actual : e.pinned = true → s.cmd.device.Armed s.site.e s.site.P 1 (Pin.cage e.K)
  armed : e.pinned = true → s.cmd.device.Armed s.E s.P 1 (Pin.cage e.K)
  shape_pos : e.pinned = true → 0 < s.cmd.device.shape s.E s.P
  shot : e.pinned = true → s.cmd.device.shot s.site.e s.site.P = s.cmd.device.shot s.E s.P

namespace Stereo

/-- Also at zero controls, with calibration. -/
structure Zero (e : Env) (s : Console e.θ) : Prop where
  mounted : s.cmd.kit.Mounted s.cmd.job keyhole s.I s.cmd.knobs s.site.program
  centered : e.pinned = true → s.cmd.device.Centered s.E s.P (Pin.cage e.K) (s.cmd.device.state s.E s.P)
  tangent : e.pinned = true → Pin.Tangency s.E s.P e.K (s.cmd.device.state s.E s.P)
  detune : ∀ n ∈ s.cmd.job.c.nodes, s.detune n = 0
  row : ∀ r ∈ s.cmd.job.rows, s.outputs (.row r) = 0
  pin : e.pinned = true → s.outputs .pin = 0

variable {e : Env} {s : Console e.θ} (h : Stereo e s)
include h

lemma pinned : s.cmd.job.pinned = e.pinned := congrArg Hb.Job.pinned h.job

lemma pin_mem : Meter.pin ∈ s.board ↔ e.pinned = true := by
  rw [← h.pinned]
  exact pin_mem_board _ _

lemma detune {n} (hn : n ∈ s.cmd.job.c.nodes) :
    s.cmd.detune s.site.i n = s.detune n :=
  congrArg (· + s.cmd.opening n ^ 2) (h.agrees.detune n hn)

lemma row {r} (hr : r ∈ s.cmd.job.rows) : s.cmd.row s.site.i r = s.outputs (.row r) :=
  h.agrees.eval (v := s.cmd.tilt) (v' := s.cmd.tilt) (fun _ _ => rfl) hr

variable (hp : e.pinned = true)
include hp

lemma state : s.cmd.device.state s.site.e s.site.P = s.cmd.device.state s.E s.P := by
  unfold Pin.Device.state
  rw [h.shot hp]

lemma axis : s.cmd.device.axis s.site.e s.site.P = s.cmd.device.axis s.E s.P := by
  unfold Pin.Device.axis
  rw [h.shot hp]

lemma read : s.cmd.device.read s.site.e s.site.P = s.cmd.device.read s.E s.P := by
  unfold Pin.Device.read
  rw [h.shot hp]

lemma shape : s.cmd.device.shape s.site.e s.site.P = s.cmd.device.shape s.E s.P := by
  unfold Pin.Device.shape
  rw [h.state hp, h.axis hp]

lemma scale : s.cmd.device.scale s.site.e s.site.P = s.cmd.device.scale s.E s.P := by
  unfold Pin.Device.scale
  rw [h.read hp, h.shape hp]

lemma pin : s.cmd.device.scale s.site.e s.site.P = s.outputs .pin := h.scale hp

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
  inactive : Ev (∀ i, i ∉ t.cmd.job.keys → t.cmd.knobs i = 0)
  knobs : Hb.TendsKnobs s.cmd.job uf (fun _ => t.cmd.knobs) s.cmd.knobs
  slip : Hb.TendsSlip s.cmd.job uf (fun _ => t.cmd.slip) s.cmd.slip
  program : Ev (t.site.program = playbill s.site.program t.site.shell t.cmd)

/-- Regularity and overlap covering the two footprints. -/
structure KeyCover (e : Env) (s : Show e.θ) : Prop where
  west : keyhole ⊆ {x | sp x ∈ Ha.ki}
  east : Pin.cage e.K ⊆ {x | sp x ∈ Ha.ke s.cap}
  agreeI : ∀ x ∈ keyhole, s.site.i =ᶠ[𝓝 x] s.I
  agreeE : ∀ x ∈ Pin.cage e.K, s.site.e =ᶠ[𝓝 x] s.E
  metricI : Hb.MetricOn e.θ.display keyhole s.I
  metricE : Hb.MetricOn e.θ.display (Pin.cage e.K) s.E

/-- Dual execution and key restoration where applicable. -/
structure Rekey (e : Env) (t : Console e.θ) : Prop where
  stereo : Stereo e t
  tangent : t.outputs .pin = 0 → e.pinned = true →
    Pin.Tangency t.site.e t.site.P e.K (t.cmd.device.state t.site.e t.site.P)
  full : t.cmd.slip = 0 → t.cmd.tilt = 0 →
    (∀ n ∈ t.cmd.job.c.nodes, t.detune n = 0) →
    (∀ r ∈ t.cmd.job.rows, t.outputs (.row r) = 0) →
    (e.pinned = true → t.outputs .pin = 0) →
    Keyed e t.site t.cmd ∧ SiteMarks e t.site

class KeyAPI : Prop where
  /-- Installation, with aperture restrictions. -/
  make {e : Env} {s : Site} {a : Hb.Aperture} {W : Set (V 4)} {x : Phase}
      (hm : Hb.IsMarked (e.job s.P) s.i s.program)
      (hr : Cyl.IsCd (e.job s.P).loss s.g)
      (ht : e.pinned = true → Pin.Tangency s.e s.P e.K x)
      (ha : a.Open (e.job s.P) s.i s.program) (haU : a.U ⊆ keyhole)
      (hW : e.pinned = true → Through s.e (interior W) 0 x s.P) (hWc : W ⊆ Pin.cage e.K) :
    ∃ c, Keyed e s c ∧ c.kit.Mounted c.job a.U s.i c.knobs s.program ∧
      (∀ n ∈ c.job.c.nodes, (c.kit.setting n).keep ⊆ a.keep n) ∧
      (e.pinned = true → c.device.Centered s.e s.P W x)
  exists_keyed {e : Env} {laser : Bool} {s : Show e.θ} {x : Phase}
      (hs : Story e laser s)
      (hm : SiteMarks e s.site) (ht : e.pinned = true → Pin.Tangency s.site.e s.site.P e.K x) :
    ∃ c, Keyed e s.site c

  playbill_self {e : Env} {s : Site} {c : Cmd} (h : Keyed e s c) :
    playbill s.program s.shell c = s.program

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
export KeyAPI (exists_keyed cover)
end Story

namespace KeyDrift
export KeyAPI (drift)
end KeyDrift

class KeyReady [Hb.Skill] : Prop where
  /-- Keys with extra readiness properties. -/
  exists_ready {e : Env} {laser : Bool} {s : Show e.θ} {x : Phase}
      (hs : Story e laser s)
      (hm : SiteMarks e s.site) (ht : e.pinned = true → Pin.Tangency s.site.e s.site.P e.K x) :
    ∃ c, Keyed e s.site c ∧ c.kit.Ready c.job ∧ ∀ i, ∃ q : ℚ, c.device.dir i = (q : ℝ)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab
