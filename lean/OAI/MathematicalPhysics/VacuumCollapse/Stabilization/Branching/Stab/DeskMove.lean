module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabDeskLatch
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.KeyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.StationFlow
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab

open scoped Names

open_stabilization_methods

/-!
# Keeping the station invariant

See Xm, Xa for how calibration feeds into subsequent operation of the
station. All moves here are in the strong topology. Aiming as needed
at the site, the chamber configuration, and the command data, we
record the conclusions also for detuned plays off the calibration
surface.

* `Motion`: from a rough seed; no rank hypothesis, no tape control.
* `MoveAPI`: coherence and promotion for such a move.
* `BackAPI`: promotion under stronger hypotheses, such as when
  operating a solver calibrated to a given full-fledged station.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Stab

open Cal Filter SmoothBranching.Ultra
open scoped ENat Topology SmoothBranching.FastInstances

/-! ## Site setter and allocator -/

def Console.graft {θ : Turf} (s : Console θ) (r : Run θ) (c : Cmd) : Site :=
  let f := s.site.shell.move (Ha.plant s.site.g s.u s.v r.u r.v)
  ⟨f, playbill s.site.program f c, c.device.update f.e c.knobs s.site.record⟩

class GraftAPI : Prop where
  graft_self {e : Env} {s : Console e.θ} :
    Keyed e s.site s.cmd → s.graft s.toRun s.cmd = s.site
  mute {θ : Turf} {s : Run θ} {k : ℕ∞} {j : ℕ} :
    s.Union k j →
    (∀ i ∈ s.east.cells s.P, s.expansion.output s.v i.1 i.2 = 0) →
    s.expansion.output s.v = 0

namespace Console

export GraftAPI (graft_self)
end Console

namespace Run.Union

export GraftAPI (mute)
end Run.Union

/-! ## Strong moves -/

structure Motion [SiteCore] [SiteData] [Cusp.Engine]
    (e : Env) (laser : Bool) (s : Console e.θ) (t : Hy (Console e.θ)) : Prop where
  palette : Palette e laser s
  good : SiteGood e laser s.site
  graft : Ev (t.site = s.graft t.toRun t.cmd)
  period : Ev (t.P = s.P)
  cap : Ev (t.cap = s.cap)
  cut : Ev (t.cut = s.cut)
  play : Ev t.On
  union : Ev (t.Union ⊤ e.θ.pitch)
  west : Ha.Setup.Approx (3 * e.θ.display) s.setup t.setup
  east : Ha.Setup.Approx (3 * e.θ.display) s.east t.east
  xi : t.xi - s.xi ≺₀g[Ha.slotsGauge] 1
  u : t.u - s.u ≺₀g[Ground.Iso (3 * e.θ.display) Set.univ] 1
  v : t.v - s.v ≺₀g[Ground.Iso (3 * e.θ.display) Set.univ] 1
  slots (b : Hy ℝ) : ‖(t.slots b).1 - (s.slots b).1‖ ≺₀ 1
  job : Ev (t.cmd.job = s.cmd.job)
  kit : Ev (t.cmd.kit = s.cmd.kit)
  device : Ev (t.cmd.device = s.cmd.device)
  inactive : Ev (∀ k, k ∉ t.cmd.active → t.cmd.knobs k = 0)
  knobs : s.cmd.TendsKnobs uf (fun _ => t.cmd.knobs) s.cmd.knobs
  slip : Hb.TendsSlip s.cmd.job uf (fun _ => t.cmd.slip) s.cmd.slip
  detune : Ev (∀ n ∈ t.cmd.job.c.nodes, t.detune n = 0)

/-- Movement and closure guarantees, not using persistence of rank. -/
structure Landing [SiteCore] [SiteData] [Cusp.Engine] [Tracks]
    (e : Env) (laser : Bool) (s : Console e.θ) (t : Hy (Console e.θ)) : Prop where
  strong : StrongShell e.farm uf (fun _ => t.site.shell) s.site.shell
  tends : TendsCOn e.θ.display uf (fun _ => t.site.g) s.site.g Cyl.X
  dirty : Ev (t.site.shell.dirty = s.site.shell.dirty)
  program : Tendsto (fun _ : UIdx => t.site.program) uf (𝓝 s.site.program)
  duet : Ev (Duet e laser t.toShow)
  stereo : Ev (Stereo e t)
  deck_kick : Ev t.Cold →
    Ev (∀ l ∈ t.cmd.job.rows, t.outputs (.row l) = 0) →
    Ev (∀ i ∈ t.east.cells t.P, t.outputs (.alloc i) = 0) →
    Ev (Decking e laser t.toShow)
  deck : Ev t.Cold → Ev (∀ i : t.board, t.outputs i = 0) →
    Ev (Decking e laser t.toShow ∧ Keyed e t.site t.cmd)
  fit : Ev (Latch e laser t) → Ev (Fitted e laser t)

class MoveAPI [SiteCore] [SiteData] [Cusp.Engine] [Tracks] : Prop where
  land {e : Env} {laser : Bool} {s : Console e.θ} {t : Hy (Console e.θ)} :
    Motion e laser s t → Landing e laser s t

namespace Motion

export MoveAPI (land)
end Motion

/-! ## Moves from full rank with tape continuity -/

structure Return [SiteCore] [SiteData] [Cusp.Engine] [Tracks] [Gear.Climate]
    (e : Env) (laser : Bool) (s : Console e.θ) (t : Hy (Console e.θ)) : Prop
    extends Landing e laser s t where
  ready : Ev t.Ready
  golden : Ev t.Golden
  limit : s.Limit t.toTake
  stable : s.Stable → Ev t.Stable
  tuned : Ev (t.Tuned t.cmd.rack)
  fitted : Ev (∀ i : t.board, t.outputs i = 0) →
    Ev (Fitted e laser t)

class BackAPI [SiteCore] [SiteData] [Cusp.Engine] [Tracks] [Gear.Climate] : Prop where
  back {e : Env} {laser : Bool} {s : Console e.θ} {t : Hy (Console e.θ)} :
    Fitted e laser s → s.Close t → Ev t.OnAir →
    Ev (t.site = s.graft t.toRun t.cmd) → Ev t.Cold →
    Return e laser s t

namespace Fitted

export BackAPI (back)
end Fitted

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab
