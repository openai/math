module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationChannel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationScope
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationVenue
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.CoreSeed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteFace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Cipher
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Reduced.Reduced
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends

/-!
# The two chamber fields and geometry of a station

Core interface for the calibrated stations, including those varying
with the ticket request in the year calculation. Cf. Vp.

* `Surface` (ordinary): sphere/tube and continuation geometry
  (posture), compatibility and regularity of the chamber fields;
* `SurfaceAt`: station and stream, with site calibration
  at the station and convergence claims;
* `SurfaceChannel`: these claims for the current and future streams.

See also `Station.Params` (exact values e.g. of red rates).
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab

set_option autoImplicit false
noncomputable section

open Filter Topology
open Ultra Param Cal
open Venue (site)

/-- Lab environment, adapted to our parameter Turf by definition. -/
abbrev labEnv [CoreSeed] : Hy Env := CoreSeed.env.adapt turf

lemma std_labEnv [CoreSeed] [Fork] [CoreSeedOK] : Std YY labEnv :=
  CoreSeedOK.std.congr (CoreSeed.adapt_turf.mono Eq.symm)

variable [Bench] [Scope] [Venue] [SiteCore] [SiteData]

structure Surface (env : Env) (s : Station) : Prop where
  posture : Posture env true (site s).shell
  period : (site s).P = Scope.P s
  rates : (site s).shell.rates env.θ.a = Scope.rates s
  cap : Scope.cap s = 0.196
  west : Scope.scene s = (Scope.scene s).setup.shrink
  cipher : Ha.Cipher (Scope.scene s).setup (Scope.east s) ⊤ (Scope.P s)
  i (z : V 4) : rad (sp z) ≤ 0.133 →
    (site s).i z = EAlg.Reduced.decode ((Scope.u s).uncurry z)
  e (z : V 4) : rad (sp z) ∈ Set.Icc 0.123 0.196 →
    (site s).e z = EAlg.Reduced.decode ((Scope.v s).uncurry z)
  per_u : Function.Periodic (Scope.u s) (Scope.P s)
  per_v : Function.Periodic (Scope.v s) (Scope.P s)
  cd_u : ContDiff ℝ ↑(env.θ.S - 200) (Scope.u s).uncurry
  cd_v : ContDiff ℝ ↑(env.θ.S * 9 / 10) (Scope.v s).uncurry

structure SurfaceAt (env : Env) (s : Station) (L : Stream) : Prop where
  center : Surface env s
  good : SiteGood env true (site s)
  eventually : ∀ᶠ x in L, Surface env x.1
  move : ∀ᶠ x in L, (site x.1).shell = (site s).shell.move (site x.1).g
  scene : ∀ᶠ x in L, Scope.scene x.1 = Scope.scene s
  east : ∀ᶠ x in L, Scope.east x.1 = Scope.east s
  damp : ∀ᶠ x in L, Scope.damp x.1 = Scope.damp s
  rates : Tendsto (fun x => Scope.rates x.1) L (𝓝 (Scope.rates s))
  u : TendsCOn ↑(env.θ.S - 200) L (fun x => (Scope.u x.1).uncurry)
    (Scope.u s).uncurry Set.univ
  v : TendsCOn ↑(env.θ.S * 9 / 10) L (fun x => (Scope.v x.1).uncurry)
    (Scope.v s).uncurry Set.univ
  g : TendsCOn env.farm.j L (fun x => (site x.1).g) (site s).g Cyl.X

namespace Surface

variable {env : Env} {s : Station}

lemma header (h : Surface env s) : Header env.farm (Cal.cap true) (site s).shell :=
  h.posture.header

lemma P_pos (h : Surface env s) : 0 < Scope.P s :=
  h.period ▸ h.header.P_pos

end Surface

namespace SurfaceAt

variable {env : Env} {s : Station} {L : Stream}

lemma echoIndex (h : SurfaceAt env s L) : ∀ᶠ x in L, (site x.1).p = (site s).p :=
  h.move.mono fun _ hx => (congrArg Shell.p hx).trans rfl

lemma period (h : SurfaceAt env s L) : ∀ᶠ x in L, Scope.P x.1 = Scope.P s := by
  filter_upwards [h.eventually, h.move] with x hx hmove
  rw [← hx.period, ← h.center.period]
  exact (congrArg Shell.P hmove).trans rfl

end SurfaceAt

variable [CoreSeed] [Stock] [Program] [Channel]

class SurfaceChannel : Prop where
  now : Ev (SurfaceAt labEnv generic current)
  later : Ev (SurfaceAt labEnv working future)

lemma SurfaceChannel.ticket [Fork] [CoreSeedOK] [Device] [ChannelOK]
    [SurfaceChannel] {q : Hy Req} (h : IsTiny q) : Ev (Surface labEnv (factory q)) :=
  (ChannelOK.current_near h).ev
    (std_labEnv.map (fun env (x : Station × Req) => Surface env x.1))
    (SurfaceChannel.now.mono SurfaceAt.eventually)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab
