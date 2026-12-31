module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Control.Salon.Service
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control.PoolPairs
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.KWF.API
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Tester
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Finish
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control

open scoped Names

open_stabilization_methods

/-!
# Preparing the controller

Pick the base station and the pool of node tuples. Build the working
console there, given the geometry/layout and laser settings.
Thus, modulo the actual play reconstruction, we can provide all the
desk services.

See also `Salon` and `Park`.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
namespace Bench
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port
  SmoothBranching.Stab.Port.Control

open Branching.Stab.Laser SmoothBranching.Stab.Laser Stab.Ray SmoothBranching.Stab.Laser.Ray Branching.Stab.Laser.Ray Laser.GlobalK Branching.EAlg SmoothBranching.EAlg Design Transport SmoothBranching.Ultra Set Filter
open Stabilization Stabilization.Branching.Stab.Port.Control.Salon SmoothBranching.Stab.Port.Control.Salon
open scoped Topology ContDiff SmoothBranching.FastInstances

abbrev rig [Tracks] {e d} (b : Scope e d) (k : Kernel) : Rig :=
  ⟨e.farm, b.shell, b.O, d, b.responses, k, b.τ.γ, b.η⟩

/-- Working console data, including widths/devices but not actual twist,
forcing, etc. -/
class Console where
  env : Cal.Env
  dim : ℕ
  b : Scope env dim
  ker : Kernel
  N : ℕ
  K : Key
  kn : Park.Knurl (Fin K.count) env.n
  extra : Pole.Passive env.n → Node
  span : Pole.Passive env.n → ℝ
  radius : ℝ
  tol : ℝ
  δ : Hy ℝ
  r : Hy ℝ
  box : Fin K.count → Hy Device

open Console
variable [Tracks]

section
variable [Console]

@[reducible] local instance rigI : Rig := rig b ker

abbrev fleet := K.fleet
abbrev β := K.ω.sub
abbrev Index := Fin K.count
abbrev problem := Pulse b K b.responses ker

abbrev Slot := Slots Index env.n
abbrev Pass := Pole.Passive env.n
abbrev nodes : Slot → Node := Sum.elim fleet.node extra
abbrev here (i : Pass) : Sky := (extra i).spot b.g 0
abbrev knobs := kn.base

class Ready : Prop where
  zones : b.Zones
  macros : b.Macros
  period : b.shell.P = b.P
  slack : b.r < -b.η
  rig : OK
  pulses : PulseAPI b b.responses ker
  run : Installed b K N
  paint : KWF.KernelSends b ker
  cruise (i) : Pigment.Cruise b.s (here i) (span i)
  secure (i) : ∀ᶠ z in 𝓝 (here i), Secure fleet z
  built : Park.Works N nodes kn radius tol (Salon.eta env.n)
  time : Narrow β δ
  hangle : Narrow β r
  devices (i : Index) : Device.Design β (box i) (knobs i) r

end

/-- Reconstruction at any ready console. -/
class Reconstruction : Prop where
  pocket [Console] [Ready] (i : Index) : K.Pocket i δ r (box i)
  service [Console] [Ready] :
    Service K (b.s.rep N) δ r box kn radius extra span

end Bench
end

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port
  SmoothBranching.Stab.Port.Control

open Cal Branching.Stab.Laser SmoothBranching.Stab.Laser Set Filter Design SmoothBranching.Geometry
open Stabilization Stabilization.Branching.Stab.Port.Control.Salon SmoothBranching.Stab.Port.Control.Salon
open scoped Topology ContDiff

/-! ## Qualifications at a base -/

variable [Tracks] [Stage] {e : Env} {d n : ℕ} {b : Scope e d}

structure Qualification (b : Scope e d) (ker : Kernel) (N : ℕ) (ε : ℝ)
    (s : Show e.θ) (k : Park.Knurl (Fin n) e.n)
    (pool : Set (Slots (Fin n) e.n → Node)) (r : ℝ) : Prop where
  ok : b.OK
  repeatShow : s = b.s.rep N
  rig : @Design.OK (Bench.rig b ker)
  pulse : PulseAPI b b.responses ker
  paint : KWF.KernelSends b ker
  openPool : IsOpen pool
  nonempty : pool.Nonempty
  built {a} : a ∈ pool → letI := Bench.rig b ker; Park.Works N a k r ε (Salon.eta e.n)
  tuple {a} : a ∈ pool → PortTuple e s a
  pair {a} : a ∈ pool → ∀ (i j : Slots (Fin n) e.n) (k l : ℤ),
    let x := (a i).event + tx (k * s.P) 0
    let y := (a j).event + tx (l * s.P) 0
    x 0 < y 0 → s.site.shell.sheet.Pair s.site.shell.fi Sector.R 1 x y

class Receipt [Requested] [Base] : Prop where
  spec {e : Env} : Requested.valid e → ∃ (d : ℕ) (b : Scope e d), ∃ ker N ε,
    Qualification b ker N ε (Base.show0 e) (knurl e) (Base.pool e) (Base.radius e)

omit [Tracks] [Stage] in
theorem exists_base : Nonempty Base :=
  ⟨default, default, default, default, default, default, default, default⟩

@[instance_reducible]
def makeBase [Requested] : Base :=
  letI := exists_base
  Classical.epsilon (@Receipt _ _ _)

variable [SiteCore] [SiteData] [StoryAPI]

private theorem per (ok : b.OK) : b.shell.P = b.P :=
  ok.render.bare.story.period.symm

section Selection

variable [HeaderFace] [GeometryAPI]

private theorem hall (ok : b.OK) : Hall e.farm (cap false) b.shell b.O := by
  have head := ok.render.bare.good.header
  have Z := ok.geom
  have C {z} (h : z ∈ b.O) := h.2.sight.tube
  refine {
    head := head, isOpen := Z.O.isOpen, beam := fun h => h.2
    of_beam := fun h p => ⟨h.1, p⟩
    tube := ?_
    smooth := ?_
    avoids := ?_
    shift := ?_
  }
  · intro z hz
    have t : Tendsto (fun x : ℝ => (x • z.1, z.2)) (𝓝 1) (𝓝 z) := by
      simpa only [Pi.smul_apply', id_eq, one_smul] using
        (continuous_id.smul (continuous_const (y := z.1)) |>.prodMk
          (continuous_const (y := z.2))).tendsto (1:ℝ)
    obtain ⟨x, hx, m⟩ := (frequently_gt_nhds (1:ℝ) |>.and_eventually
      (t.eventually (Z.O.isOpen.eventually_mem hz))).exists
    apply lt_of_le_of_ne (C hz)
    intro eq
    have a : rad (sp (x • z.1)) ≤ _ := C m
    rw [sp_smul, rad_smul, abs_of_pos (one_pos.trans hx), eq] at a
    exact (lt_mul_of_one_lt_left head.farm.rho_pos hx).not_ge a
  · intro z hz
    have w : z.1 ∈ b.warm := Z.heart_warm (Z.inside_heart (Z.O_recv hz).1)
    have reg := head.setting.setup.reg z.1 ⟨trivial, rad_nonneg _, (C hz).trans
      (head.farm.rho_lt.le.trans (by norm_num [Sector.R]))⟩
    exact w.2.2.1.and reg.sliced_near
  · intro z d p y hz _ inc
    have np : p ≠ 0 := by intro ep; simpa [ep] using inc.unit
    obtain ⟨same, h⟩ := Z.patch_agree (z := (z.1, p)) hz.1 np inc.through
    rw [same] at h
    simpa only [Sky.atTime, Sky.phase, Sky.t, Sky.ofPhase, inc.pos, tx_sp] using h
  · intro z k
    rw [per ok]
    exact ⟨fun h => by
      simpa only [← sky_shift_add, Int.cast_neg, neg_mul, add_neg_cancel, sky_shift_zero]
        using Z.O.shift h (-k), fun h => Z.O.shift h k⟩

variable [Lor.PathCalc] [Sheet.ArenaAPI] [Sheet.BasinAPI] [Node.Theory]
  [BeamAPI] [Sheet.LabelAPI]

private theorem tuple (ok : b.OK) {I : Type} {a : I → Node} {N : ℕ} (pos : 0 < N)
    (long : sightCost e.farm (cap false) b.shell ≤ N * b.shell.P)
    (h : GroupReady b.shell b.O N a) :
    PortTuple e (b.s.rep N) a := by
  have room := hall ok
  have head : Header e.farm (cap false) (b.shell.rep N) :=
    (ok.render.rep pos).bare.good.header
  have ho (i) := (h.ready i).mem
  have beam (i) : Beam e.farm (b.shell.rep N) (a i).event (a i).p :=
    beam_rep.mpr (ho i).2
  have ci (i) := room.clear N (h.later i i)
  have cost : sightCost e.farm (cap false) (b.shell.rep N) ≤ (b.shell.rep N).P := by
    simpa only [sightCost_rep, Shell.rep_P] using long
  exact {
    time i := by
      change (a i).time ∈ Ioo 0 (N*b.P)
      rw [← per ok]
      obtain ⟨l, u⟩ := (h.ready i).window
      exact ⟨one_pos.trans l, u.trans (sub_lt_self _ one_pos)⟩
    distinct := fun _ _ e => by_contra fun ne => (h.quiet ne).ne e
    patch := fun i => (ho i).1.1
    notMem_locus := fun i => (ho i).1.2
    tube := fun i => room.tube (ho i)
    good := fun i => (h.ready i).good
    beam := beam
    clearI := ci
    clearX := fun i => (head.beams.visionX (beam i).sight).clear_of (ci i) cost
  }

variable [Requested] [Requested.API] [PBHAPI] [ReplyAPI] [KWF.API] [Park.API]

private theorem chooseBase (e : Env) :
    ∃ (s : Show e.θ) (n : ℕ) (g : Park.Knurl (Fin n) e.n), ∃ pool r, Requested.valid e →
      ∃ (d : ℕ) (b : Scope e d), ∃ ker N ε,
        Qualification b ker N ε s g pool r := by
  by_cases he : Requested.valid e
  case neg =>
    exact ⟨default, default, ⟨0,0,0,0⟩, default, default, fun e => (he e).elim⟩
  obtain ⟨d, b, ok, pbh⟩ := PBHAPI.exists_pbh ((Requested.API.iff e).mp he)
  have dance := (hall ok).dance
  obtain ⟨ker, sound, pulse, paint⟩ := KWF.API.kernel ok dance.toZoneOK dance.toFloor
  have Z := ok.geom
  have r := ok.reply
  let := Bench.rig b ker
  have : Design.OK := {
    dance := dance, sound := sound, pbh := pbh
    gamma := show 0 < b.τ.γ by linarith only [ok.fast, ok.slack, ok.rate]
    rate := ok.rate
    regC := ⟨fun h => (r.C_sm (Z.O_recv h)).cd, fun h => r.C_dilate (Z.O_recv h)⟩
    regS := ⟨fun h => (r.S_sm h).cd, fun h => r.S_dilate h⟩
    shiftC := fun h k v => by simpa only [← per ok] using! r.C_shift (Z.O_recv h) k v
    shiftS := fun h k => by simpa only [← per ok] using! r.S_shift h k
  }
  have late : ∀ᶠ N : ℕ in atTop, sightCost e.farm (cap false) b.shell ≤ N * b.shell.P :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const dance.period).eventually (eventually_ge_atTop _)
  obtain ⟨N, ⟨n, a, g, r, ε, h⟩, long⟩ :=
    ((Park.API.design Z.O_nonempty e.n (eta_pos _)).and_eventually late).exists
  obtain ⟨pool, built, op, ha⟩ := mem_nhds_iff.mp h

  refine ⟨_, _, g, pool, r, fun _ => ⟨_, b, ker, N, ε, ok, rfl, inferInstance, pulse, paint, op,
    ⟨_, ha⟩, fun ha => built ha, fun ha => tuple ok (built ha).pos long (built ha).ready, ?_⟩⟩
  intro a ha i j k l
  rw [show (b.s.rep N).P = N * b.shell.P by rw [per ok]; rfl]
  exact fun lt => dance.pair (dance.echoPair (built ha).ready i j k l lt).toOrdered

theorem makeReceipt : @Receipt _ _ _ makeBase := by
  have := exists_base
  refine Classical.epsilon_spec ?_
  choose s n g p r h using chooseBase
  let : Base := ⟨s, n, fun e => (g e).base, fun e => (g e).intensity, p,
    fun e => (g e).readScale, fun e => (g e).sendScale, r⟩
  exact ⟨this, ⟨fun {e} => h e⟩⟩

end Selection

variable [Base] [Requested]

section Consequences

variable [Receipt]

theorem makeRenderBaseAPI : RenderBaseAPI where
  rendered he := by
    obtain ⟨_, b, ker, _, _, q⟩ := Receipt.spec he
    let := Bench.rig b ker
    obtain ⟨_, ha⟩ := q.nonempty
    rw [q.repeatShow]
    exact q.ok.render.rep (q.built ha).pos

omit [SiteCore] [SiteData] [StoryAPI]

theorem makePoolAPI : PoolAPI where
  good he := by
    obtain ⟨_, b, ker, _, _, q⟩ := Receipt.spec he
    let := Bench.rig b ker
    obtain ⟨_, ha⟩ := q.nonempty
    exact ⟨q.nonempty, q.openPool, q.tuple, (q.built ha).radius, (q.built ha).sign,
      (q.built ha).intensity_le, (q.built ha).read_ne, (q.built ha).send_ne⟩

theorem makePoolPairsAPI : PoolPairsAPI where
  pairs he := by
    obtain ⟨_, _, _, _, _, q⟩ := Receipt.spec he
    exact ⟨q.pair⟩

end Consequences

/-! ## Desk after layout -/

open Stab.Ray SmoothBranching.Stab.Laser.Ray Stabilization.Branching.Stab.Laser.Ray Laser.GlobalK SmoothBranching.Ultra

variable [Node.Theory] {N : ℕ}

omit [Base] [Tracks] [Stage] [Requested] [SiteCore] [SiteData] [StoryAPI] in
private theorem patch (K : Key) (dance : Dance e.farm b.shell b.O)
    (core : K.Core)
    (h : GroupReady b.shell b.O N K.fleet.node) (g : K.fleet.g = b.shell.i)
    (p : K.fleet.P = N * b.shell.P) : ∃ J, Patch b K J := by
  have mem : {l | l ∈ K.fleet.labels ∧ ∀ i, K.fleet.sky i l ∈ b.O} ∈ 𝓝 0 := by
    refine (K.fleet.labels_open.eventually_mem core.geometry.zero_label).and
      (eventually_all.mpr fun i => ?_)
    unfold Fleet.sky
    rw [g]
    exact (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually
      (dance.spot_mem (h.ready i).toAdmitted)
  obtain ⟨U, u, V, v, free⟩ := mem_nhds_prod_iff.mp (eventually_all.mpr
    (fun i => eventually_all.mpr fun j => dance.patch h i j))
  refine ⟨_, inter_mem mem (inter_mem u v), fun _ l => l.1.1, fun i _ l => l.1.2 i, ?_⟩
  intro i j k l l' hl hl'
  unfold Fleet.sky
  rw [g, p]
  exact free (a := (l, l')) ⟨hl.2.1, hl'.2.2⟩ i j k

variable [Layout] [HeaderFace] [GeometryAPI] [Frame.ReadingAPI] [Wedge.MoldAPI]
  [Layout.Suit] [Optics.Threats] [Layout.World] [Layout.Basic]

variable {M : Wedge.Mold} {scale : Scale} {δ r : Hy ℝ}
  {dev : Fin (Base.count e) → Hy Device}
  {ker : Kernel} {ε : ℝ}

private theorem install
    (q : Qualification b ker N ε (Base.show0 e) (knurl e) (Base.pool e) (Base.radius e))
    (he : Requested.valid e) (set : Settings e M scale δ r dev) :
    Installed b (socket e M scale 1) N := by
  let := Bench.rig b ker
  have := q.rig
  have play := q.built (Layout.Basic.nodes he)
  have ready : GroupReady b.shell b.O N (Layout.fleet e).node :=
    ⟨fun i => play.ready.ready (.inl i), fun i j => play.ready.later (.inl i) (.inl j),
      fun {i j} ne => play.ready.quiet (Sum.inl_injective.ne ne)⟩
  have valid := Layout.World.valid he
  have header := q.ok.render.bare.good.header
  have story := q.ok.render.bare.story
  let s := Base.show0 e
  have sh : s = b.s.rep N := q.repeatShow
  have g : (Layout.fleet e).g = b.g := by change s.site.i = _; rw [sh]; rfl
  have p : (Layout.fleet e).P = N * b.P := by change s.P = _; rw [sh]; rfl
  have away : (Layout.fleet e).lanes ⊆ b.punctured := by
    intro x hx
    have ne : sp x ≠ (s.site.shell.red (x 0)).1 := valid.safe.full.away hx
    rw [sh] at ne
    exact ne
  have off {x} (hx : x ∈ b.punctured) : s.ref.view.coord x ≠ 0 := by
    rw [sh]
    have slot := story.aligned
    intro zero
    have ray := slot.facts.pRay_eq (x 0)
    rw [story.seam, header.pRay_red] at ray
    have hit := (slot.good (x 0)).ok.X_inv (sp x)
    change Frame.Slot.inv (b.s.slots (x 0)).1 (sp x) = 0 at zero
    rw [zero] at hit
    exact hx (hit.symm.trans (congrArg Prod.fst ray))
  obtain ⟨_, _, fit⟩ := set.built.fit

  refine {
    core := set.core
    framed := Layout.Basic.framed he
    base := by change s.u.uncurry = _; rw [sh]; rfl
    param := by change (s.scene.env s.u).uncurry = _; rw [sh]; rfl
    g := g, pos := play.pos, period := p
    radius := rfl
    heart := ?_
    punctured := away
    diamond := ?_
    extra := ⟨(socket e M scale 1.5).zone, set.larger, ?_⟩
    patch := patch _ OK.dance set.core ready g (by rwa [per q.ok])
  }
  · intro x hx
    have gap : s.ref.h.gap x ≤ 0 := by rw [sh]; exact hx.1
    have hn := off hx.2
    exact fit.nested (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (subset_closure (set.built.covers x gap hn)) hn
  · intro i x hx
    have hit : x ∈ closure (Layout.fleet e).collision :=
      subset_closure (Fleet.mem_collision hx)
    have inner := (valid.safe.tube hit).trans header.farm.rho_lt
    have inside : x ∈ b.inside :=
      sub_neg.mpr (inner.trans ((by norm_num : (0.001:ℝ) < 0.0995).trans
        (header.front.band _ _).1))
    have out : x ∉ s.scene.setup.locus := Set.disjoint_left.mp valid.locus hit
    rw [sh] at out
    exact ⟨q.ok.geom.inside_heart inside, out⟩
  · intro x hx
    exact fit.nested (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hx.1 (off (away hx.2))

variable [MacroAPI] [Laser.Plan] [Laser.Fill.Rim] [Bench.Reconstruction] [Receipt]

variable [RenderBaseAPI] [PoolAPI] [Layout.ClearanceAPI]

theorem makeBooth : Booth where
  runs {e} he M scale δ r dev set := by
    obtain ⟨d, b, ker, N, ε, q⟩ := Receipt.spec he
    have a := almanac he
    have seat (i) : Layout.spot e i = (Layout.extra e i).spot b.g 0 := by
      unfold Layout.spot
      rw [q.repeatShow]
      rfl
    let : Bench.Console := ⟨e, d, b, ker, N, socket e M scale 1,
      knurl e, Layout.extra e, Layout.duration e, Base.radius e, ε, δ, r, dev⟩
    have : Bench.Ready := by
      refine ⟨q.ok.geom, MacroAPI.macros q.ok, per q.ok, q.ok.slack, q.rig, q.pulse,
        install q he set, q.paint, fun i => ?_, fun i => ?_, ?_, set.time, set.angle, set.design⟩
      · have c := (a.clear i).cruise
        rw [seat, q.repeatShow] at c
        exact ⟨c.toStroke, c.ne, c.punctured, c.outside⟩
      · simpa only [seat] using! a.secure i
      · rw [show Bench.nodes = Layout.port e from funext (by rintro (_|_) <;> rfl)]
        exact q.built (Layout.Basic.nodes he)
    rw [q.repeatShow]
    exact ⟨Bench.Reconstruction.pocket, Bench.Reconstruction.service⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  Stabilization.Branching.Stab.Port.Control.makeBase
  Stabilization.Branching.Stab.Port.Control.makeReceipt
  Stabilization.Branching.Stab.Port.Control.makeRenderBaseAPI
  Stabilization.Branching.Stab.Port.Control.makePoolAPI
  Stabilization.Branching.Stab.Port.Control.makePoolPairsAPI
  Stabilization.Branching.Stab.Port.Control.makeBooth

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control
