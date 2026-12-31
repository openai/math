module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Ray.Narrow
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Ray.West
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control.RenderBase
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control.Pool
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabPlayTailStationTail
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.StabLaserRayDeployment
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Gallery
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Sensor
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching

open scoped Names

open_stabilization_methods

/-!
# Placing beams

Apply the shrinking jacket to a narrowed packet, establish invariants for campaign
selection, and give the deployment and interaction geometry for probes.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
public section

section
namespace Stab.Laser.Ray
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser SmoothBranching.Stab.Laser.Ray

open Set Filter Branching.Stab.Port SmoothBranching.Stab.Port Cal Branching.Cyl SmoothBranching.Cyl SmoothBranching.Bichar SmoothBranching.Geometry
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

variable {n : ℕ}

namespace Route

variable {φ : Farm} {R : ℝ} {s : Show φ.θ} {J : Fin n → Node} {q : Shape n}
variable (r : Route φ R s J q) {i : Fin n} {k : ℤ}
include r

local notation "S" => s.site.shell
local notation "F" => packet s J q
local notation "M" => order φ
variable [LensAPI]

lemma safe : Safe F φ S (coat F) M where
  full := r.full
  jacket := r.full.jacket
  tube hx := (r.collision hx).1
  clean := r.clean_lanes
  clean_collision := disjoint_left.mpr fun _ hx => (r.collision hx).2
  tangent := r.tangent

end Route

end Stab.Laser.Ray
end

namespace Stab.Laser.Ray
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser SmoothBranching.Stab.Laser.Ray

open Set Filter Branching.Stab.Port SmoothBranching.Stab.Port Cal Branching.Wedge SmoothBranching.Wedge Optics SmoothBranching.Geometry SmoothBranching.Bichar SmoothBranching.Ultra
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

/-! ## Repeating sets -/

@[expose] def Repeats (g : Shell) (S : Set (V 4)) : Prop :=
  ∀ x ∈ S, ∀ k, x + tick g k ∈ S

variable {g : Shell} {U V' : Set (V 4)}

lemma Repeats.sub (h : Repeats g U) {x} (hx : x ∈ U) (k) :
    x - tick g k ∈ U := by rw [sub_eq_add_neg, ← tick_neg]; exact h x hx _

lemma Repeats.compl (h : Repeats g U) : Repeats g Uᶜ :=
  fun _ hx k hy => hx (by simpa using h.sub hy k)

lemma Repeats.union (h : Repeats g U) (h' : Repeats g V') : Repeats g (U ∪ V') :=
  fun x hx k => hx.imp (fun u => h x u k) (fun v => h' x v k)

lemma Repeats.iUnion {ι : Type*} {U : ι → Set (V 4)} (h : ∀ i, Repeats g (U i)) :
    Repeats g (⋃ i, U i) := by
  intro x hx k
  obtain ⟨i, u⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨i, h i x u k⟩

lemma Repeats.closure (h : Repeats g U) : Repeats g (closure U) :=
  fun _ hx k => (show MapsTo (· + tick g k) U U from fun x u => h x u k).closure
    (continuous_id.add continuous_const) hx

lemma repeats_of_web (h : Optics.Web g.P U) : Repeats g U := fun _ x => h.period x

lemma repeats_wire {E : Type} [Zero E] {f : Ground E} (hf : Function.Periodic f g.P) :
    Repeats g (Ha.footprint f) := by
  have h : Repeats g (Function.support f.uncurry) := by
    intro x hx k
    simp only [Function.mem_support, Ground.uncurry, Pi.add_apply, tick, sp_add,
      sp_tx, add_zero, tx_zero, ← zsmul_eq_mul]
    rw [hf.zsmul k]
    exact hx
  rintro x ⟨hx, u⟩ k
  exact ⟨h.closure x hx k, by simpa [tick, sp_add] using u⟩

lemma repeats_locus {s : Ha.Setup} (p : s.Periodic g.P) : Repeats g s.locus :=
  .union
    (.iUnion fun i => ((repeats_wire (p.recvX i)).union (repeats_wire (p.recvC i))).union
      (repeats_wire (p.recvA i)))
    (.iUnion fun i => ((repeats_wire (p.sendX i)).union (repeats_wire (p.sendC i))).union
      (repeats_wire (p.sendA i)))

class CrewAPI [Stage] : Prop where
  crew {e : Env} {l} {s : Show e.θ} : Rendered e l s → Crew e.farm (cap l) s
  locus {e : Env} {l} {s : Show e.θ} : Rendered e l s →
    IsClosed s.setup.locus ∧ Repeats s.site.shell s.setup.locus

theorem crewLaw [SiteCore] [SiteData] [HeaderFace] [BeamAPI]
    [Frame.ReadingAPI] [Frame.ZoomAPI] [Sheet.LabelAPI] [Sheet.ZoomGentleAPI]
    [Stage] [StoryAPI] [Cusp.Engine] [Gear.Climate] [Tracks]
    [Wedge.StageAPI] [RegularityAPI] [StationTailAPI] :
    CrewAPI where
  crew h := crew h (fun {_} hp ha {_ _} ht hl => h.tail hp ha ht hl)
  locus {_ _ s} h := by
    obtain ⟨_, hv⟩ := h.exists_vocal.exists
    obtain ⟨_, hv⟩ := hv.exists
    obtain ⟨_, v, -⟩ := hv _ zero_lt_one
    have b := v.base_on.studio.setup
    obtain ⟨_, -, t⟩ := b.timed
    exact ⟨t.isClosed_locus, repeats_locus
      ((show s.P = s.site.shell.P from h.bare.story.period) ▸ b.periodic)⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Ray.crewLaw

open Port.Control in
class EastAPI [Stage] [Base] [Requested] : Prop where
  sky {e : Env} (he : Requested.valid e) {J : Base.Port e → Node}
      {q : Hy (Shape (Base.count e))}
      (hJ : J ∈ Base.pool e)
      (d : Draft e.farm (cap false) (Base.show0 e) (fun i => J (.inl i)) q) :
    Ev (LongSky (Base.show0 e) (coat (packet (Base.show0 e) (fun i => J (.inl i)) q)))

end Stab.Laser.Ray

end

/-!
# Deployment and interaction geometry of probes

Assemble solo packets with their observation windows (including the
limiting phase on the page) and capture all pairs of interacting
packets, modulo echo, in finitely many compact cells; confine the
interaction in the single-hit case.
-/

section
namespace Generic.Waves.Deployment
open SmoothBranching

open Set Filter Branching.Stab SmoothBranching.Stab SmoothBranching.Stab.Port Branching.Stab.Port SmoothBranching.Stab.Laser Branching.Stab.Laser Cal Branching.Cyl SmoothBranching.Cyl SmoothBranching.Bichar SmoothBranching.Geometry Branching.Wedge SmoothBranching.Wedge SmoothBranching.Ultra
open Branching.Stab.Laser.Ray hiding shoot
open SmoothBranching.Stab.Laser.Ray hiding shoot
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

/-! ## Emission

Pass from an impact chart with normalized angular coordinate
to the test with the full momentum.
-/

section

def swell (A : Label → Sky) (y : (Label × ℝ) × ℝ) : ℝ × V 3 × ℝ :=
  (y.1.1.1, y.2 • (A y.1.1).2, y.1.2)

variable {g : Met} {A : Label → Sky} {r t : ℝ}

lemma switch_swell (h : Nozzle g A 0) (hr : 0 < r) :
    Switch ∞ (swell A) ((0, t), r) := by
  refine Switch.make (by simp [Label, V, Module.finrank_prod]) (by simp)
    (contDiffAt_fst.fst.fst.prodMk ((contDiffAt_snd.smul
      ((h.cd.comp ((0,t),r) (f := fun p => p.1.1) contDiffAt_fst.fst).snd)).prodMk contDiffAt_fst.snd)) ?_
  rintro ⟨⟨v, b⟩, a⟩ hv
  have d := HasTan.id (((0 : Label), t), r) ((v, b), a)
  have e : (v.1, a • (A 0).2 + r • (fderiv ℝ A 0 v).2, b) = 0 :=
    ((d.fst.fst.fst.prod ((d.snd.smul (d.fst.fst.comp
      (HasTan.of_diff h.diff)).snd).prod d.fst.snd)).eq).symm.trans hv
  obtain ⟨he, eq, rfl⟩ := Prod.mk_eq_zero.mp e |>.imp_right Prod.mk_eq_zero.mp
  have vv := h.rank v (-(r⁻¹ * a)) he (by
    rw [neg_smul, mul_smul, ← smul_neg, ← eq_neg_of_add_eq_zero_right eq, inv_smul_smul₀ hr.ne'])
  subst v
  simpa [h.ne] using eq

lemma emits_of {z x : V 4} {p : V 3} {f : ℝ → ℝ} {φ : V 4 → ℝ}
    (h : Nozzle g A 0)
    (map : Filter.map (impact g A) (𝓝 (0, x 0)) = 𝓝 x)
    (center : ∀ l, (A l).1 = (Node.drift g).flow 0 z l.1)
    (hr : 0 < r) (hp : (A 0).2 = r • p)
    (read : ∀ᶠ y in 𝓝 (0, x 0), φ (impact g A y) = f y.1.1) :
    Emits g z p f φ x := by
  have eq : shoot g z ∘ swell A =ᶠ[𝓝 ((0, x 0), r⁻¹)] impact g A ∘ Prod.fst := by
    filter_upwards [continuous_snd.continuousAt.eventually (eventually_gt_nhds
      (inv_pos.mpr hr))] with y hy
    simp only [Function.comp_apply, shoot, swell, ← center]
    change tx _ (ray g (A y.1.1).t (rescale y.2 (A y.1.1).phase) _).1 = _
    rw [ray_rescale hy]; rfl
  have e : Filter.map (swell A) (𝓝 ((0, x 0), r⁻¹)) = 𝓝 (0,p,x 0) := by
    rw [(switch_swell h (inv_pos.mpr hr)).map_nhds, swell, hp, inv_smul_smul₀ hr.ne']
    rfl
  constructor
  · rw [← e, map_map, map_congr eq, ← map_map, map_fst_nhds]; exact map
  · rw [← e, eventually_map]
    filter_upwards [eq, continuous_fst.continuousAt.eventually read] with _ e v
    exact (congrArg φ e).trans v

end

/-! ## Compact windows -/

/-- Thicken a narrow target set, testing conditions on every point
of the thickening in the limit of infinitesimal width. -/
lemma cushion {E : Type} [SeminormedAddCommGroup E] [ProperSpace E]
    (U : ℝ → Set E) (P : ℝ → E → Prop)
    (h : ∀ {a : Hy ℝ}, Near (𝓝[>] 0) a → ∀ {x : Hy E}, Ev (x ∈ U a) →
      ∃ z, Near (𝓝 z) x ∧ ∀ {y : Hy E}, Near (𝓝 z) y → Ev (P a y)) :
    ∃ a, 0 < a ∧ ∃ K, IsCompact K ∧ U a ⊆ interior K ∧ K ⊆ {x | P a x} := by
  have cond : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ x ∈ U a, ∀ y, dist x y < a →
      y ∈ Metric.closedBall 0 a⁻¹ ∧ P a y := by
    refine eventually_iff_near.mpr fun a ha => ev_forall.mpr fun x => ev_imp.mpr fun hx =>
      ev_forall.mpr fun y => ev_imp.mpr fun d => ?_
    obtain ⟨z, zx, p⟩ := h ha hx
    have zy := zx.trans_dist (near_zero_le ha.of_within
      (d.mono fun e => ⟨dist_nonneg, e.le⟩))
    obtain ⟨C, _, b⟩ := zy.bounded
    exact ((b.and (ha.ev (tendsto_inv_nhdsGT_zero.eventually (eventually_ge_atTop C)))).and (p zy)).mono
      fun ⟨⟨e,r⟩,py⟩ => ⟨mem_closedBall_zero_iff.mpr (e.le.trans r),py⟩
  obtain ⟨a, pos, c⟩ := ((show ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a from self_mem_nhdsWithin).and cond).exists
  change 0 < a at pos
  let A := {y | ∃ x ∈ U a, dist x y < a/2}
  have sub (y) (hy : y ∈ closure A) : y ∈ Metric.closedBall 0 a⁻¹ ∧ P a y := by
    obtain ⟨z, ⟨x,hx,d⟩, d'⟩ := Metric.mem_closure_iff.mp hy _ (half_pos pos)
    refine c x hx y ((dist_triangle x z y).trans_lt ?_)
    rw [dist_comm z y]
    exact (add_lt_add d d').trans_eq (add_halves _)
  refine ⟨a, pos, closure A, (isCompact_closedBall ..).of_isClosed_subset
    isClosed_closure (fun y hy => (sub y hy).1), ?_, fun y hy => (sub y hy).2⟩
  intro x hx
  exact mem_interior_iff_mem_nhds.mpr (mem_of_superset (Metric.ball_mem_nhds _ (half_pos pos))
    fun y d => subset_closure ⟨x, hx, (dist_comm x y).trans_lt d⟩)

lemma seen {f : Fleet 1} {m red} (g : f.Full m red)
    {x : V 4} {h : Half} (hx : f.On 0 h 0 x) {w} (hw : 0 < w)
    {a : Hy ℝ} (ha : Near (𝓝 0) a) {y : Hy (V 4)} (hy : Near (𝓝 x) y) :
    Ev (Seen f w a y) := by
  have near := hy.map_nhds (g.smooth.label hx.lanes hx.field).continuousAt
  rw [g.on_label hx] at near
  have sm := near.map_nhds (f.cd_size (m := ∞)).continuous.continuousAt
  rw [f.size_zero] at sm
  have clk := (show Near (𝓝 0) (f.phase y) from near.fst).map_nhds
    (g.clock_cd 0 0 (by simpa using g.maxT_pos)).continuousAt
  have e : f.clock 0 0 = (f.node 0).time := Node.stamp_zero ..
  have pos : 0 < h.sign * (x 0 - f.clock 0 0) := hx.side
  filter_upwards [hy.ev (g.near_on hx), sm.ev (eventually_lt_nhds hw),
    ha.ev_lt ((Near.const _).mul ((hy.apply 0).sub clk)) pos,
    ha.ev_lt ((Near.const _).mul ((hy.apply 0).sub (Near.const _))) pos] with _ on sm mn mz
  exact ⟨_, on, sm, mn.le, by rw [← e]; exact mz.le⟩

/-! ## Pair control through I -/

section

variable {f : Fleet 1} {h : Half} {x y : V 4}

def heading (f : Fleet 1) := fun x => dir (sp (f.k x))

lemma heading_cont {m red} (g : f.Full m red) (hl : x ∈ f.lanes) :
    ContinuousAt (heading f) x := by
  have hf := f.lanes_subset_field hl
  have hk : ContinuousAt f.k x := by
    rw [continuousAt_pi]
    intro i
    exact ((g.smooth.phase hl hf).continuousAt_fderiv
      ((by decide : (0 : ℕ∞ω) < 3).trans_le g.smooth.order).ne').clm_apply continuousAt_const
  exact (differentiableAt_dir ((g.wav hl).sp_ne (g.reg hf).sliced)).continuousAt.comp
    (x := x) (f := sp ∘ f.k) (continuous_sp.continuousAt.comp hk)

lemma reroot {g U z p} (a : RayOn g U z p x) :
    RayOn g U x (ray g (z 0) (sp z, p) (x 0)).2 y ↔ RayOn g U z p y := by
  have e : (sp x, (ray g (z 0) (sp z, p) (x 0)).2) = ray g (z 0) (sp z, p) (x 0) :=
    Prod.ext a.pos.symm rfl
  constructor
  · rintro ⟨b, eq⟩
    rw [e] at b eq
    have c := a.through.trans b
    rw [a.through.lives.comp c.lives] at eq
    exact ⟨c, eq⟩
  · rintro ⟨b, eq⟩
    exact ⟨by rw [e]; exact a.through.changeStart b,
      by rw [e, a.through.lives.comp b.lives]; exact eq⟩

lemma relay [SiteCore] [BeamAPI] [Node.Theory] (g : f.Geometry) (hx : f.On 0 h 0 x) :
    RayOn f.g f.field x (heading f x) y ↔
      RayOn f.g f.field (f.node 0).event (f.node 0).p y := by
  obtain ⟨b, hb, eq⟩ := (g.good 0).spot_zero
  have a := hx.via
  conv_rhs => rw [← rayOn_smul hb]
  change _ ↔ Via _ _ ((f.node 0).event, b • (f.node 0).p) _
  rw [← eq, heading, rayOn_dir, g.k_fly hx, Sky.cov, sp_wav]
  exact reroot a

lemma head_back [SiteCore] [BeamAPI] [Node.Theory] (g : f.Geometry) (hx : f.On 0 h 0 x) :
    RayOn f.g f.field x (heading f x) (f.node 0).event := by
  obtain ⟨b, hb, e⟩ := (g.good 0).spot_zero
  have a := hx.via
  rw [Fleet.sky, e] at a
  replace a := (rayOn_smul hb).mp a
  exact (relay g hx).mpr ⟨a.through.sub left_mem_uIcc, by rw [ray_self]⟩

end

variable {e : Env} {laser : Bool} {s : Show e.θ}
  {l l' : Pose} {d d' : Deployment} {x : V 4}

local notation "F" => d.fleet s l
local notation "G" => d'.fleet s l'
local notation "S" => s.site.shell
local notation "R" => cap laser

lemma pass_tick (c : Crew e.farm R s) {z p}
    (a : RayOn s.site.i chamber z p x) (k : ℤ) :
    RayOn s.site.i chamber (z + tick S k) p (x + tick S k) := by
  have eq : Bichar.shift (k * (S).P) s.site.i = s.site.i := funext (per_tick c.periodic k)
  constructor
  · simp only [tick, Pi.add_apply, sp_add, sp_tx, add_zero, tx_zero]
    exact (through_shift _ (U := chamber)
      (fun y => show radius y < _ ↔ radius (y + tick S k) < _ by rw [radius_tick])).mp
      (by rw [eq]; exact a.through)
  · simp only [tick, Pi.add_apply, sp_add, sp_tx, add_zero, tx_zero]
    rw [← ray_shift, eq]
    exact a.pos

lemma nav (c : Crew e.farm R s) (v : l.Valid e.farm R S) :
    Nav e.farm R S l.source := ⟨c.toAtlas, v.beam⟩

lemma Valid.step (v : d.Valid e laser s l) (k) : (F).step k = tick S k := by
  rw [tick, v.period]; rfl

section

variable (c : Crew e.farm (cap laser) s)
  (v : d.Valid e laser s l) (v' : d'.Valid e laser s l')
  (p : Pose.Pair s.site.shell l l')
include c v v' p

lemma transverse [SiteCore] [BeamAPI] [Node.Theory] {h h' k}
    (hx : (F).On 0 h 0 x)
    (hy : (G).On 0 h' 0 (x + tick S k)) :
    heading F x ≠ heading G (x + tick S k) := by
  intro eq
  have a := pass_tick c (head_back v.safe.full.toGeometry hx) k
  rw [eq] at a
  have b := (relay v'.safe.full.toGeometry hy).mp a
  exact p.right k ((nav c v'.pose).chamber_iff.mp b).1

omit v v' p in
lemma near_stem (b : l.Valid e.farm R S)
    {a : Hy ℝ} (ha : Near (𝓝[>] 0) a)
    {x : Hy (V 4)} (hx : Ev (x ∈ l.stem S a)) :
    ∃ z : Hy Sky, Near (𝓝 l.source) z ∧ Ev (Sight e.farm S z.1 z.2) ∧
      Ev (ReachI S z.1 z.2 x) := by
  obtain ⟨z, hz⟩ := ev_exists.mp hx
  have n : Near (𝓝 l.source) z := (Near.const _).trans_dist
    (near_zero_le ha.of_within (hz.mono fun h => ⟨dist_nonneg,
      (dist_comm ..).trans_le h.1.le⟩))
  exact ⟨z, n, (n.ev ((nav c b).near b.strict)).mono fun h => h.beam.sight, hz.right⟩

lemma near_joint (pl : PortLimit e.farm R (fun [UIdx] => S) S)
    {a : Hy ℝ} (ha : Near (𝓝[>] 0) a) {w : Hy (ℤ × V 4)}
    (hw : Ev (radius w.2 ≤ 0.1335 ∧ w.2 ∈ l.stem S a ∧
      w.2 + tick S w.1 ∈ l'.stem S a)) :
    ∃ k x, Near (𝓝 (k,x)) w ∧ x ∈ chamber ∧
      x ∈ jointI S l.source l'.source k := by
  obtain ⟨_, h₁, s₁, r₁⟩ := near_stem c v.pose ha hw.right.left
  obtain ⟨_, h₂, s₂, r₂⟩ := near_stem c v'.pose ha hw.right.right
  obtain ⟨k, eq, u⟩ := (pl.joints v.pose.beam v'.pose.beam h₁ h₂ s₁ s₂).i (k := w.1)
    (y := w.2) (r₁.and r₂)
  obtain ⟨x, hx, near⟩ := u.resolve_left (p.labels k)
  have le : radius x ≤ 0.1335 :=
    le_of_tendsto (near.map_nhds cont_radius.continuousAt).tendsto hw.left
  exact ⟨k, x, ((Near.const k).tendsto.congr' (eq.mono fun h => h.symm)).prodMk_nhds near.tendsto,
    le.trans_lt (by norm_num), hx⟩

variable [SiteCore] [BeamAPI] [Node.Theory]

lemma cells (pl : PortLimit e.farm R (fun [UIdx] => S) S)
    {w : ℝ} (hw : 0 < w) {U : Set (V 4)} (hu : U ∈ 𝓝 l.e) :
    ∃ K, Cells laser s l l' d d' w U K := by
  let T (a : ℝ) := {z : ℤ × V 4 | radius z.2 ≤ 0.1335 ∧ z.2 ∈ l.stem S a ∧
    z.2 + tick S z.1 ∈ l'.stem S a}
  let P (a : ℝ) (z : ℤ × V 4) := (Seen F w a z.2 ∧ Seen G w a (z.2 + tick S z.1)) ∧
    heading F z.2 ≠ heading G (z.2 + tick S z.1) ∧
    (l.SingleHit R S l' → z.1 = 0 ∧ z.2 ∈ U) ∧ ¬ l.Apart S l'
  have cond : ∀ {a : Hy ℝ}, Near (𝓝[>] 0) a → ∀ {z : Hy (ℤ × V 4)}, Ev (z ∈ T a) →
      ∃ z₀, Near (𝓝 z₀) z ∧ ∀ {y : Hy (ℤ × V 4)}, Near (𝓝 z₀) y → Ev (P a y) := by
    intro a ha z hz
    obtain ⟨k, x, zx, xc, a₁, a₂⟩ := near_joint c v v' p pl ha hz
    change ReachI S l.z l.p x at a₁
    change ReachI S l'.z l'.p (x + tick S k) at a₂
    refine ⟨_, zx, ?_⟩
    intro y hy
    obtain ⟨_, hx⟩ := v.center xc (fun e => p.right k (e ▸ a₂)) a₁
    have xct : x + tick S k ∈ chamber := (Ray.radius_tick k x).trans_lt xc
    obtain ⟨_, ht⟩ := v'.center xct (by
      intro e
      apply p.left (-k)
      rw [← e, show Pose.step S (-k) = tick S (-k) from rfl,
        tick_neg, add_neg_cancel_right]; exact a₁) a₂
    have eq : Ev (y.1 = k) := hy.fst.open (isOpen_discrete ({k} : Set ℤ)) rfl
    have n : Near (𝓝 (x + tick S k)) (y.2 + tick S y.1) :=
      hy.snd.add (hy.fst.map_nhds (continuous_of_discreteTopology (f := tick S)).continuousAt)
    have tr := transverse c v v' p hx ht
    have h₁ := hy.snd.map_nhds (heading_cont v.safe.full hx.lanes)
    have h₂ := n.map_nhds (heading_cont v'.safe.full ht.lanes)
    have one : Ev (l.SingleHit R S l' → y.1 = 0 ∧ y.2 ∈ U) := by
      refine ev_imp.mpr fun sng => ?_
      have a := ((nav c v.pose).vx.chamber.mp a₁).1
      have b := ((nav c v'.pose).vx.chamber.mp a₂).1
      rw [ofI_tick] at b
      obtain ⟨rfl, q⟩ := (ev_const.mp sng).only a b
      obtain rfl := Cyl.injective_ofI q
      exact eq.and (hy.snd.mem hu)
    exact ((seen v.safe.full hx hw ha.of_within hy.snd).and
      (seen v'.safe.full ht hw ha.of_within n)).and
      ((h₁.ev_ne h₂ tr).and (one.and (.of_forall fun ap => ap k x a₁ a₂)))
  obtain ⟨a, ha, K, ck, tk, kp⟩ := cushion T P cond
  refine ⟨fun k => Prod.mk k ⁻¹' K, ?_, ?_, ⟨a, ha, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro k
    exact (ck.image continuous_snd).of_isClosed_subset
      (ck.isClosed.preimage (continuous_const.prodMk continuous_id)) (fun x h => ⟨(k,x),h,rfl⟩)
  · refine ((ck.image continuous_fst).finite_of_discrete).subset ?_
    rintro k ⟨x, hx⟩
    exact ⟨(k,x), hx, rfl⟩
  · intro k x h
    rw [v.step]; exact (kp h).1
  · intro k x h
    rw [v.step]; exact (kp h).2.1
  · exact fun hit _ _ h => (kp h).2.2.1 hit
  · exact fun ap _ => eq_empty_of_forall_notMem fun _ h => (kp h).2.2.2 ap
  · filter_upwards [v.narrow ha, v'.narrow ha] with _ h h' k x rr hx hy
    rw [v.step] at hy
    have t : (k,x) ∈ interior K := tk ⟨rr, h hx, h' hy⟩
    exact mem_interior_iff_mem_nhds.mpr (continuous_const.prodMk continuous_id
      |>.continuousAt (mem_interior_iff_mem_nhds.mp t))

end

/-! ## Deploying -/

def nest (l : Pose) (a : V 3) : Fin 1 → Node := fun _ => (l.z, l.p, a)

def shape (d : Deployment) : Shape 1 := ⟨d.L, d.width, fun _ => d.cone⟩

lemma aux_exists (p : V 3) : ∃ a : V 3, a - (p ⬝ᵥ a) • p ≠ 0 := by
  by_contra! h
  have e : Function.Surjective (LinearMap.toSpanSingleton ℝ (V 3) p) := fun a =>
    ⟨_, (sub_eq_zero.mp (h a)).symm⟩
  simpa [V] using LinearMap.finrank_le_finrank_of_surjective e

lemma roster (c : Crew e.farm R s) (v : l.Valid e.farm R S) :
    ∃ a, Roster e.farm R s (nest l a) := by
  obtain ⟨a, ha⟩ := aux_exists ((nest l 0 0).pole s.site.i)
  have n := nav c v
  exact ⟨a, c, fun _ => ⟨n, v.strict, c.good ⟨v.beam.sight.ne,ha⟩ n.launch_radius⟩,
    fun _ _ _ _ => Subsingleton.elim .., fun _ => v.clear,
    fun _ _ hn => False.elim (hn (Subsingleton.elim ..))⟩

section
variable (e laser s l d)

structure Active : Prop where
  pose : l.Valid e.farm R S
  route : Route e.farm R s (nest l d.aux) d.shape
  safe : Safe F e.farm S d.j (order e.farm)
  tail : (F).Tail s.toTake d.cost
  license : (F).License s d.ε
  halo : (F).Halo s.toTake d.ε d.cost
  positive : 0 < d.ε
  pitch (v) : |v| ≤ 5 * d.width → 0 < deriv l.f v
  seat : (F).σ s.toTake 0 0 = address s l

end

lemma shape_cases (q : Shape 1) : ∃ L w b, q = ⟨L,w,fun _ => b⟩ := by
  obtain ⟨L,w,b⟩ := q
  exact ⟨L,w,b 0, congrArg _ (funext fun i => congrArg b (Subsingleton.elim i 0))⟩

lemma activate [LensAPI] [LocalTheory] [Node.Theory] [MoldAPI] [Lor.PathCalc] [ChangeAPI]
    (c : Crew e.farm R s) (v : l.Valid e.farm R S) {U h}
    (hu : U ∈ 𝓝 (address s l)) (hh : 0 < h) :
    ∃ d : Deployment, d.Active e laser s l ∧ d.L < h ∧
      closure ((d.fleet s l).page s.toTake 0) ⊆ U := by
  obtain ⟨a, r⟩ := roster c v
  obtain ⟨q, dq⟩ := r.initiate
  have pitch : Ev (∀ t, |t| ≤ 5 * q.width → 0 < deriv l.f t) := by
    refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
    have tn := near_zero_bound (by simpa using (Near.const 5).mul dq.width)
      (x := t) (by simpa only [Real.norm_eq_abs] using ht)
    exact tn.ev ((v.cd.continuous_deriv (by simp)).continuousAt.eventually
      (eventually_gt_nhds v.pos))
  have result : Ev (∃ d : Deployment, d.Active e laser s l ∧ d.L < h ∧
      closure ((d.fleet s l).page s.toTake 0) ⊆ U) := by
    filter_upwards [pitch, dq.route, dq.depth.ev (eventually_lt_nhds hh),
      dq.page_in (i := 0) (by rw [r.seat_zero]; exact hu)] with _ p rt lt sub
    obtain ⟨L,w,b,eq⟩ := shape_cases q
    rw [eq] at rt sub lt p
    obtain ⟨C,eps,he,t,o,f⟩ := rt.fees
    exact ⟨⟨a,L,w,b,_,C,eps⟩, ⟨v,rt,rt.safe,t,f,o,he,p,r.seat_zero 0⟩,lt,sub⟩
  exact ev_const.mp result

lemma axis_normal {g : Met} {j : Node} (h : j.Axis g 0) :
    Sky.cov g (j.spot g 0) ⬝ᵥ sliceNormal (g j.event) = 1 := by
  have hx : j.frame g 0 *ᵥ tx 1 0 = sliceNormal (g j.event) := by
    simp [h.frame_tx, tx_zero_zero]
  rw [← hx, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  simp only [Sky.cov, Node.spot, Prod.fst_zero, Prod.snd_zero,
    h.frame_wav (rad_skyDir (by simp : rad (0 : V 2) ≤ 1)),
    Bichar.dot_tx, tx_zero, one_mul, dotProduct_zero, add_zero]

lemma grad_reparam {n} {f : ℝ → ℝ} (df : ContDiff ℝ ∞ f)
    {u : V n → ℝ} {z} (du : DifferentiableAt ℝ u z) :
    grad (f ∘ u) z = deriv f (u z) • grad u z := by
  ext i
  rw [grad, pd, ((df.differentiable (by simp) _).hasDerivAt.hasFDerivAt.comp
    z du.hasFDerivAt).fderiv]
  exact mul_comm _ _

namespace Active

variable (a : d.Active e laser s l) {h : Half}
include a

lemma n : Nav e.farm R S l.source := nav a.route.toCrew a.pose

omit a in lemma zero : 0 ∈ (F).labels := by
  show (F).size 0 < _
  rw [Fleet.size_zero]; norm_num

lemma value (hx : (F).On 0 h 0 x) : (F).phase x = 0 :=
  congrArg Prod.fst (a.safe.full.on_label hx)

lemma grad_eq (hx : x ∈ (F).lanes) :
    grad (l.f ∘ (F).phase) x = deriv l.f ((F).phase x) • (F).k x :=
  grad_reparam a.pose.cd ((a.safe.full.smooth.phase hx ((F).lanes_subset_field hx)).differentiableAt
    ((by decide : (0 : ℕ∞ω) < 3).trans_le a.safe.full.smooth.order).ne')

section
variable [Node.Theory]

lemma factor : 0 < l.rate S ∧ (F).sky 0 0 = (l.z,(l.rate S)⁻¹ • l.p) := by
  have hg := a.safe.full.good 0
  obtain ⟨b, hb, eq⟩ := hg.spot_zero
  have h := axis_normal hg.origin
  rw [eq, Sky.cov] at h
  simp only [wav_smul _ _ hb.le, smul_dotProduct, smul_eq_mul] at h
  rw [show l.rate S = b⁻¹ from eq_inv_of_mul_eq_one_right h, inv_inv]
  exact ⟨inv_pos.mpr hb, eq⟩

lemma scale : 0 < (l.rate S)⁻¹ := inv_pos.mpr a.factor.1

lemma center (hf : x ∈ (F).field) (ne : x ≠ l.z) (hx : l.reaches S x) :
    ∃ h, (F).On 0 h 0 x := by
  have v : Via (F).g (F).field ((F).sky 0 0) x := by
    rw [a.factor.2]
    exact (rayOn_smul a.scale).mpr (a.n.chamber_iff.mpr ⟨hx,hf⟩)
  have eq := at_via v
  have n : x 0 ≠ ((F).sky 0 0).t := fun t => ne (by rwa [t, at_start, a.factor.2, eq_comm] at eq)
  obtain ⟨h,p⟩ := Fleet.exists_pass zero v.through n
  exact ⟨h,p,eq⟩

lemma grad_center (hx : (F).On 0 h 0 x) :
    grad (l.f ∘ (F).phase) x = l.q S x := by
  rw [a.grad_eq hx.lanes, a.value hx, a.safe.full.k_fly hx, Fleet.fly, a.factor.2,
    Sky.atTime, Pose.q, div_eq_mul_inv, mul_smul]
  change _ • Sky.cov _ (Sky.ofPhase _ (ray (F).g (l.z 0) (rescale _ (sp l.z,l.p)) _)) = _
  rw [ray_rescale a.scale]
  rw [Sky.cov, Sky.cov, ← wav_smul _ _ a.scale.le]
  rfl

lemma emits [LensAPI] (hx : (F).On 0 h 0 x) :
    Emits (F).g l.z l.p l.f (l.f ∘ (F).phase) x := by
  have w : (F).Wide := a.route.wide
  have n := w.nozzle 0 zero
  refine emits_of n ?_ (fun _ => rfl) a.scale (congrArg Prod.snd a.factor.2) ?_
  · rw [(n.switch_one hx.through.lives (w.lens hx.toPass)).map_nhds]
    exact congrArg nhds hx.eq
  exact (w.read_impact hx.toPass).mono fun _ eq => congrArg (l.f ∘ Prod.fst) eq

lemma narrow {ε} (he : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), (F).skin t ⊆ l.stem S ε := by
  let A (u) := ((F).sky 0 u).1
  let p (u) := ((F).sky 0 u).2
  let B : Label → Sky := fun u => (A u,l.rate S • p u)
  have b : B 0 = l.source := by
    unfold B A p
    rw [a.factor.2, smul_inv_smul₀ a.factor.1.ne']; rfl
  have c := (a.safe.full.nozzle 0 zero).cd.continuousAt
  have t : Tendsto B (𝓝 0) (𝓝 l.source) := by
    rw [← b]; exact c.fst.prodMk_nhds (tendsto_const_nhds.smul c.snd)
  have n := (a.n.near a.pose.strict).and (show ∀ᶠ u in 𝓝 l.source, dist u l.source < ε from
    Metric.ball_mem_nhds _ he)
  obtain ⟨r, hr, ball⟩ := Metric.eventually_nhds_iff.mp
    ((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually n)
  filter_upwards [a.safe.full.small_size (t.eventually n),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with _ hh lt
  rintro x (⟨_,u,hx,hu⟩|hx)
  · obtain ⟨nu, dist⟩ := hh u hu.le
    exact ⟨_, dist, (nu.chamber_iff.mp ((rayOn_smul a.factor.1).mpr hx.via)).1⟩
  · obtain ⟨nx, dist⟩ := ball (lt_trans hx lt)
    exact ⟨_, dist, nx.check_iff.mpr
      ⟨nx.start, nx.launch_radius.le.trans (by norm_num [Geometry.Sector.R])⟩⟩

end

/-! ### Phase on the limiting page -/

lemma address_copy (g : Met) (eq : ∀ y, radius y < 0.106 → g y = s.site.i y) :
    (Frame.label g s.rates s.ref.s (l.z 0) (sp l.z,l.p)).1 = address s l :=
  congrArg Prod.fst (a.n.copy (a.route.compass.mark a.n).label eq).label_eq

omit a in
lemma inside {φ r g z} (n : Nav φ r g z)
    (hx : Via g.i chamber z x) (gap : g.sheet.gap x ≤ 0)
    {t} (ht : t ≤ x 0) :
    Through g.i {x | radius x < 0.106} (x 0) (ray g.i z.t z.phase (x 0)) t := by
  have sub : Through g.i {x | radius x < 0.106} z.t z.phase (x 0) := by
    rcases le_total (x 0) z.t with h|h
    · exact n.inside_past h
    refine ⟨hx.through.lives, fun u hu => ?_⟩
    have hy := via_at (hx.through.sub hu)
    rw [uIcc_of_le h] at hu
    exact (n.gap_small (n.gap_before (n.chamber_iff.mp hy).1
      (n.chamber_iff.mp hx).1 hu.2 gap)).trans (by norm_num)
  apply sub.changeStart
  rcases le_total t z.t with h|h
  · exact n.inside_past h
  exact sub.sub (mem_uIcc.mpr (Or.inl ⟨h,ht⟩))

omit a in
lemma transfer {b} {g f : Met} {r slot t p q} (m : Frame.Label (a := b) f r slot t p q)
    (h : ∀ u ≤ t, Through f {x | radius x < 0.106} t p u)
    (eq : ∀ x, radius x < 0.106 → g x = f x) : Frame.Label g r slot t p q := by
  have pass u hu := (h u hu).congr (g' := g) fun x hx =>
    (cont_radius.continuousAt.eventually (eventually_lt_nhds hx)).mono eq
  refine ⟨m.pos, fun u hu => (pass u hu).1.lives, m.tendsto.congr' ?_⟩
  filter_upwards [eventually_le_atBot t] with u hu
  rw [(pass u hu).2]

lemma ink_event [Node.Theory] (hx : (F).On 0 h 0 x) (gap : (S).sheet.gap x ≤ 0)
    (g : Met) (eq : ∀ y, radius y < 0.106 → g y = s.site.i y) :
    Frame.Label g s.rates s.ref.s (x 0) (sp x, sp (l.q S x))
      (address s l, grad (d.ink s l) (address s l)) := by
  let z := (F).sky 0 0
  have tag : 0 ∈ (F).tags := Fleet.tags_of zero
  let y := (F).σ s.toTake 0 0
  let u (w) := ((F).ofPage s.toTake 0 w).1
  have ud : DifferentiableAt ℝ u y :=
    (a.route.ofPage_cd ⟨_,tag,rfl⟩).fst.differentiableAt (by simp)
  have ue : u y = 0 := congrArg Prod.fst (a.route.left 0 tag)
  have m := (a.route.compass.zoom.labelFacts (a.route.page_wav 0 tag)).shift hx.through.lives
  have b : (sp x, sp (l.q S x)) = rescale (deriv l.f 0) (ray (F).g z.t z.phase (x 0)) := by
    rw [← a.grad_center hx, a.grad_eq hx.lanes, a.value hx, sp_smul,
      a.safe.full.k_fly hx, Sky.cov, sp_wav]
    exact Prod.ext hx.via.pos.symm rfl
  rw [b, ← a.seat, show d.ink s l = l.f ∘ u from rfl, grad_reparam a.pose.cd ud, ue]
  refine transfer ((a.route.compass.zoom.labelFacts m).rescaled a.pose.pos) (fun t ht => ?_) eq
  exact (through_rescale a.pose.pos).mpr (inside (a.route.at_label 0 zero).toNav hx.via gap ht)

/-! ### Observation -/

lemma field (g : (S).sheet.gap x ≤ 0) : x ∈ (F).field :=
  (a.n.gap_small g).trans (by change _ < 0.134; norm_num)

lemma event [Node.Theory] : ∃ h, (F).On 0 h 0 l.e :=
  a.center (a.field a.pose.gap) a.pose.ne a.pose.event

lemma look [Node.Theory] {δ} (hδ : 0 < δ) (hx : x ∈ l.look S δ) :
    (S).sheet.gap x ≤ 0 ∧ ∃ h, (F).On 0 h 0 x := by
  rcases hx with rfl | ⟨r,g,b⟩
  · exact ⟨a.pose.gap, a.event⟩
  exact ⟨g, a.center (a.field g) (by rintro rfl; simpa using hδ.trans_le b.1) r⟩

lemma look_near {δ} {x : Hy (V 4)} (hx : Ev (x ∈ l.look S δ)) :
    ∃ y, Near (𝓝 y) x ∧ y ∈ l.look S δ := by
  rcases ev_or.mp hx with he|hr
  · exact ⟨_, (Near.const _).congr (he.mono fun h => h.symm), l.event_mem_look ..⟩
  rcases a.n.classify (x := x) (Near.const _) (ev_const.mpr a.n)
    (hr.mono fun h => (a.n.check_iff.mp h.1).1) (Near.const _)
    (hr.mono fun h => ((a.n.check_iff.mp h.1).2.trans a.n.lo_sector)) with ⟨y,n,t,-⟩ | past
  · have g := n.closed a.n.closed_inside hr.right.left
    exact ⟨y,n,.inr ⟨a.n.check_iff.mpr ⟨t, (a.n.gap_small g).le.trans (by norm_num)⟩,g,
      Near.closed ((n.apply 0).sub (Near.const _)).abs isClosed_Icc hr.right.right⟩⟩
  obtain ⟨_,lt,b⟩ := ((past.1.ev (eventually_lt_atBot (l.z 0 - δ⁻¹))).and hr.right.right).exists
  exact False.elim (lt.not_ge (by linarith only [(abs_le.mp b.2).1]))

lemma wav (hx : x ∈ (F).lanes) :
    Wav ((S).i x) (grad (l.f ∘ (F).phase) x) := by
  rw [a.grad_eq hx]
  refine (a.safe.full.wav hx).smul (a.pitch _ ?_)
  have b := Fleet.label_bound a.safe.full.width_pos (Fleet.le_wide (Fleet.label_small hx))
  rw [Prod.norm_def, Real.norm_eq_abs] at b
  exact (max_le_iff.mp b).1

lemma window [Node.Theory] [LensAPI] [MoldAPI] {M : Mold} {δ w}
    (b : M.Built s.ref) (hδ : 0 < δ) (hw : 0 < w) :
    ∃ W, d.Placed s l M δ w W := by
  obtain ⟨N,c,sm⟩ := a.route.mold
  have core := a.license.core c sm (u := 0) (w := 0) (by norm_num) (by norm_num)
  have p : |(-2 : ℝ)| ≤ 2 := by norm_num
  let P (η) (x : V 4) := radius x < 0.106 ∧ x ∈ M.D s.view (-2) (-2) ∧
    x ∈ N.D s.view 0 0 ∧ Seen F w η x
  obtain ⟨η,pos,K,ck,sub,safe⟩ := cushion (fun _ => l.look S δ) P (by
    intro t ht x hx
    obtain ⟨z,n,hz⟩ := a.look_near hx
    obtain ⟨g,h,on⟩ := a.look hδ hz
    have ne := a.safe.full.away on.lanes
    obtain ⟨_,_,fit⟩ := MoldAPI.fit b
    exact ⟨z,n,fun hy =>
      ((hy.map_nhds cont_radius.continuousAt).ev
       (eventually_lt_nhds ((a.n.gap_small g).trans (by norm_num)))).and
      ((hy.mem ((fit.roomy_D p p).isOpen.mem_nhds (a.route.in_D b p p g ne))).and
        ((hy.mem (core.openD.mem_nhds (a.route.in_D c (by norm_num) (by norm_num) g ne))).and
          (seen a.safe.full on hw ht.of_within hy)))⟩)
  have cl : closure (interior K) ⊆ K := closure_minimal interior_subset ck.isClosed
  have lane (x) (hx : x ∈ interior K) : x ∈ (F).lanes :=
    Fleet.wing_lanes _ _ (safe (interior_subset hx)).2.2.2.wing
  refine ⟨⟨interior K, l.f ∘ (F).phase⟩, ?_, rfl,
    ck.of_isClosed_subset isClosed_closure cl, fun hx => (safe (cl hx)).1,
    fun _ hx => (safe (cl hx)).2.1, η, pos, fun _ hx => (safe (cl hx)).2.2.2⟩
  exact {
    isOpen := isOpen_interior
    cd := fun hx => a.pose.cd.contDiffAt.comp _ (core.smooth.phase (lane _ hx)
      (.inl (safe (interior_subset hx)).2.2.1))
    wav := fun hx => a.wav (lane _ hx)
    rate := a.factor.1
    cloud := sub
    emits := fun hx => a.emits (a.look hδ hx).2.choose_spec
    value := fun hx => congrArg l.f (a.value (a.look hδ hx).2.choose_spec)
    grad := fun hx => a.grad_center (a.look hδ hx).2.choose_spec
  }

lemma valid [Node.Theory] [LensAPI] [MoldAPI] : d.Valid e laser s l where
  pose := a.pose
  safe := a.safe
  tail := a.tail
  license := a.license
  positive := a.positive
  period := a.route.period_eq
  pitch := a.pitch
  center := a.center
  at_event := a.event
  grad_center := a.grad_center
  σ := a.seat
  address_copy := a.address_copy
  ink_event := a.ink_event a.event.choose_spec a.pose.gap
  narrow := a.narrow
  window := a.window
  halo := a.halo

end Active

public theorem theory [SiteCore] [SiteData] [Stage] [StoryAPI] [CrewAPI]
    [Node.Theory] [LocalTheory] [LensAPI] [ChangeAPI]
    [MoldAPI] [Lor.PathCalc] [BeamAPI] [HeaderWeak] [PortAPI] : DeployAPI where
  deploy h v hu hh := by
    obtain ⟨d,a,p⟩ := activate (CrewAPI.crew h) v hu hh
    exact ⟨d,a.valid,p⟩
  solo h v hδ := by
    obtain ⟨_,a,-⟩ := activate (CrewAPI.crew h) v univ_mem zero_lt_one
    obtain ⟨_,b,-⟩ := a.route.mold
    obtain ⟨w,p⟩ := a.window b hδ zero_lt_one
    exact ⟨w,p.ready⟩
  pair h v v' p hw hu := by
    have b := h.bare.story.posture.header
    exact cells (CrewAPI.crew h) v v' p (b.strongLimit b.coated.strong_const).ports hw hu

end Generic.Waves.Deployment
end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Generic.Waves.Deployment.theory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching
