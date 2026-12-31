module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.Return.Model
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.RiseLift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.GaugeScale
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.ReturnDivide
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryFace

/-!
# Evolution through reflection

## Intake

### Reflection solve: lift of the bottom data and background

We use Sweep gauge lifting on the entire background, and on the
bottom collar (here interior or with exact background agreement).
For our PEC solve we'll fix a shadow computed entirely from the
background lift. We show this satisfies the required wall law.

Both lifts through high orders of jets converge to the half-space
flat model. Specifically we also prove scaled convergence of the
curvature, in the Dirac variables.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.Return

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
open SmoothBranching.Extensions Ultra.Extensions
open scoped VacuumCollapse.Extensions.Matrix PolyFamily
open _root_.Set _root_.Filter Ultra
open scoped Topology _root_.ContDiff Real _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open CEFE Sweep Cartan

section

/-! ## Setup -/

section
variable [Request] [Design] [Moment] (L : Plan)

def Z := L.ref.Ω

def drum := Patch.drum true m

def load (G : Rep) := Gauge.lift false G (Z L) 0

def gauge (G : Rep) (x : V 4) := (load L G x).A 0

def lamp (G : Rep) := shadowOf ∘ load L G

def crew (G : Rep) :=
  scaleSpin (m^2)⁻¹ ∘ Gauge.writeState (load L G)

/-- Lift in working order on the tube (near x). -/
structure Launch (k : ℕ∞ω) (G : Rep) (x : V 4) : Prop where
  tube : x ∈ drum.tube
  cd : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ k (load L G) y
  lifted : ∀ᶠ y in 𝓝 x, Gauge.Lifted G (Z L) (load L G) y ∧ Thread (load L G y).cof 0
  exact : ∀ᶠ y in 𝓝[drum.tube] x, Exact (load L G) 1 y 0

lemma drum_eq : drum = .ball m⁻¹ (inv_pos.mpr m_pos) := Patch.drum_true m_pos

lemma Z_eq (x : V 4) : Z L x = m⁻¹ - radius x := by
  simp only [Z, Boost.Ω, Plan.ref, Plan.last, Rig.D, Rig.readL, inv_one]; ring

lemma tube_iff (x : V 4) : x ∈ drum.tube ↔ 0 ≤ Z L x := by
  rw [Z_eq, drum_eq, sub_nonneg]; rfl

lemma wall_iff (x : V 4) : x ∈ drum.wall ↔ Z L x = 0 := by
  rw [Z_eq, drum_eq, sub_eq_zero, eq_comm]; rfl

variable {k : ℕ∞ω} {G : Rep} {x : V 4}

lemma continuous_Z : Continuous (Z L) := by
  rw [funext (Z_eq L)]
  exact continuous_const.sub continuous_radius

lemma cd_Z (hr : 0 < radius x) : ContDiffAt ℝ k (Z L) x := by
  rw [funext (Z_eq L)]
  exact contDiffAt_const.sub (cd_radius hr)

lemma nhds_pos (hp : 0 < Z L x) : 𝓝[drum.tube] x = 𝓝 x :=
  nhdsWithin_eq_nhds.mpr (show ∀ᶠ y in 𝓝 x, y ∈ drum.tube from
    ((continuous_Z L).continuousAt.eventually (lt_mem_nhds hp)).mono fun y h =>
      (tube_iff L y).mpr h.le)

def W (G : Rep) (mark : V 4 → cyl) : Wall (flat 4) :=
  ⟨Lor.ofSlice G, Z L, mark⟩

structure Ready (k : ℕ∞ω) (G : Rep) (x : V 4) : Prop where
  rad : 0 < radius x
  sound : Sound (Z L) 1 k G x
  sliced : ∀ᶠ y in 𝓝 x, Sliced (G y)
  neg : G x 0 0 < 0

variable {L}

namespace Ready

lemma eventually (h : Ready L k G x) : ∀ᶠ y in 𝓝 x, Ready L k G y := by
  have g : ContinuousAt (fun y => G y 0 0) x :=
    (continuous_apply_apply 0 0).continuousAt.comp h.sound.cd.continuousAt
  filter_upwards [h.sound.eventually, h.sliced.eventually_nhds, g.eventually (gt_mem_nhds h.neg),
    continuous_radius.continuousAt.eventually (lt_mem_nhds h.rad)] with _ s a b r
  exact ⟨r, s, a, b⟩

lemma liftAt (h : Ready L k G x) : Gauge.LiftAt k G (Z L) 0 x :=
  ⟨h.sound.cd, cd_Z L h.rad, contDiffAt_const, h.sliced⟩

lemma low (h : Ready L k G x) {l : ℕ∞ω} (hl : l ≤ k) : Ready L l G x :=
  ⟨h.rad, h.sound.of_le hl, h.sliced, h.neg⟩

lemma launch [Gauge.LiftAPI] (h : Ready L (k+8) G x) (hk : k ≤ ∞)
    (hp : x ∈ drum.tube) (he : ∀ᶠ y in 𝓝[drum.tube] x, Exact (load L G) 1 y 0) :
    Launch L k G x where
  tube := hp
  exact := he
  cd := h.eventually.mono fun _ h =>
    Gauge.cd_lift _ hk (h.liftAt.of_le (by gcongr; decide))
  lifted := h.eventually.mono fun _ h =>
    let t := Gauge.lifted false (h.liftAt.of_le ((by decide : (3:ℕ∞ω) ≤ 8).trans le_add_self))
    ⟨t, t.thread h.neg⟩

lemma interior_mark (h : Ready L k G x) (hp : 0 < Z L x)
    (lo : 2 ≤ k) (hi : k ≤ ∞) (mark : V 4 → cyl) :
    ∃ U, x ∈ U ∧ (W L G mark).Local k U := by
  let w := W L G mark
  obtain ⟨U, tu, op, xu⟩ := mem_nhds_iff.mp (h.eventually.and
    ((continuous_Z L).continuousAt.eventually (lt_mem_nhds hp)))
  have nf : ∀ y, y ∉ w.face U := fun _ hy => (tu hy.1).2.ne' hy.2
  have hb : w.Basic k U :=
    { low := lo
      high := hi
      isOpen := ⟨fun _ hy => (tu hy).2.le,
        fun _ hy => mem_nhdsWithin_of_mem_nhds (op.mem_nhds hy)⟩
      regularNear := ⟨_, subset_rfl, Lor.regular_ofSlice
        (fun _ hy => (tu hy).1.sliced.self_of_nhds) op
        (fun _ hy => (tu hy).1.sound.cd.contDiffWithinAt)⟩
      cdNear := ⟨_, op, subset_rfl, (cdOn_iff_contDiffOn (flat 4) line).mpr
        (fun _ hy => (cd_Z L (tu hy).1.rad).contDiffWithinAt)⟩
      transverse := fun y hy => (nf y hy).elim }
  refine ⟨U, xu, ⟨hb, fun y hy => (nf y hy).elim⟩, hb.phys, fun y hy => ?_⟩
  have t := interior_subset hy
  have e : w.g.mat =ᶠ[𝓝 y] physical (Z L) G := by
    filter_upwards [op.mem_nhds t] with z hz
    rw [Lor.mat, Wall.g_cone (W := w) (tu hz).2, ← inv_pow]; rfl
  rw [Mfd.ricci_flat, Coord.ricci_congr e, e.eq_of_nhds, (tu t).1.sound.ric (tu t).2, mul_one]

lemma sheet {mark : V 4 → cyl} (h : Ready L k G x)
    (hm : ∃ U, x ∈ U ∧ (W L G mark).Local k U) :
    ∃ U, x ∈ U ∧ (W L G mark).Local k U ∧ Gauge.Sheet drum (W L G mark) k U := by
  obtain ⟨U, hx, hw⟩ := hm
  obtain ⟨V, hv, hvo, hxv⟩ := mem_nhds_iff.mp h.eventually
  have hw' := hw.mono ((RelOpen.refl U).inter_open hvo)
  refine ⟨U ∩ V, ⟨hx, hxv⟩, hw', hw'.toDirichlet, ?_, ?_, fun _ hy => (hv hy.2).sliced.self_of_nhds⟩
  · rw [show drum.tube = {y | 0 ≤ Z L y} from Set.ext (tube_iff L)]
    exact hw'.isOpen
  · intro y hy
    change bil (G y) (tx 1 0) (tx 1 0) < 0 ∧ _
    exact ⟨by rw [tx_single_zero, bil_single]; exact (hv hy.2).neg, zero_lt_one⟩

variable [Gauge.SheetAPI]

lemma sat {mark : V 4 → cyl} (h : Ready L (k+8) G x)
    (hm : ∃ U, x ∈ U ∧ (W L G mark).Local (k+8) U) :
    x ∈ drum.tube ∧ ∃ B : Gauge.Plate, ∀ᶠ y in 𝓝[drum.tube] x,
      B.Sat drum k (load L G) y := by
  obtain ⟨U, hx, hw, hs⟩ := h.sheet hm
  refine ⟨hs.tube.subset hx, Gauge.liftPlate drum false (W L G mark) 0, ?_⟩
  filter_upwards [hs.tube.mem _ hx] with y hy using Gauge.sat_lift false hs hw hy

lemma launch_mark [Gauge.LiftAPI] {mark : V 4 → cyl} (h : Ready L (k+8) G x)
    (hm : ∃ U, x ∈ U ∧ (W L G mark).Local (k+8) U) (hk : k ≤ ∞) :
    Launch L k G x := by
  obtain ⟨hx, B, hs⟩ := h.sat hm
  exact h.launch hk hx (hs.mono fun _ hy => hy.exact_eq)

end Ready

lemma law_shadowOf [Gauge.PlateAPI] {u : V 4 → Raw} {B : Gauge.Plate}
    (hk : 2 ≤ k) (hx : x ∈ drum.wall)
    (hs : ∀ᶠ y in 𝓝[drum.tube] x, B.Sat drum k u y) :
    Law drum 1 (shadowOf ∘ u) x := by
  let P := B.problem drum
  let v := Gauge.writeState u
  have xt := drum.wall_subset_tube hx
  have h := hs.self_of_nhdsWithin xt
  have hr : P.raw v x = u x := Gauge.raw_writeState h
  have hv := (Gauge.sol_writeState hk xt hs).1
  have law := hv.valid.wallLaw hx
  constructor
  · change Adapted (u x).I
    rw [← hr]
    change Adapted (v x).I
    rw [((traceGap_iff law.time).mp (hv.bc hx)).1]
    exact law.law.adap
  · rw [Lift.slowOne]
    change pull₁ _ (unsplitAt u x 0).E = 0
    rw [h.exact_eq.eqn]
    exact map_zero (TwoForm.pull₁L _)
  · rw [Lift.slowOne]
    have hf : (unsplitAt u x 0).F = 0 := by rw [h.exact_eq.eqn]; rfl
    change curv (u x).A _ - _ = 0 at hf
    change pull₂ _ (curv (u x).A (d₁ (parts (fun y => (u y).A) x))) = _
    rw [sub_eq_zero.mp hf, ← hr]
    refine Problem.wall_insert hx ?_ (hv.bc hx)
    exact ((hs.mono fun _ h => Gauge.valid_problem hk h.valid).filter_mono
      (nhdsWithin_mono _ drum.wall_subset_tube))

lemma Ready.law [Gauge.PlateAPI] [Gauge.SheetAPI] {mark : V 4 → cyl}
    (h : Ready L ∞ G x)
    (hm : ∃ U, x ∈ U ∧ (W L G mark).Local ∞ U) :
    ∀ᶠ y in 𝓝[drum.tube] x, y ∈ drum.wall → Law drum 1 (lamp L G) y := by
  obtain ⟨_, B, hB⟩ := Ready.sat (k := ∞) h hm
  filter_upwards [eventually_eventually_nhdsWithin.mpr hB] with y hy hp
  exact law_shadowOf (by decide) hp hy

lemma Ready.congr [Gauge.LiftAPI] {G' : Rep} (h : Ready L 3 G x) (h' : Ready L 3 G' x)
    (e : G =ᶠ[𝓝 x] G') :
    load L G =ᶠ[𝓝 x] load L G' := by
  obtain ⟨f, _, hf⟩ := Gauge.lift_slots false
  have ht : Gauge.triple G (Z L) 0 =ᶠ[𝓝 x] Gauge.triple G' (Z L) 0 :=
    e.mono fun _ h => Prod.ext h rfl
  filter_upwards [h.eventually, h'.eventually, ht.eventuallyEq_nhds] with y h h' e
  rw [load, load, hf h.liftAt, hf h'.liftAt, Gauge.jetThree_congr e]

lemma Ready.launch_overlay [Gauge.SheetAPI] [Gauge.LiftAPI] (h : Ready L (k+8) G x) (hk : k ≤ ∞)
    (xt : x ∈ drum.tube) {B : Rep} (hb : Ready L 3 B x) (hl : Launch L ∞ B x)
    (he : x ∈ drum.wall → G =ᶠ[𝓝 x] B) (mark : V 4 → cyl) :
    Launch L k G x ∧ (x ∈ drum.wall → load L G =ᶠ[𝓝 x] load L B) := by
  have ee := fun hx => (h.low ((show (3 : ℕ∞ω) ≤ 8 by decide).trans le_add_self)).congr hb (he hx)
  refine ⟨?_, ee⟩
  rcases ((tube_iff L x).mp xt).eq_or_lt with e|p
  · have el := ee ((wall_iff L x).mpr e.symm)
    refine h.launch hk xt ?_
    filter_upwards [hl.exact, el.eventuallyEq_nhds.filter_mono nhdsWithin_le_nhds] with y hy e
    exact hy.congr e
  · exact h.launch_mark (h.interior_mark p
      ((show (2 : ℕ∞ω) ≤ 8 by decide).trans le_add_self)
      (show k+8 ≤ ∞+8 by gcongr) mark) hk

/-! ## Use -/

namespace Launch

variable (h : Launch L k G x)
include h

lemma eventually : ∀ᶠ y in 𝓝[drum.tube] x, Launch L k G y := by
  filter_upwards [self_mem_nhdsWithin,
    (h.cd.eventually_nhds.and h.lifted.eventually_nhds).filter_mono nhdsWithin_le_nhds,
    eventually_eventually_nhdsWithin.mpr h.exact] with y a ⟨b, c⟩ d
  exact ⟨a, b, c, d⟩

lemma cd_gauge : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ k (gauge L G) y :=
  h.cd.mono fun _ hy => contDiffAt_pi.mp hy.snd.fst _

lemma cd_lamp : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ k (lamp L G) y :=
  h.cd.mono fun _ hy => hy.fst.prodMk hy.snd.fst

lemma cd_crew [StateAPI] : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ k (crew L G) y := by
  filter_upwards [h.cd, h.lifted] with y hy hl
  exact (scaleSpin _).contDiff.contDiffAt.comp _
    ((Lift.cd_write hl.1.frame).comp _ hy).snd

lemma raw_crew [StateAPI] :
    (crew L G x).raw (m^2) (gauge L G x) = load L G x :=
  (scale_raw (mul_inv_cancel₀ (pow_ne_zero 2 m_pos.ne')) _ _).trans
    (Lift.read_write (h.exact.self_of_nhdsWithin h.tube) h.lifted.self_of_nhds.1.frame)

/-- In interior the curvature slot can be read from the metric. -/
lemma divided [ConformalAPI] [BridgeAPI] (hk : 3 ≤ k) (hp : 0 < Z L x) :
    (load L G x).d = L.ref.divided G x := by
  have hl := h.lifted.self_of_nhds.1
  have he := h.exact
  rw [nhds_pos L hp] at he

  have hm : (cap (load L G)).g =ᶠ[𝓝 x] G := h.lifted.mono fun _ hy => hy.1.metric
  have ho : (cap (load L G)).Ω x = L.ref.Ω x := hl.scale
  refine (Lift.toDivided (h.cd.self_of_nhds.of_le hk) he (by rw [ho]; exact hp)).trans ?_
  rw [ho, Coord.weyl_congr hm]
  rfl

lemma spin [StateAPI] [ConformalAPI] [BridgeAPI] (hk : 3 ≤ k) (hp : 0 < Z L x) :
    (crew L G x).spin = wave (load L G x).cof ((m^2)⁻¹ • L.ref.divided G x) := by
  have hd := h.lifted.self_of_nhds.1.frame.det
  let s := crew L G x
  let r := s.raw (m^2) (gauge L G x)
  have hr : load L G x = r := h.raw_crew.symm
  rw [← h.divided hk hp, hr]
  rw [hr] at hd
  change s.spin = wave r.cof ((m^2)⁻¹ • lowerR r.cof (m^2 • curvature r.cof s.spin))
  rw [lower_smul, inv_smul_smul₀ (pow_ne_zero 2 m_pos.ne')]
  exact (wave_field hd (by rw [show s.spin 0 = (m^2)⁻¹ • 0 by rfl, smul_zero])).symm

end Launch

end

/-! ## Limits -/

variable [Request] [Design] [Scene] [Sparse] {L : Plan}
variable {t : Hy (V 4)} {z : V 4} {k : ℕ}

abbrev view (L : Plan) [Moment] {E : Type} := @Boost.atTag L.ref E

lemma here (L : Plan) (ht : ExteriorTag t z) : L.last.Here m t z :=
  ⟨one_ne_zero, near_m, .of_forall m_pos, ht.near, ht.pos₀⟩

lemma jet_congr {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : Hy (V 4 → E)} {f₀ g₀ : V 4 → E} (ht : ExteriorTag t z)
    (h : NearJet k (view L f) f₀ t z)
    (he : Ev (f =ᶠ[𝓝 (L.ref.cast t)] g)) (he' : f₀ =ᶠ[𝓝 z] g₀) :
    NearJet k (view L g) g₀ t z := by
  refine h.congr ?_ he'
  filter_upwards [he, ht.source_ref L] with i h s using h.comp_tendsto (Rig.cd_cast _ (k := 1) s.pos).continuousAt

lemma jet_Z (L : Plan) (ht : ExteriorTag t z) :
    NearJet k (view L (Z L)) depth t z := by
  refine ht.jet_depth.congr ?_ .rfl
  filter_upwards [ht.source_ref L] with i s using s.eventually.mono fun _ s => s.D_cast.symm

variable {G : Hy Rep}

lemma ready {r : ℕ∞ω} (ht : ExteriorTag t z)
    (h : Ev (L.ref.Exact r G t))
    (hg : Near (𝓝 (eta 4)) (G (L.ref.cast t))) :
    Ev (Ready L r G (L.ref.cast t)) := by
  have c := hg.ev ((continuous_apply_apply 0 0).continuousAt.eventually (gt_mem_nhds
    (by change eta 4 0 0 < 0; simp [eta])))
  filter_upwards [h, sliced_near h hg, c, ht.source_ref L] with i e s n src
  exact ⟨src.target.pos, e, s, n⟩

open Sweep.Gauge CEFE.Gauge

lemma near_load [LiftAPI] (ht : ExteriorTag t z)
    (h : Ev (Ready L 3 G (L.ref.cast t)))
    (hg : NearJet (k+3) (view L G) (fun _ => eta 4) t z) :
    NearJet k (view L (load L G)) flatRaw t z := by
  let F := triple (fun _ => eta 4) depth 0
  have n : NearJet (k+3) (view L (triple G (Z L) 0)) F t z :=
    hg.prodMk ((jet_Z L ht).prodMk (.fixed ht.near))
  have hr := here L ht
  have jet : NearJet k (view L (jetThree (triple G (Z L) 0))) (L.last.edgeThree F) t z :=
    hr.near_one (hr.near_one (hr.near_one n le_rfl) le_rfl) le_rfl
  obtain ⟨f, hf, e⟩ := lift_slots false
  refine jet_congr (f := f ∘ jetThree (triple G (Z L) 0)) ht (jet.post ((hf _ (sliced_eta 4)).of_le (cast_le_infty k))) ?_ ?_
  · filter_upwards [h] with i h
    filter_upwards [h.eventually] with y hy
    exact (e hy.liftAt).symm
  filter_upwards [near_radius ht.pos₀] with y hy
  let Ω (v : V 4) := depth y + -angle y ⬝ᵥ sp v
  have line : F ∘ L.last.line y =ᶠ[𝓝 0] triple (fun _ => eta 4) Ω 0 := by
    filter_upwards [L.last.line_tags hy] with v h
    exact Prod.ext rfl (Prod.ext (h.2.trans (by rw [L.dD_last, Rig.tx_dot, zero_mul, zero_add]; rfl)) rfl)

  have cd : ContDiffAt ℝ 3 F y :=
    contDiffAt_const.prodMk ((cd_depth hy).prodMk contDiffAt_const)
  have hl : LiftAt 3 (fun _ => eta 4) Ω 0 0 :=
    ⟨contDiffAt_const, contDiffAt_const.add (contDiffAt_const.dotProduct contDiffAt_id.sp),
      contDiffAt_const, .of_forall fun _ => sliced_eta _⟩
  rw [L.last.three_line hy cd line, ← e hl]
  refine (flatLift (depth y) (-angle y) 0).trans ?_
  beta_reduce
  rw [sp_zero, dotProduct_zero, add_zero]
  rfl

/-- Regularity / exactness / convergence for the data. -/
structure Supply (L : Plan) (r : ℕ∞ω) (k : ℕ) (G : Hy Rep) (t : Hy (V 4)) (z : V 4) :
    Prop where
  ready : Ev (Ready L 3 G (L.ref.cast t))
  launch : Ev (Launch L r G (L.ref.cast t))
  load_limit : NearJet k (view L (load L G)) flatRaw t z

def flatLamp (x : V 4) : Shadow := (flatI x, flatA)

omit [Sparse] in
lemma Supply.lamp_limit {r : ℕ∞ω} (hs : Supply L r k G t z) :
    NearJet k (view L (lamp L G)) flatLamp t z :=
  hs.load_limit.fst.prodMk hs.load_limit.snd.fst

omit [Sparse] in
lemma Supply.gauge_limit {r : ℕ∞ω} (hs : Supply L r k G t z) :
    NearJet k (view L (gauge L G)) (fun _ => flatA 0) t z :=
  hs.load_limit.snd.fst.apply 0

variable {B : Hy Rep} [LiftAPI] [SheetAPI]

lemma supply_bg (hB : L.LayerRef B) (ht : ExteriorTag t z) :
    Supply L ∞ k B t z := by
  have m := (hB.shows _ _ ht (k+3)).metric
  have r := ready ht (hB.sound _ _ ht) m.near
  have r₃ := r.mono (fun s => s.low (l := 3) (by decide))
  refine ⟨r₃, ?_, near_load ht r₃ m⟩
  obtain ⟨mark, hm⟩ := hB.dirichlet
  filter_upwards [r, hm _ _ ht] with i h hm
  exact Ready.launch_mark h hm le_rfl

omit [LiftAPI] in
lemma supply_law [PlateAPI] (hB : L.LayerRef B) (ht : ExteriorTag t z) :
    Ev (∀ᶠ y in 𝓝[drum.tube] (L.ref.cast t),
      y ∈ drum.wall → Law drum 1 (lamp L B) y) := by
  have r := ready ht (hB.sound _ _ ht) (hB.shows _ _ ht 0).metric.near
  obtain ⟨mark, hm⟩ := hB.dirichlet
  filter_upwards [r, hm _ _ ht] with i h hm
  exact h.law hm

variable {s : Bool} {n : ℕ} (hB : L.LayerRef B) (hs : L.Prepared s n B G)
include hB hs

lemma supply_sill (hk : k + 8 ≤ n) (ht : ExteriorTag t z) (ht' : Ev (t ∈ L.sill)) :
    Supply L (grade s k) k G t z ∧
    Ev (L.ref.cast t ∈ drum.wall → load L G =ᶠ[𝓝 (L.ref.cast t)] load L B) := by
  have m := (hs.shows _ _ ht.near ht').metric.of_le (show k+3 ≤ n by omega)
  have r := ready ht ((hs.sound.and ht').mono fun h => h.1 _ h.2) m.near
  have hk' : grade s k + 8 ≤ grade s n := by
    cases s
    · change (k:ℕ∞ω) + 8 ≤ n
      exact_mod_cast hk
    · exact le_rfl
  have r₃ := r.mono (fun h => h.low (((show (3 : ℕ∞ω) ≤ 8 by decide).trans le_add_self).trans hk'))
  refine (show Ev _ from ?_) |> fun h =>
    ⟨⟨r₃, (ev_and.mp h).1, near_load ht r₃ m⟩, (ev_and.mp h).2⟩

  obtain ⟨mark, _⟩ := hB.dirichlet
  have b := supply_bg (k := 0) hB ht
  filter_upwards [r, b.ready, b.launch, hs.early, ht', ht.source_ref L] with i h hb l e mem src
  refine (h.low hk').launch_overlay (by cases s; exact cast_le_infty k; exact le_rfl)
    l.tube hb l ?_ mark
  intro hw
  have hd : depth t = 0 := src.D_cast.symm.trans ((wall_iff L _).mp hw)
  refine e _ mem ?_
  have hi := (abs_le.mp mem.2.1).2
  unfold Plan.lateTime at hi
  linarith

variable [StateAPI] [BridgeAPI] [ConformalAPI]

/-- Interior convergence by Weyl readout from the exact metric. -/
lemma crew_pos (lo : 3 ≤ k) (hi : k + 8 ≤ n)
    (ht : ExteriorTag t z) (ht' : Ev (t ∈ L.sill)) (hp : Ev (0 < depth t)) :
    NearJet k (view L (crew L G)) (model L) t z := by
  obtain ⟨a, _⟩ := supply_sill hB hs hi ht ht'
  have cv := ((hs.shows _ _ ht.near ht').curvature hp).of_le (show k ≤ n by omega)
  have cof (y) : (flatRaw y).cof = 1 := cof_flat
  let g (b : Raw × T4 4) : State := ((b.1.I, tail b.1.A), wave b.1.cof b.2)
  let f [UIdx] (x : V 4) := g (load L G x, (m^2)⁻¹ • L.ref.divided G x)
  refine jet_congr (f := f) ht ((a.load_limit.prodMk cv).post
    (g := g) (ContDiffAt.prodMk (by poly_fam) (cd_wave (cd_rawcof contDiffAt_id.fst)
      (show (flatRaw z).cof.det ≠ 0 by rw [cof]; exact det_one) contDiffAt_id.snd))) ?_ ?_
  · filter_upwards [a.launch, ht.source_ref L, hp] with i h src hp
    have p : 0 < Z L (L.ref.cast t) := hp.trans_eq src.D_cast.symm
    have hh := h.eventually
    rw [nhds_pos L p] at hh
    filter_upwards [hh, (continuous_Z L).continuousAt.eventually (lt_mem_nhds p)] with y h hy
    exact Prod.ext rfl (h.spin (by cases s; change 3 ≤ (k : ℕ∞ω);exact_mod_cast lo; exact_mod_cast (by decide : (3:ℕ∞ω) ≤ ∞)) hy).symm
  · exact .of_forall fun y => Prod.ext rfl (show wave (flatRaw y).cof _ = _ by rw [cof];rfl)

lemma crew_limit (lo : 3 ≤ k) (hi : k + 8 ≤ n)
    (ht : ExteriorTag t z) (hz : ∀ᶠ y in 𝓝 z, 0 ≤ depth y → y ∈ L.sill)
    (cd : ContDiffAt ℝ k (model L) z) :
    NearJet k (view L (crew L G)) (model L) t z := by
  have hmem := ht.nonneg.mp (ht.near.ev hz)
  have hcd : Ev (ContDiffAt ℝ k (view L (crew L G)) t) := by
    filter_upwards [(supply_sill hB hs hi ht hmem).1.launch, ht.source_ref L] with i h src
    have hl : (k:ℕ∞ω) ≤ grade s k := by cases s; exact le_rfl;exact cast_le_infty k
    exact (h.cd_crew.self_of_nhds.of_le hl).comp _ (Rig.cd_cast _ src.pos)
  let j [UIdx] := jnorm k (view L (crew L G) - model L)
  have hex : Ev (∃ x, 0 < depth x ∧ dist t x < m ∧ dist (j x) (j t) < m) := by
    filter_upwards [hcd, ht.near.ev (cd.eventually (by simp)), ht.nonneg, ht.pos] with i h g d r
    have hj : ContinuousAt j t := (h.sub g).continuousAt_jnorm
    let p := fun a => label (t 0) a (angle t)
    have hp : Tendsto p (𝓝[>] (depth t)) (𝓝 t) := by
      have c : Continuous p :=
        continuous_const.tx ((continuous_const.add continuous_id).smul continuous_const)
      simpa [p] using (c.tendsto (depth t)).mono_left nhdsWithin_le_nhds

    obtain ⟨a, ha, hb, hc⟩ := ((eventually_mem_nhdsWithin).and
      ((hp.eventually (Metric.ball_mem_nhds _ m_pos)).and
        ((hj.tendsto.comp hp).eventually (Metric.ball_mem_nhds _ m_pos)))).exists
    have da : 0 < a := d.trans_lt ha
    refine ⟨p a, ?_, by rw [dist_comm];exact hb, hc⟩
    simpa [p, depth_label (by positivity : 0 < 1 + a) (rad_angle r)] using da
  obtain ⟨x, hx⟩ := ev_exists.mp hex
  have pos : Ev (0 < depth x) := hx.mono And.left
  have wx : ExteriorTag x z :=
    ⟨ht.near.trans_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg)
        (hx.mono (fun h => h.2.1.le)) near_m.tendsto), pos.mono (fun h => h.le)⟩
  refine NearJet.of_jnorm_sub ht.near hcd cd (Near.trans_dist (x := j x) ?_ ?_)
  · exact (crew_pos hB hs lo hi wx (wx.nonneg.mp (wx.near.ev hz)) pos).jnorm_sub
  · exact squeeze_zero' (.of_forall fun _ => dist_nonneg)
      (hx.mono (fun h => h.2.2.le)) near_m.tendsto

end

/-! ## March: PEC solve through the reflection layer. -/
section
open Ultra.NearJet.Extensions
open scoped RealArith

/-! ## Region -/

lemma tube (L : Plan) (t : V 4) : t ∈ Patch.tube true L.last ↔ 0 ≤ depth t := by
  simp [Patch.tube, L.last_L]

def pit (L : Plan) := {t | 0 ≤ depth t ∧ -1 ≤ L.lateTime t ∧ L.low 24 t}

section
variable {L : Plan} {n : ℕ} (ho : L.Ok n) {z : V 4}
include ho

lemma basin : Patch.Basin true L.last L.chamber where
  ne := one_ne_zero
  compact := ho.compact_chamber
  positive _ h := radius_of_nonneg h.1
  sub := fun _ h => (tube _ _).mpr h.1
  time _ h := by rw [L.last_T];exact h.2.1
  tops t h := by
    have hr := radius_of_nonneg h.1
    refine ⟨{L.tiltTop 16}, finite_singleton _, ?_, ?_⟩
    · simp only [mem_singleton_iff, forall_eq]
      have s := (ho.steep_tiltTop 16 hr).axial hr
      exact ⟨(ho.cd_tiltTop hr).of_le (by decide), s.1, s.2⟩
    exact .of_forall fun y hy ht => by
      rw [L.last_T] at ht
      simp only [mem_singleton_iff, forall_eq, ← Plan.low_iff]
      exact ⟨fun h => h.2.2, fun h => ⟨(tube _ _).mp hy, ht, h⟩⟩

lemma compact : IsCompact (pit L) := by
  refine L.compact_block.of_isClosed_subset ?_ (fun _ h =>
    (ho.last_bounds h.1 h.2.1 h.2.2 (by rarith)).mem)
  simp only [pit, ← and_assoc]
  exact ho.closed_low ((isClosed_le continuous_const continuous_depth).inter
    (isClosed_le continuous_const L.continuous_lateTime)) (fun _ h => radius_of_nonneg h.1)

lemma pit_range (h : z ∈ pit L) : Range L z := by
  have hz := (ho.low_high h.2.2 h.2.1 (show 24+1 ≤ 100 by rarith)).trans (ho.high_gap le_rfl)
  exact ⟨radius_of_nonneg h.1, hz, by rarith [hz, h.1]⟩

lemma near_low {s r : ℝ} (hs : s < r) (hr : 0 < radius z) (h : L.low s z) :
    ∀ᶠ y in 𝓝 z, L.low r y := by
  have hp : L.tiltTop r z < 0 := sub_neg.mpr (lt_of_le_of_lt h (ho.high_lt hs))
  exact ((ho.cd_tiltTop hr).continuousAt.eventually (gt_mem_nhds hp)).mono
    (fun _ h => Plan.low_iff.mpr h.le)

lemma pit_sill (h : z ∈ pit L) (ht : |L.lateTime z| ≤ 1/4) :
    ∀ᶠ y in 𝓝 z, 0 ≤ depth y → y ∈ L.sill := by
  filter_upwards [near_low ho (show 24 < 32 by rarith) (radius_of_nonneg h.1) h.2.2,
    L.continuous_lateTime.abs.continuousAt.eventually (gt_mem_nhds
      (ht.trans_lt (show _ < 1/2 by rarith)))] with y a b c using ⟨c, b.le, a⟩

lemma chamber_pit (h : z ∈ L.chamber) : z ∈ pit L :=
  ⟨h.1, by rarith [h.2.1], ho.low_mono (by rarith) h.2.2⟩

lemma halo {t : Hy (V 4)} (h : Patch.Halo true L.last L.chamber t) :
    Ev (t ∈ pit L) := by
  obtain ⟨z, hz, ht⟩ := h.near
  filter_upwards [h.mem, ht.ev (near_low ho (show 16 < 24 by rarith)
    (radius_of_nonneg hz.1) hz.2.2), ht.ev (L.continuous_lateTime.continuousAt.eventually
      (lt_mem_nhds (show -1 < L.lateTime z by rarith [hz.2.1])))]
    with _ d l s using ⟨(tube _ _).mp d, s.le, l⟩

end

/-! ## Coefficients -/

def blend (a : ℝ) := Real.smoothTransition (32*(1/16-a^2))

lemma cd_blend : ContDiff ℝ ∞ blend :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul
    (contDiff_const.sub (contDiff_id.pow 2)))

lemma blend_off {a : ℝ} (h : 1/4 < |a|) : blend a = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have b := sq_abs a
  have s := pow_le_pow_left₀ (by norm_num) h.le 2
  rarith [s, b]

lemma blend_on : ∀ᶠ a in 𝓝 0, blend a = 1 := by
  have c : Continuous (fun a : ℝ => 32*(1/16-a^2)) := by fun_prop
  filter_upwards [c.continuousAt.eventually (lt_mem_nhds (a := 1) (by norm_num))]
    with _ h using Real.smoothTransition.one_of_one_le h.le

section
variable [Request] [Design] [Moment]

def coeff (L : Plan) (B G : Rep) (x : V 4) :=
  gauge L B x + blend (x 0) • (gauge L G x - gauge L B x)

/-- Auxiliary parameter c; ultimately m^2. -/
def base (L : Plan) (B G : Rep) (c : ℝ) : Problem where
  c := c
  a := coeff L B G
  shadow := lamp L B

def job (L : Plan) (B G : Rep) : Problem := base L B G (m^2)

/-- Trial state. -/
def pilot (L : Plan) := model L ∘ L.ref.tag

variable {L : Plan} {B G : Rep} {x : V 4}

lemma coeff_off (h : 1/4 < |x 0|) : coeff L B G =ᶠ[𝓝 x] gauge L B := by
  filter_upwards [(continuous_apply _).abs.continuousAt.eventually (lt_mem_nhds h)] with y hy
  rw [coeff, blend_off hy, zero_smul, add_zero]

lemma coeff_on (h : x 0 = 0) : coeff L B G =ᶠ[𝓝 x] gauge L G := by
  have c : Tendsto (fun y : V 4 => y 0) (𝓝 x) (𝓝 0) :=
    h ▸ (continuous_apply _).tendsto x
  filter_upwards [c.eventually blend_on] with y hy
  rw [coeff, hy, one_smul, add_sub_cancel]

structure Manifest (L : Plan) (r : ℕ∞ω) (B G : Rep) (x : V 4) : Prop where
  lo : 3 ≤ r
  hi : r ≤ ∞
  bg : Launch L ∞ B x
  law : ∀ᶠ y in 𝓝[drum.tube] x, y ∈ drum.wall → Law drum 1 (lamp L B) y
  collar : 1/4 < |x 0| ∨
    Launch L r G x ∧ (x ∈ drum.wall → load L G =ᶠ[𝓝 x] load L B)

namespace Manifest

variable {r : ℕ∞ω} (h : Manifest L r B G x)
include h

lemma eventually : ∀ᶠ y in 𝓝[drum.tube] x, Manifest L r B G y := by
  have col : ∀ᶠ y in 𝓝[drum.tube] x, 1/4 < |y 0| ∨
      Launch L r G y ∧ (y ∈ drum.wall → load L G =ᶠ[𝓝 y] load L B) := by
    rcases h.collar with a | ⟨l, e⟩
    · exact (((continuous_apply _).abs.continuousAt.eventually (lt_mem_nhds a)).mono
        fun _ => Or.inl).filter_mono nhdsWithin_le_nhds
    have near : ∀ᶠ y in 𝓝 x, y ∈ drum.wall → load L G =ᶠ[𝓝 y] load L B := by
      by_cases w : x ∈ drum.wall
      · exact (e w).eventuallyEq_nhds.mono fun _ he _ => he
      · filter_upwards [drum.isClosed_wall.isOpen_compl.mem_nhds w] with y hy hw using (hy hw).elim
    filter_upwards [l.eventually, near.filter_mono nhdsWithin_le_nhds] with y a b using Or.inr ⟨a, b⟩

  filter_upwards [h.bg.eventually, eventually_eventually_nhdsWithin.mpr h.law, col] with y b l c
  exact ⟨h.lo, h.hi, b, l, c⟩

lemma reg : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ r (coeff L B G) y := by
  rcases h.collar with a | ⟨l, _⟩
  · filter_upwards [h.bg.cd_gauge, (coeff_off (L := L) (B := B) (G := G) a).eventuallyEq_nhds]
      with y c e using (c.of_le h.hi).congr_of_eventuallyEq e
  filter_upwards [h.bg.cd_gauge, l.cd_gauge] with y c d
  have b := c.of_le h.hi
  exact b.add (((cd_blend.of_le h.hi).contDiffAt.comp y cd_zero.contDiffAt).smul (d.sub b))

lemma wall (hw : x ∈ drum.wall) :
    coeff L B G =ᶠ[𝓝 x] gauge L B := by
  rcases h.collar with a | ⟨_, e⟩
  · exact coeff_off a
  filter_upwards [e hw] with y hy
  simp only [coeff, gauge, hy, sub_self, smul_zero, add_zero]

lemma nice (c : ℝ) : (base L B G c).Nice drum x where
  allows := ⟨zero_lt_one, Or.inl rfl⟩
  cd_a := h.reg.self_of_nhds.of_le (le_trans (by decide) h.lo)
  cd_force _ := contDiffAt_const
  cd_shadow _ := h.bg.cd_lamp.self_of_nhds.of_le (by decide)
  smooth_force _ := .of_forall fun _ => contDiffAt_const
  smooth_wall _ := h.bg.cd_lamp
  wallLaw hw :=
    ⟨h.law.self_of_nhdsWithin h.bg.tube hw,
      (h.wall hw).eq_of_nhds.symm, map_zero (tangTrL drum (sp x))⟩

lemma bottom (h0 : x 0 = 0) :
    Launch L r G x ∧ (x ∈ drum.wall → load L G =ᶠ[𝓝 x] load L B) :=
  h.collar.resolve_left (by rw [h0, abs_zero]; norm_num)

lemma smooth_corner [StateAPI] (h0 : x 0 = 0) (hw : x ∈ drum.wall) :
    SmoothNear (coeff L B G) x ∧ SmoothNear (crew L G) x := by
  have he : crew L G =ᶠ[𝓝 x] crew L B := by
    filter_upwards [(h.bottom h0).2 hw] with y e
    simp only [crew, Function.comp_apply, Gauge.writeState, e]
  constructor
  · filter_upwards [h.bg.cd_gauge, (h.wall hw).eventuallyEq_nhds]
      with y c e using c.congr_of_eventuallyEq e
  · filter_upwards [h.bg.cd_crew, he.eventuallyEq_nhds]
      with y c e using c.congr_of_eventuallyEq e

lemma seam [WallDecode] (h0 : x 0 = 0) :
    ∀ᶠ y in 𝓝[drum.tube] x,
      (job L B G).Sol drum (crew L G) y ∧
      (job L B G).Full (crew L G) 1 y ∧
      (job L B G).raw (crew L G) y = load L G y := by
  let P := base L B G 1
  have hb := (continuous_apply 0).abs.continuousAt.eventually
    (gt_mem_nhds (show |x 0| < 1/4 by rw [h0, abs_zero]; norm_num))
  filter_upwards [h.eventually,
    (hb.and (coeff_on (L := L) (B := B) (G := G) h0).eventuallyEq_nhds).filter_mono nhdsWithin_le_nhds]
      with y h ⟨t, e⟩
  obtain ⟨l, w⟩ := h.collar.resolve_left t.not_gt

  obtain ⟨s, g, f⟩ := sol_decode (P := P) l.tube rfl rfl
    (h.eventually.mono fun _ h => (h.nice 1).toValid)
    (l.cd.self_of_nhds.of_le (le_trans (by decide) h.lo)) l.lifted.self_of_nhds.2 l.exact
    (e.symm.filter_mono nhdsWithin_le_nhds)
    (fun hw => (w hw).filter_mono nhdsWithin_le_nhds |>.mono fun q he => by
      rw [he]; exact ⟨rfl, rfl⟩)
    rfl
  have hc : m^2 * (m^2)⁻¹ = P.c := mul_inv_cancel₀ (pow_ne_zero _ m_pos.ne')
  exact ⟨scale_sol hc rfl s, scale_full hc f, (scale_raw hc _ _).trans g⟩

end Manifest

end

/-! ## Retraction -/

def lip (t : V 4) := label (t 0-depth t) 0 (angle t)

variable {L : Plan}

lemma lip_id {t : V 4} (h : depth t = 0) : lip t = t := by
  simpa only [lip, h, sub_zero] using label_depth t

lemma depth_lip {t : V 4} (h : 0 < radius t) : depth (lip t) = 0 :=
  depth_label (by norm_num) (rad_angle h)

lemma angle_lip {t : V 4} (h : 0 < radius t) : angle (lip t) = angle t :=
  angle_label (by norm_num) (rad_angle h)

lemma cd_lip {t : V 4} {k : ℕ∞ω} (h : 0 < radius t) : ContDiffAt ℝ k lip t :=
  (cd_zero.contDiffAt.sub (cd_depth h)).tx ((contDiffAt_const (c := (1:ℝ)+0)).smul (cd_angle h))

/-- Boundary operator with outward angular direction θ. -/
def breach (p : V 3 × Shadow × State) := traceGap Drum.unit p.1 p.2.1 p.2.2

lemma cd_breach (k : ℕ∞ω) : ContDiff ℝ k breach := by
  poly_fam [Drum.normal]
  exact Drum.unit.contDiff_normal.contDiffAt.comp _ contDiffAt_id.fst

lemma breach_zero [BridgeAPI] [StateAPI] {t : V 4} {n : ℕ} (ho : L.Ok n)
    (hn : 2 ≤ n) (h : Range L t) (hd : depth t = 0) :
    breach (angle t, flatLamp t, model L t) = 0 := by
  refine Prod.ext ?_ ?_
  · change tangTrL _ _ (form t - form t) = 0
    rw [sub_self, map_zero]
  · have eq : (flatLamp t).normal = -angle t := rfl
    change oddSpin (flatLamp t).normal _ = 0
    rw [eq, h.parity ho hn hd]

variable [Request] [Design]

section
variable [Moment] {B G : Rep} {t : V 4}

lemma gap_retract (h : L.last.Source m t) :
    (job L B G).gap drum (pilot L) (drum.retract (L.ref.cast t)) =
    breach (angle (lip t), view L (lamp L B) (lip t), view L (pilot L) (lip t)) := by
  have et : L.last.T (lip t) = L.last.T t := by
    rw [L.last_T, L.last_T, Plan.lateTime, Plan.lateTime, depth_lip h.pos,
      lip, label_zero]
    ring
  have er : L.last.R m (lip t) = m⁻¹ := by
    rw [Rig.R, L.last_L, depth_lip h.pos, neg_zero, add_zero]
  have eq : drum.retract (L.last.cast m t) = L.last.cast m (lip t) := by
    rw [drum_eq, Drum.retract, Rig.cast_zero, Drum.project_ball]
    change tx _ (_ • angle _) = _
    rw [h.angle_cast, Rig.cast, et, er, angle_lip h.pos]
  have en : drum.normal (sp (L.last.cast m (lip t))) = Drum.unit.normal (angle (lip t)) := by
    rw [drum_eq, Rig.cast, sp_tx, er]
    change (-_) • _ = (-_) • _
    rw [smul_smul, neg_mul, inv_mul_cancel₀ (inv_ne_zero m_pos.ne'), inv_one]
  change (job L B G).gap drum (pilot L) (drum.retract (L.last.cast m t)) = _
  rw [eq, Problem.gap, traceGap, tangTr, en]
  rfl

end

/-! ## Training each tag in pit -/

variable [Scene]

structure Brief (L : Plan) (s : Bool) (k : ℕ) (B G : Hy Rep)
    (t : Hy (V 4)) (z : V 4) : Prop where
  tag : ExteriorTag t z
  range : Range L z
  high : 3 ≤ k
  manifest : Ev (Manifest L (grade s k) B G (L.ref.cast t))
  pilot_lim : NearJet k (view L (pilot L)) (model L) t z
  coeff_lim : NearJet k (view L (coeff L B G)) (fun _ => flatA 0) t z
  lamp_lim : NearJet k (view L (lamp L B)) flatLamp t z
  crew_lim : Ev (L.last.T t = 0) →
    NearJet k (view L (crew L G)) (model L) t z

variable [Sparse] {n k : ℕ} {s : Bool} {B G : Hy Rep}
variable {t : Hy (V 4)} {z : V 4}

section
variable [Gauge.SheetAPI] [Gauge.LiftAPI] [Gauge.PlateAPI] [StateAPI] [BridgeAPI] [ConformalAPI]

lemma brief (ho : L.Ok n) (hb : L.LayerRef B) (hs : L.Prepared s n B G)
    (lo : 3 ≤ k) (hi : k+8 ≤ n)
    (ht : ExteriorTag t z) (hz : z ∈ pit L) : Brief L s k B G t z := by
  have r := pit_range ho hz
  have cd := r.cd_model ho (show (k:ℕ∞ω)+1 ≤ n by exact_mod_cast (by omega : k+1 ≤ n))
  have p : NearJet k (view L (pilot L)) (model L) t z :=
    (cd.nearJet ht.near).congr ((ht.source_ref L).mono fun s =>
      s.eventually.mono fun _ s => congrArg (model L) s.tag_cast.symm) .rfl

  have low : (3:ℕ∞ω) ≤ grade s k := by
    cases s
    · change 3 ≤ (k:ℕ∞ω)
      exact_mod_cast lo
    · exact (by decide : (3:ℕ∞ω) ≤ ∞)
  have high : grade s k ≤ ∞ := by cases s; exact cast_le_infty k; exact le_rfl
  have b := supply_bg (k := k) hb ht
  have w := supply_law hb ht
  have T : NearJet k L.last.T L.last.T t z :=
    (L.last.cd_T ht.pos₀).nearJet ht.near
  rcases le_or_gt |L.last.T z| (1/4) with near|far
  · rw [L.last_T] at near
    have hn := pit_sill ho hz near
    obtain ⟨j, e⟩ := supply_sill hb hs hi ht (ht.nonneg.mp (ht.near.ev hn))
    refine ⟨ht, r, lo, ?_, p, ?_, b.lamp_limit, fun _ => crew_limit hb hs lo hi ht hn cd⟩
    · filter_upwards [b.launch, w, j.launch, e] with i a w l e
      exact ⟨low, high, a, w, Or.inr ⟨l, e⟩⟩
    have m := T.post (cd_blend.of_le (cast_le_infty k)).contDiffAt
    have u := b.gauge_limit
    refine (u.add (m.smul (j.gauge_limit.sub u))).congr ?_ ?_
    · exact .of_forall (.of_forall fun _ => rfl)
    · exact .of_forall fun _ => by beta_reduce;rw [sub_self, smul_zero, add_zero]
  have off : Ev (1/4 < |L.last.T t|) := T.near.ev
    (continuous_abs.continuousAt.eventually (lt_mem_nhds far))

  refine ⟨ht, r, lo, ?_, p, jet_congr ht b.gauge_limit
    (off.mono fun h => (coeff_off h).symm) .rfl, b.lamp_limit, fun h => ?_⟩
  · filter_upwards [b.launch, w, off] with i a w off
    exact ⟨low, high, a, w, Or.inl off⟩
  · obtain ⟨i, off, h⟩ := Filter.Eventually.exists (off.and h)
    rw [h, abs_zero] at off
    norm_num at off

end

/-! ## Residuals and solve -/

abbrev tiny := fun x : Hy ℝ => x ≺ 1

omit [Request] [Design] [Scene] [Sparse] in
lemma err {f : Hy (V 4 → State)} (h : NearJet k f 0 t z) :
    Patch.Err tiny k f t :=
  ⟨h.cd, near_zero_iff.mp (by simpa using h.jnorm_sub)⟩

lemma near_sq_m : Near (𝓝 0) (m^2) := by simpa using near_m.pow 2

namespace Brief
variable [StateAPI] [BridgeAPI] (ho : L.Ok n) (hn : 2 ≤ n) (h : Brief L s k B G t z)
include ho hn h

lemma gap (hw : Ev (L.ref.cast t ∈ drum.wall)) :
    NearJet k (view L ((job L B G).gap drum (pilot L) ∘ drum.retract)) 0 t z := by
  have d : Ev (depth t = 0) := by
    filter_upwards [hw, h.tag.source_ref L] with i w src
      using src.D_cast.symm.trans ((wall_iff L _).mp w)
  have d₀ : depth z = 0 :=
    h.tag.near.closed (isClosed_eq continuous_depth continuous_const) d
  have m := (cd_lip (k := k) h.tag.pos₀).nearJet h.tag.near

  have b := (h.tag.jet_angle.prodMk (h.lamp_lim.prodMk h.pilot_lim)).post
    (cd_breach _).contDiffAt
  refine (m.andThen (b.congr_point (d.mono fun d => (lip_id d).symm) (lip_id d₀).symm)).congr ?_ ?_
  · filter_upwards [h.tag.source_ref L] with i s
    exact s.eventually.mono fun _ s => (gap_retract s).symm
  · have l : Tendsto lip (𝓝 z) (𝓝 z) := by
      simpa only [lip_id d₀] using ((cd_lip (k := 1) h.tag.pos₀).continuousAt.tendsto)
    filter_upwards [l.eventually (h.range.eventually ho), near_radius h.tag.pos₀] with y r p
    exact breach_zero ho hn r (depth_lip p)

lemma resid :
    NearJet (k-1) ((job L B G).resid (pilot L) ∘ L.last.cast m) 0 t z := by
  have r := here L h.tag
  have hi : k-1+1 ≤ k := Nat.sub_add_cancel (le_trans (by decide) h.high) |>.le
  have jet := (.const near_sq_m h.tag.near : NearJet (k-1) _ _ _ _).prodMk
    ((r.near_one h.coeff_lim hi).prodMk (r.near_one h.pilot_lim hi))
  refine (jet.post (Lift.cd_op (show ((model L z).cof (flatA 0)).det ≠ 0 by
    rw [model_cof];exact det_one))).congr ?_ ?_

  · refine .of_forall (.of_forall fun y =>
      ((Lift.resid_eq (P := job L B G) rfl (pilot L) (L.last.cast m y)).trans ?_).symm)
    exact sub_zero _
  · filter_upwards [h.range.eventually ho] with y hy
    have he : L.last.edgeParts (fun _ => flatA 0) y = 0 := by
      funext i; rw [Rig.edgeParts, Rig.edgeFDeriv_apply, fderiv_const_apply];rfl
    change principal ((model L y).cof (flatA 0)) (L.last.edgeParts (model L) y) +
      lower 0 (flatA 0) (L.last.edgeParts (fun _ => flatA 0) y) (model L y) = 0
    rw [he, model_cof, hy.principal_model ho hn, zero_add]
    exact lower_flat y _

lemma test [WallDecode] :
    Patch.Test L.last s k tiny m drum (job L B G) (pilot L) (crew L G) t where
  nice := h.manifest.mono fun a => a.nice _
  flat := by
    rw [← model_cof L z]
    exact ((h.coeff_lim.prodMk h.pilot_lim).post Lift.cd_cof.contDiffAt).near
  coeff := jet_of_near h.coeff_lim
  bound := jet_of_near h.pilot_lim
  shadow _ := jet_of_near h.lamp_lim
  force _ _ := .zero
  resid := err (h.resid ho hn)
  gap w := err (h.gap ho hn w)
  seam he := (h.manifest.and he).mono fun a => (a.1.seam a.2).mono fun _ => And.left
  seam_err he := err (((h.crew_lim he).sub h.pilot_lim).congr
    (.of_forall .rfl) (.of_forall fun _ => sub_self _))
  corner he hw := by
    filter_upwards [h.manifest, he, hw] with i a e w using a.smooth_corner e w

  fine h' := by
    subst s
    exact h.manifest.mono fun a => a.reg
  fine_seam h' he := by
    subst s
    exact (h.manifest.and he).mono fun a => (a.1.bottom a.2).1.cd_crew

end Brief

section
variable [Moment] {u : V 4 → State} {b g : Rep}

/-- Real equations at a tag and through a relative neighborhood.
Bottom metric and scale recover the inputs there. -/
structure Landing (L : Plan) (r : ℕ∞ω) (B G : Rep) (u : V 4 → State) (t : V 4) :
    Prop where
  source : L.last.Source m t
  tube : L.ref.cast t ∈ drum.tube
  cd : ∀ᶠ y in 𝓝 (L.ref.cast t), ContDiffAt ℝ r ((job L B G).raw u) y
  sol : ∀ᶠ y in 𝓝[drum.tube] (L.ref.cast t), (job L B G).Sol drum u y
  full : ∀ᶠ y in 𝓝[drum.tube] (L.ref.cast t), (job L B G).Full u 1 y
  bg : Launch L ∞ B (L.ref.cast t)
  bottom : L.lateTime t = 0 → ∀ᶠ y in 𝓝[drum.tube] (L.ref.cast t),
    ((job L B G).raw u y).metric = G y ∧ ((job L B G).raw u y).I.Ω = Z L y

omit [Scene] [Sparse] in
lemma land [Propagation] [WallDecode] {r r' : ℕ∞ω} (hr : r ≤ r')
    (dr : Drained drum ((job L b g).lor u) (L.ref.cast '' L.chamber))
    (sol : ∀ t ∈ L.chamber, ∀ᶠ y in 𝓝[drum.tube] (L.ref.cast t), (job L b g).Sol drum u y)
    (cd : ∀ t ∈ L.chamber, ∀ᶠ y in 𝓝 (L.ref.cast t), ContDiffAt ℝ r u y)
    (eqn : ∀ t ∈ L.chamber, L.last.T t = 0 →
      u =ᶠ[𝓝[drum.tube] (L.ref.cast t)] crew L g)
    (man : ∀ t ∈ L.chamber, L.last.Source m t ∧ Manifest L r' b g (L.ref.cast t)) :
    ∀ t ∈ L.chamber, Landing L r b g u t := by
  have hc : (job L b g).c ≠ 0 := pow_ne_zero _ m_pos.ne'
  have full := Propagation.full_from_feet (κ := 1) rfl hc dr.toEmpty
      (fun _ ⟨_, h, e⟩ => e ▸ ((sol _ h).mono fun _ h => ⟨h, rfl⟩)) ?_ (fun _ h => h.elim)
  · intro t ht
    obtain ⟨src, m⟩ := man t ht
    refine ⟨src, m.bg.tube, ?_, sol t ht, full _ ⟨t, ht, rfl⟩, m.bg, ?_⟩
    · filter_upwards [m.reg, cd t ht] with _ a c
      exact Problem.cd_raw c (a.of_le hr)

    intro e
    rw [← L.last_T] at e
    filter_upwards [m.seam e, eqn t ht e, (m.bottom e).1.lifted.filter_mono nhdsWithin_le_nhds]
      with y h ey hl
    have eq : (job L b g).raw u y = load L g y := by
      rw [← h.2.2, Problem.raw, ey]; rfl
    rw [eq]
    exact ⟨hl.1.metric, hl.1.scale⟩
  · rintro x ⟨t, ht, e⟩
    apply (drum.tendsto_tx _ _).eventually
    rw [← e]
    have et : L.last.T t = 0 := congrFun e 0
    filter_upwards [sol t ht, (man t ht).2.seam et,
      eventually_eventually_nhdsWithin.mpr (eqn t ht et), self_mem_nhdsWithin]
      with y s h e hw
    exact h.2.1.congr_rel drum.uniqueDiffOn_tube hw
      (h.1.cd_raw.differentiableAt (by decide)) (s.cd_raw.differentiableAt (by decide))
      (e.mono fun _ => Eq.symm)

end

structure Voyage (L : Plan) (s : Bool) (k : ℕ) (B G : Hy Rep) (u : Hy (V 4 → State)) :
    Prop where
  landing : Ev (∀ t ∈ L.chamber, Landing L (grade s k) B G u t)
  limit (t : Hy (V 4)) (z) (ht : Near (𝓝 z) t) (mem : Ev (t ∈ L.chamber)) :
    Range L z ∧
    NearJet k (view L (job L B G).a) (fun _ => flatA 0) t z ∧
    NearJet k (view L u) (model L) t z

variable [Gauge.SheetAPI] [Gauge.LiftAPI] [Gauge.PlateAPI] [StateAPI] [BridgeAPI]
  [ConformalAPI] [WallDecode]

lemma trial (ho : L.Ok n) (hb : L.LayerRef B) (hs : L.Prepared s n B G)
    (lo : 3 ≤ k) (hi : k+8 ≤ n) :
    Patch.Trial true L.last L.chamber s k tiny m (job L B G) (pilot L) (crew L G) where
  basin := basin ho
  tolerance := .small
  tiny := ⟨.of_forall m_pos, near_m⟩
  speed := .of_forall rfl
  c_bound := bounded_of_near near_sq_m
  tests := by
    refine ⟨pit L, fun _ => halo ho, fun t ht => ?_⟩
    obtain ⟨z, hz, near⟩ := (compact ho).exists_near ht
    exact (brief ho hb hs lo hi ⟨near, ht.mono fun h => h.1⟩ hz).test ho (by omega)

lemma march [Patch.API] [Propagation] (ho : L.Ok n) (hb : L.LayerRef B)
    (hs : L.Prepared s n B G) (hi : price k + 8 ≤ n) :
    ∃ u : Hy (V 4 → State), Voyage L s k B G u := by
  have lo : 3 ≤ price k := by unfold price; omega
  have kp : k ≤ price k := by unfold price;omega
  have tr := trial ho hb hs lo hi
  obtain ⟨u, r⟩ := Patch.API.solve tr
  refine ⟨u, ?_, ?_⟩
  · have man : Ev (∀ t ∈ L.chamber, L.last.Source m t ∧
        Manifest L (grade s (price k)) B G (L.ref.cast t)) := by
      refine ev_forall.mpr fun _ => ev_imp.mpr fun ht => ?_
      obtain ⟨z, hz, near⟩ := ho.compact_chamber.exists_near ht
      have b := brief ho hb hs lo hi ⟨near, ht.mono fun h => h.1⟩ (chamber_pit ho hz)
      exact (b.tag.source_ref L).and b.manifest
    have g : grade s k ≤ grade s (price k) := by
      cases s
      · change (k:ℕ∞ω) ≤ price k
        exact_mod_cast kp
      · exact le_rfl
    filter_upwards [r.drained tr.basin tr.tiny, r.sol, r.cd, r.seam, man] with i d a c e m
    exact land g d a c e m
  · intro t z ht mem
    have b := brief ho hb hs lo hi ⟨ht, mem.mono fun h => h.1⟩
      (chamber_pit ho (ht.closed ho.compact_chamber.isClosed mem))
    refine ⟨b.range, b.coeff_lim.of_le kp, ?_⟩

    obtain ⟨cd, e⟩ := r.error t mem
    have p := b.pilot_lim.of_le kp
    refine p.trans ?_ (near_zero_iff.mpr e)
    filter_upwards [cd, p.cd] with i c d
    rw [← sub_add_cancel (view L u) (view L (pilot L))]
    exact c.add d

end

/-! ## Recover: metric recovery, returning to fixed compactifying factor. -/

section

variable [Request] [Design] [Moment]

lemma Z_depth (L : Plan) : Z L = drum.depth ∘ sp := by rw [funext (Z_eq L), drum_eq]; rfl

def raft (L : Plan) (B G : Rep) (u : V 4 → State) :=
  cap ((job L B G).raw u)

def diff (L : Plan) (u : V 4 → State) (y : V 4) :=
  (u y).I.Ω - Z L y

def ratio (L : Plan) (u : V 4 → State) (y : V 4) :=
  1 + L.ref.divide (diff L u) y

def output (L : Plan) (B G : Rep) (u : V 4 → State) (y : V 4) :=
  (ratio L u y)⁻¹ ^ 2 • (raft L B G u).g y

namespace Landing

variable {L : Plan} {B G : Rep} {u : V 4 → State} {k : ℕ∞ω} {t : V 4}

variable (h : Landing L k B G u t)
include h

lemma site : L.ref.Site t := h.source

lemma wall :
    ∀ᶠ y in 𝓝 (L.ref.cast t), Z L y = 0 →
      diff L u y = 0 ∧ ∀ v w, fderiv ℝ (Z L) y v = 0 → fderiv ℝ (Z L) y w = 0 →
        bil ((raft L B G u).g y) v w = bil (B y) v w := by
  filter_upwards [eventually_nhdsWithin_iff.mp h.sol, h.bg.lifted] with y hs hl e
  have hw := (wall_iff L _).mpr e
  specialize hs (drum.wall_subset_tube hw)
  obtain ⟨hi, ha, _⟩ := (traceGap_iff (hs.valid.wallLaw hw).time).mp (hs.bc hw)
  constructor
  · rw [diff, hi]; exact sub_eq_zero.mpr hl.1.scale
  replace ha := congrArg legsMat (congrArg legs ha)
  rw [legs_pull, legs_pull, legsMat_pull, legsMat_pull] at ha
  let r := (job L B G).raw u y
  change r.cof * _ = (load L B y).cof * _ at ha
  rw [Z_depth]
  intro v w hv hw'
  change bil r.metric _ _ = _
  rw [Drum.fderiv_depth_sp hw] at hv hw'
  rw [← Drum.tang_mulVec_eq hv, ← Drum.tang_mulVec_eq hw',
      ← hl.1.metric]
  simp only [Raw.metric, bil_pull, Matrix.mulVec_mulVec, ha]

lemma vanishes : L.ref.Vanishes (diff L u) t := h.wall.mono fun _ h e => (h e).1

lemma scale : ∀ᶠ y in 𝓝 (L.ref.cast t), 0 < Z L y →
    (raft L B G u).Ω y = Z L y * ratio L u y := by

  filter_upwards [h.site.divide_eq (f := diff L u)] with y hy hp
  rw [ratio, hy hp.ne', mul_add, mul_one, smul_eq_mul]
  change _ = _ + _ * ((Z L y)⁻¹ * _)
  rw [mul_inv_cancel_left₀ hp.ne', diff, add_sub_cancel]; rfl

lemma ratio_cd {j : ℕ∞ω} (hi : j ≤ ∞) (hj : j+1 ≤ k) :
    ∀ᶠ y in 𝓝 (L.ref.cast t), ContDiffAt ℝ j (ratio L u) y := by
  refine (h.site.divide_regular h.vanishes hi ?_).mono fun _ => contDiffAt_const.add
  filter_upwards [h.cd, near_radius h.source.target.pos] with y hc hy
  exact ((cd_rawIΩ hc).of_le hj).sub (cd_Z L hy)

lemma lorentz : ∀ᶠ y in 𝓝 (L.ref.cast t), Lorentz ((raft L B G u).g y) := by
  filter_upwards [((cd_rawcof h.cd.self_of_nhds).continuousAt.matrix_det.eventually_ne
    (h.full.self_of_nhdsWithin h.tube).1.det)] with _ hd using (lorentz_eta 4).pull hd

end Landing

structure Safe (L : Plan) (k j : ℕ∞ω) (B G : Rep) (u : V 4 → State) (t : V 4) :
    Prop extends Landing L k B G u t where
  lo : 3 ≤ j
  order : j+1 ≤ k
  hi : j ≤ ∞
  positive : 0 < ratio L u (L.ref.cast t)

namespace Safe
variable {L : Plan} {B G : Rep} {u : V 4 → State} {k j : ℕ∞ω} {t : V 4}
variable (h : Safe L k j B G u t)
include h

lemma jk : j ≤ k := le_self_add.trans h.order

lemma reg : ∀ᶠ y in 𝓝 (L.ref.cast t), ContDiffAt ℝ j (ratio L u) y :=
  h.ratio_cd h.hi h.order

lemma pos : ∀ᶠ y in 𝓝 (L.ref.cast t), 0 < ratio L u y :=
  h.reg.self_of_nhds.continuousAt.eventually (lt_mem_nhds h.positive)

lemma traces : L.ref.Traces (output L B G u) B t := by
  filter_upwards [h.wall, h.pos] with y w p e
  refine ⟨_, sq_pos_of_pos (inv_pos.mpr p), fun v a hv ha => ?_⟩
  rw [← (w e).2 v a hv ha]
  simp [output, bil, Matrix.smul_mulVec, dotProduct_smul]

lemma same (bot : L.lateTime t = 0) : L.ref.Same (output L B G u) G t := by
  have b := h.bottom bot
  have e : ∀ᶠ y in 𝓝 (L.ref.cast t), y ∈ interior drum.tube → ratio L u y = 1 := by
    filter_upwards [h.scale, eventually_nhdsWithin_iff.mp b] with y s b' hy
    have p : 0 < Z L y := by
      rw [Z_depth]
      rw [drum.interior_tube] at hy
      exact Drum.diff_base.mp hy
    exact mul_left_cancel₀ p.ne' ((s p).symm.trans (by rw [mul_one]; exact (b' (interior_subset hy)).2))

  filter_upwards [eventually_nhdsWithin_iff.mp b, h.reg, e.eventually_nhds] with y b' r e p
  have t := (tube_iff L y).mpr p
  have cl : y ∈ closure (interior drum.tube) := by rw [drum.closure_interior_tube];exact t
  have one : ratio L u y ∈ ({1} : Set ℝ) :=
    isClosed_singleton.mem_of_frequently_of_tendsto ((mem_closure_iff_frequently.mp cl).mp e) r.continuousAt
  rw [output, mem_singleton_iff.mp one, inv_one, one_pow, one_smul]
  exact (b' t).1

variable [BridgeAPI]

lemma interior :
    ∀ᶠ y in 𝓝 (L.ref.cast t), 0 < Z L y →
      Coord.ricci (physical (Z L) (output L B G u)) y =
        (-3 * 1 : ℝ) • physical (Z L) (output L B G u) y ∧
      (raft L B G u).d y = ratio L u y • (Z L y •
        defect 1 (physical (Z L) (output L B G u)) y) := by
  filter_upwards [h.scale.eventually_nhds, h.pos, h.cd,
    eventually_nhdsWithin_iff.mp (eventually_eventually_nhdsWithin.mpr h.full)]
    with y s p cd f hp
  specialize f ((tube_iff L y).mpr hp.le)
  rw [nhds_pos L hp] at f

  let c := raft L B G u
  have he : physical (Z L) (output L B G u) =ᶠ[𝓝 y] physical c.Ω c.g := by

    filter_upwards [s, (continuous_Z L).continuousAt.eventually (lt_mem_nhds hp)] with z e p
    rw [physical, physical, e p, output, mul_inv, mul_pow, smul_smul]
  have d : defect 1 (physical (Z L) (output L B G u)) y = defect 1 (physical c.Ω c.g) y := by
    unfold defect
    rw [Coord.riemann_congr he, he.eq_of_nhds]
  rw [Coord.ricci_congr he, he.eq_of_nhds, d, smul_smul, mul_comm (ratio ..), ←s.self_of_nhds hp]
  exact (recover_vac (cd.of_le (h.lo.trans h.jk)) (f.mono fun _ h => h.1)
    ((mul_pos hp p).trans_eq (s.self_of_nhds hp).symm).ne').symm

lemma sound : Sound (Z L) 1 j (output L B G u) (L.ref.cast t) where
  regular := by
    filter_upwards [h.reg, h.pos, h.cd] with y r p cd
    exact ((r.inv p.ne').pow 2).smul ((cd_rawmetric cd).of_le h.jk)
  lorentz := (h.lorentz.and h.pos).mono fun _ ⟨l, p⟩ =>
    l.smul (sq_pos_of_pos (inv_pos.mpr p))
  ricci := h.interior.mono fun _ e p => (e p).1

lemma divided [ConformalAPI] (hp : 0 < depth t) :
    (fun y => (m^2)⁻¹ • L.ref.divided (output L B G u) y) =ᶠ[𝓝 (L.ref.cast t)]
      fun y => (ratio L u y)⁻¹ • field ((u y).cof ((job L B G).a y)) (u y).spin := by
  have hz : 0 < Z L (L.ref.cast t) := hp.trans_eq h.source.D_cast.symm
  filter_upwards [h.interior, h.sound.eventually, h.pos, near_radius h.source.target.pos,
    (continuous_Z L).continuousAt.eventually (lt_mem_nhds hz)] with y e s p r z
  let a := (u y).cof ((job L B G).a y)
  have d : (raft L B G u).d y = m^2 • field a (u y).spin := lower_smul a _ _
  have de := d.symm.trans (e z).2
  rw [Lift.divided_eq (s.of_le (le_trans (by decide) h.lo)) (cd_Z L r) z] at de
  rw [← inv_smul_smul₀ p.ne' ((m^2)⁻¹ • _), smul_comm (ratio ..), Boost.divided]
  change _ • _ • _ • (Z L y)⁻¹ • _ = _
  rw [← de, inv_smul_smul₀ (pow_ne_zero _ m_pos.ne')]

end Safe
end

variable [Request] [Design] [Scene] [Sparse]
variable {s : Bool} {k n : ℕ} {B G : Hy Rep} {u : Hy (V 4 → State)} {L : Plan}
  {t : Hy (V 4)} {z : V 4}

namespace Voyage

variable (h : Voyage L s (k+1) B G u)
include h

lemma diffJet (ht : ExteriorTag t z) (hm : Ev (t ∈ L.chamber)) :
    NearJet (k+1) (view L (diff L u)) (fun _ => 0) t z := by
  have v := h.limit _ _ ht.near hm
  exact (((v.2.1.prodMk v.2.2).post Lift.cd_scale.contDiffAt).sub (jet_Z L ht)).congr
    (.of_forall .rfl) (.of_forall fun _ => sub_self _)

lemma ratioJet (ht : ExteriorTag t z) (hm : Ev (t ∈ L.chamber)) :
    NearJet k (view L (ratio L u)) (fun _ => 1) t z := by
  have d : NearJet k (Division.quot depth (view L (diff L u))) (fun _ => 0) t z :=
    near_zero_div ht (fun _ _ n i =>
      h.diffJet (ht.reduce n i) ((hm.and i).mono fun a => Plan.cut_mem a.1 a.2))
      ((hm.and h.landing).mono (fun a =>
        let b := a.2 _ (Plan.cut_mem a.1 (left_mem_Icc.mpr zero_le_one))
        b.site.vanishes b.vanishes))
  refine ((NearJet.fixed ht.near).add d).congr ?_ (.of_forall fun _ => add_zero 1)
  filter_upwards [ht.source_ref L] with i src using
    EventuallyEq.rfl.add (Boost.Site.atTag_divide src).symm

lemma safe (lo : 3 ≤ k) (ho : L.Ok n) :
    Ev (∀ t ∈ L.chamber, Safe L (grade s (k+1)) (grade s k) B G u t) := by
  refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
  obtain ⟨z, _, n⟩ := ho.compact_chamber.exists_near ht
  have p := (h.ratioJet ⟨n, ht.mono fun a => a.1⟩ ht).near.ev (lt_mem_nhds zero_lt_one)
  filter_upwards [h.landing, ht, p] with i l a q
  refine ⟨l _ a, ?_, ?_, ?_, q⟩
  · cases s; change 3 ≤ (k:ℕ∞ω);exact_mod_cast lo
    exact (by decide : (3:ℕ∞ω) ≤ ∞)
  · cases s; simp [grade];exact le_rfl
  · cases s;exact cast_le_infty k;exact le_rfl

variable [BridgeAPI] [ConformalAPI]

variable [StateAPI]

lemma shows (lo : 3 ≤ k) (ho : L.Ok n) (hn : 2 ≤ n) (ht : ExteriorTag t z)
    (hm : Ev (t ∈ L.chamber)) :
    L.Shows k (output L B G u) t z L.w.profile := by
  obtain ⟨r, a, v⟩ := h.limit t z ht.near hm
  have j := (h.ratioJet ht hm).inv one_ne_zero
  have c := ((a.prodMk v).post Lift.cd_cof.contDiffAt).of_le (Nat.le_succ _)
  constructor
  · refine ((j.pow 2).smul (c.post (g := pull (eta 4)) ?_)).congr (.of_forall .rfl) ?_
    · poly_fam

    · exact .of_forall fun _ => by beta_reduce; rw [inv_one, one_pow, one_smul, Lift.cof, model_cof, pull_one]

  intro hp
  have sp := v.snd.of_le (Nat.le_succ _)
  refine (j.smul ((c.prodMk sp).post (cd_field contDiffAt_fst contDiffAt_snd))).congr ?_ ?_
  · filter_upwards [h.safe lo ho, hm, hp] with i s a p
    exact ((s t a).divided p).symm.comp_tendsto
      (Boost.Site.cd_cast (n := 1) (s t a).site).continuousAt
  · filter_upwards [r.eventually ho] with y hy
    rw [inv_one, one_smul, Lift.cof, model_cof]
    exact hy.field_mode ho hn

lemma reflected (lo : 3 ≤ k) (ho : L.Ok n) (hn : 2 ≤ n) :
    L.Reflected s k B G (output L B G u) where
  sound := (h.safe lo ho).mono fun a _ t => (a _ t).sound
  shows _ _ ht hm := h.shows lo ho hn ⟨ht, hm.mono fun a => a.1⟩ hm
  bottom := (h.safe lo ho).mono fun a _ t => (a _ t).same
  traces := (h.safe lo ho).mono fun a _ t => (a _ t).traces

end Voyage

public theorem giveReflect [Gauge.SheetAPI] [Gauge.LiftAPI] [Gauge.PlateAPI]
    [StateAPI] [BridgeAPI] [ConformalAPI] [WallDecode] [Patch.API] [Propagation] :
    ReflectAPI where
  run {L s k} hk ho _ _ hb hs := by
    obtain ⟨u, h⟩ := march (k := k+1) ho hb hs (by unfold price; omega)
    exact ⟨_, h.reflected (by omega) ho (by omega)⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Layer.Return.giveReflect

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.Return
