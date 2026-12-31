module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core.Stereo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Rays.CapsRaysGeometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.PastSoftCapsGeoStageDuo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIKitSizeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core.Vertex
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Ray.RootAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Page
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APIMosaic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierEuclidean
import Mathlib.Data.Set.Finite.List

/-!
# Geometry of the core

* Freezing at a nearby vertex. The cone here is the empty cone,
  and the spatial chart coordinates are orthogonal at scale 1/16.
* Matching the physical neighborhood to the torus, for comparison
  via pockets of volume ≲ radius to the dimension.
* Freezing tile weights: model by windows on the torus. Negligible
  error, finite spectrum of size set by the inverse radius.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped Extensions.Matrix Ultra.Auction Ultra.Grow

open Micro Ultra RM Action MeasureTheory
open scoped Real Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

section

/-! ## Metric with empty roots -/

section

open WGeo.Ray Matrix

variable {G : Mat 4 4}

private theorem polarize (A : Mat 4 4) (h : Aᵀ = A) (x y : V 4) :
    (x + y) ⬝ᵥ (A *ᵥ (x + y)) =
      x ⬝ᵥ (A *ᵥ x) + y ⬝ᵥ (A *ᵥ y) + 2 * (x ⬝ᵥ (A *ᵥ y)) := by
  rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, swap_pair h y x]
  ring

private theorem eq_matrix {A B : Mat 4 4} (ha : Aᵀ = A) (hb : Bᵀ = B)
    (h : ∀ x, x ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ (B *ᵥ x)) : A = B := by
  ext i j
  have e := h (Pi.single i 1 + Pi.single j 1)
  rw [polarize A ha, polarize B hb, h, h] at e
  simpa using e

theorem inv_flat (hg : RootReg G) (h : ∀ s ξ, hroot G s ξ = rad ξ) :
    G⁻¹ = (-G⁻¹ 0 0) • ESU.eta⁻¹ := by
  refine eq_matrix hg.inv_symm (by rw [transpose_smul, eta_reg.inv_symm]) ?_
  intro x
  rw [← vecT_space x, smul_mulVec, dotProduct_smul, smul_eq_mul,
    hg.factor _ .pos, eta_reg.factor _ .pos]
  simp only [h, hroot_eta, eta_inv, eta_time]
  ring

theorem metric_flat (hg : RootReg G) (h : ∀ s ξ, hroot G s ξ = rad ξ) :
    ∃ a : ℝ, G = a • ESU.eta := by
  have he := congrArg Inv.inv (inv_flat hg h)
  let : Invertible (-G⁻¹ 0 0) := invertibleOfNonzero (neg_ne_zero.mpr hg.timelike.ne)
  rw [nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg.det_ne), eta_inv,
    inv_smul _ _ (isUnit_iff_ne_zero.mpr eta_reg.det_ne), eta_inv] at he
  exact ⟨_, he⟩

theorem ray_flat (hg : RootReg G) (h : ∀ s ξ, hroot G s ξ = rad ξ)
    (s : Sense) (ξ : V 3) :
    space (rootRay G s ξ) = s.val • dir ξ := by
  have cov : rootCov G s ξ = rootCov ESU.eta s ξ := by
    rw [rootCov, rootCov, h, hroot_eta]
  have vec : rootVec G s ξ = (-G⁻¹ 0 0) • rootVec ESU.eta s ξ := by
    rw [rootVec, rootVec, cov]
    conv => lhs; rw [inv_flat hg h, smul_mulVec]
  rw [← space_rootRay_eta, rootRay_eq, rootRay_eq, vec, Pi.smul_apply, smul_eq_mul,
    smul_smul, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel₀ (neg_ne_zero.mpr hg.timelike.ne),
    mul_one]

end

/-! ## The vertex -/

namespace Cell

/-- Time of a nearby marked event when one exists at the north pole. -/
def epoch (C : Cell) : ℝ :=
  Classical.epsilon fun t => Real.sin t = 0 ∧ dist C.c (t, 1) ≤ 40 * C.R

def vertex (C : Cell) : ESU := (C.epoch, 1)

def head [StagePt] (C : Cell) : Head :=
  ⟨1, bothSolder pump C.vertex, C.chart.sp.freq (C.chart.sp.loc 1)⟩

theorem head_matrix [StagePt] [Period] (C : Cell) :
    C.head.matrix = C.chart.freq (C.chart.focus C.vertex) := by
  rw [Patch.freq, Patch.focus, space_vecT]
  rfl

theorem head_metric [StagePt] (C : Cell) :
    C.head.metric = bothMetric C.vertex := rfl

end Cell

section
open Leak.Rays Years WGeo.Ray

variable [Request] [Design] [Scene]

structure Studio (C : Hy Cell) : Prop extends Arena C where
  mark : Ev (Mark C.vertex)
  near : dist C.c C.vertex ≲ C.R

theorem Valid.studio [Stripe] [Pace] [Timing] [Span] [GoodSpan] {i : HPane} {C : Hy Cell}
    (h : Valid i C) : Studio C := by
  have e : Ev (Real.sin C.epoch = 0 ∧ dist C.c C.vertex ≤ 40 * C.R) := by
    filter_upwards [h.pole, h.visit.place] with _ hp hw
    apply Classical.epsilon_spec (p := fun t => Real.sin t = 0 ∧ dist C.c (t, 1) ≤ 40 * C.R)
    obtain ⟨j, hj⟩ := Stripe.nearest C.c
    rw [ite_eq_left (by exact le_trans (by norm_num) hp)] at hj
    refine ⟨j * π, Real.sin_int_mul_pi _, hj.trans ?_⟩
    calc
      _ ≤ 5 * (8 * C.R) := mul_le_mul_of_nonneg_left hw (by norm_num)
      _ = _ := by ring
  refine ⟨h.arena, e.mono (fun v => ⟨v.1, Or.inl rfl⟩), ?_⟩
  have b : Ev (dist C.c C.vertex ≤ 40 * C.R) := e.mono fun v => v.2
  have n : Ev (0 ≤ dist C.c C.vertex) := .of_forall dist_nonneg
  ugrow [b, n]

variable [Stage]

theorem solder_small [StageDuo] (x : Hy ESU) : ‖bothSolder pump x - 1‖ ≺ 1 := by
  have h : Ev (‖bothSolder pump x - 1‖ ≤ kitSize) :=
    StageDuo.bound.mono fun v => v [] (by decide) x
  ugrow [h, kitSize_small]

open scoped Topology in
theorem metric_reg [StageDuo] (x : Hy ESU) : Ev (RootReg (bothMetric x)) := by
  have lim : Filter.Tendsto (fun (_ : UIdx) => bothSolder pump x) uf (𝓝 1) := by
    rw [_root_.Metric.tendsto_nhds]
    intro ε he
    simp only [dist_eq_norm]
    change Ev (‖bothSolder pump x - 1‖ < ε)
    ugrow [solder_small x, he]
  have lm : Filter.Tendsto (fun (_ : UIdx) => bothMetric x) uf (𝓝 ESU.eta) := by
    have h : Continuous (fun e : Mat 4 4 => eᵀ * ESU.eta * e) := by fun_prop
    simpa only [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
      using! (h.tendsto 1).comp lim
  apply (lm.eventually eta_reg.eventually).mono
  intro _ v
  apply v
  simp [bothMetric, eta_reg.symm, Matrix.mul_assoc]

variable {C : Hy Cell}

theorem Studio.flat [RayShape] (hc : Studio C) :
    Ev (∀ s ξ, hroot C.head.metric s ξ = rad ξ) :=
  (RayShape.align.and hc.mark).mono fun v => v.1.vertex_hroot _ v.2

theorem Studio.round [StageDuo] [RayShape] [VertexAPI] [LocalGeoAPI] (hc : Studio C) :
    Round C.head where
  small := solder_small C.vertex
  spatial := by
    apply Ev.of_forall
    intro _
    have hv : C.chart.sp.valid 1 :=
      (C.chart.sp.valid_of_facing 1 (by rw [show (1 : S3).1 2 = 0 by rfl, mul_zero])).1
    apply VertexAPI.freq_north C.chart.sp
    rw [C.chart.sp.pt_loc hv]
    rfl
  conformal := ((metric_reg C.vertex).and hc.flat).mono fun v => metric_flat v.1 v.2
  root := hc.flat

end

/-! ## Matching points -/

open RM.Page

namespace Cell

def center (C : Cell) : (d : Page) → d.M
  | .space => C.c.2
  | .cyl => C.c

def board (C : Cell) : (d : Page) → d.Chart
  | .space => C.chart.sp
  | .cyl => C.chart

def focus [Period] (C : Cell) (d : Page) : d.M → d.Vec := d.focus (C.board d)
def base [Period] (C : Cell) (d : Page) : d.Vec := C.focus d (C.center d)
def pt (C : Cell) (d : Page) : d.Vec → d.M := d.pt (C.board d)
def half (C : Cell) (d : Page) : d.Vec → ℝ := d.half (C.board d)
def jac [Period] (C : Cell) (d : Page) : ℝ := C.half d (C.base d) ^ 2

end Cell

variable [Request] [Design] [Scene]

/-- Physical neighborhood in patch units. -/
def Here (d : Page) (C : Hy Cell) (r : WithTop ℝ) (x : Hy d.M) : Prop :=
  ∃ t : ℝ, (t : WithTop ℝ) < r ∧ Ev (d.cdist x (C.center d) ≤ t * C.R)

def view : WithTop ℝ := ((0.0003 : ℝ) : WithTop ℝ)

/-- Matched points (physical, torus). -/
structure Match (d : Page) (C : Hy Cell) (r : WithTop ℝ) (x : Hy d.M) (X : Hy d.Vec) :
    Prop where
  here : Here d C r x
  eq : Ev (intoCube X = C.focus d x)

def There (d : Page) (C : Hy Cell) (r : WithTop ℝ) (X : Hy d.Vec) : Prop :=
  ∃ x : Hy d.M, Match d C r x X

variable {d : Page} {C : Hy Cell} {r s : WithTop ℝ}
  {x y : Hy d.M} {X Y : Hy d.Vec}

theorem Match.there (h : Match d C r x X) : There d C r X := ⟨x, h⟩

theorem Here.mono (h : Here d C r x) (hle : r ≤ s) : Here d C s x := by
  obtain ⟨t, ht, hx⟩ := h
  exact ⟨t, ht.trans_le hle, hx⟩

theorem Match.mono (h : Match d C r x X) (hle : r ≤ s) : Match d C s x X :=
  ⟨h.here.mono hle, h.eq⟩

theorem of_zone {z : Hy ESU} (h : Ev (z ∈ C.zone)) : Here .cyl C view z :=
  ⟨0.0002, WithTop.coe_lt_coe.mpr (by norm_num), h⟩

theorem Arena.here_top (hc : Arena C) (h : d.cdist x (C.center d) ≲ C.R) :
    Here d C ⊤ x := by
  obtain ⟨t, -, ht⟩ := h
  refine ⟨t, WithTop.coe_lt_top _, ?_⟩
  filter_upwards [hc.scale.radius, ht] with _ hr ht
  rw [abs_of_pos hr.1] at ht
  exact le_of_abs_le ht

section
variable [LocalGeoAPI]

theorem Here.cost (h : Here d C r x) : d.cdist x (C.center d) ≲ C.R := by
  obtain ⟨t, -, h⟩ := h
  have n : Ev (0 ≤ d.cdist x (C.center d)) := .of_forall (d.cdist_nonneg ..)
  ugrow [h, n]

theorem Here.shift (h : Here d C r x) (hc : Arena C) (hs : d.cdist y x ≺ C.R) :
    Here d C r y := by
  obtain ⟨t, ht, he⟩ := h
  obtain ⟨u, htu, hur⟩ := WithTop.lt_iff_exists_coe_btwn.mp ht
  have hp : 0 < u - t := sub_pos.mpr (WithTop.coe_lt_coe.mp htu)
  have hsm : Ev (d.cdist y x ≤ (u - t) * C.R) := by ugrow [hs, hp, hc.scale.radius]
  refine ⟨u, hur, ?_⟩
  filter_upwards [he, hsm] with _ he hs
  exact ((d.cdist_triangle ..).trans (add_le_add hs he)).trans_eq (by ring)

theorem Here.dist (hx : Here d C r x) (hy : Here d C s y) : d.cdist x y ≲ C.R := by
  have h : Ev (0 ≤ d.cdist x y ∧ d.cdist x y ≤
      d.cdist x (C.center d) + d.cdist y (C.center d)) := by
    refine Ev.of_forall ⟨d.cdist_nonneg .., ?_⟩
    rw [d.cdist_comm y]; exact d.cdist_triangle ..
  ugrow [h, hx.cost, hy.cost]

omit [Request] [Design] [Scene] in
theorem cdist_left [Period] {u v : d.M} (h : d.cdist u v = 0) (z) :
    d.cdist u z = d.cdist v z := by
  linarith [d.cdist_triangle u v z, d.cdist_triangle v u z, d.cdist_comm u v]

omit [Request] [Design] [Scene] in
theorem cdist_right [Period] {u v : d.M} (h : d.cdist u v = 0) (z) :
    d.cdist z u = d.cdist z v := by rw [d.cdist_comm, cdist_left h, d.cdist_comm]

theorem Arena.center (hc : Arena C) (d) : Here d C ⊤ (C.center d) :=
  hc.here_top (by simp only [Page.cdist_self]; ugrow [])

omit [LocalGeoAPI] in
theorem Arena.base (hc : Arena C) (d) :
    Ev (d.valid (C.board d) (C.center d) ∧ ‖C.base d‖ ≤ 0.11) := by
  cases d
  · filter_upwards [hc.chart] with _ h
    refine ⟨h.1, ?_⟩
    have := (space_norm_le _).trans h.2
    rw [Patch.focus, space_vecT] at this
    exact this
  · exact hc.chart

theorem Here.chart (hx : Here d C r x) (hc : Arena C) :
    Ev (d.valid (C.board d) x ∧ ‖C.focus d x‖ ≤ 0.12) := by
  obtain ⟨ε, hε, he⟩ := d.near_pt (a := 0.11) (b := 0.12) (by norm_num) (by norm_num)
  have hn : Ev (d.cdist x (C.center d) ≤ ε) := by ugrow [hx.cost, hε, hc.scale.radius_small]
  filter_upwards [hc.base d, hn] with _ hb hn
  have hh := he (C.board d) (C.base d) hb.2 x (by
    change d.cdist (d.pt _ (d.focus _ _)) _ ≤ _
    rwa [cdist_left (d.pt_focus _ hb.1), d.cdist_comm])
  exact ⟨hh.1, hh.2.le⟩

theorem Here.focus (hx : Here d C r x) (hc : Arena C) :
    Match d C r x (C.focus d x) :=
  ⟨hx, (hx.chart hc).mono fun v => intoCube_eq (v.2.trans_lt (by norm_num))⟩

theorem Match.cube (hx : Match d C r x X) (hc : Arena C) :
    Ev (‖intoCube X‖ ≤ 0.12) := by
  filter_upwards [hx.here.chart hc, hx.eq] with _ h e using e ▸ h.2

structure Paired (d : Page) (C : Hy Cell) (x : Hy d.M) (X : Hy d.Vec) : Prop where
  norm : Ev (‖X‖ ≤ 25/64)
  same : Ev (d.cdist (C.pt d X) x = 0)

theorem paired_pt (C : Hy Cell) (hx : Ev (‖X‖ ≤ 25/64)) :
    Paired d C (C.pt d X) X :=
  ⟨hx, .of_forall (d.cdist_self _)⟩

theorem Here.paired (hx : Here d C r x) (hc : Arena C) :
    Paired d C x (C.focus d x) :=
  ⟨(hx.chart hc).mono fun v => v.2.trans (by norm_num),
   (hx.chart hc).mono fun v => d.pt_focus _ v.1⟩

theorem Match.paired (hx : Match d C r x X) (hc : Arena C) :
    Paired d C x (intoCube X) := by
  refine ⟨(hx.cube hc).mono fun v => v.trans (by norm_num), ?_⟩
  filter_upwards [(hx.here.paired hc).same, hx.eq] with _ h e using e ▸ h

theorem Arena.paired (hc : Arena C) (d) : Paired d C (C.center d) (C.base d) :=
  (hc.center d).paired hc

theorem Paired.rate (hx : Paired d C x X) (hy : Paired d C y Y) :
    d.cdist x y ≐ ‖X - Y‖ := by
  obtain ⟨B, hb, hf⟩ := d.dist_pt
  have le : Ev (0 ≤ d.cdist x y ∧ d.cdist x y ≤ B * ‖X-Y‖ ∧ ‖X-Y‖ ≤ B * d.cdist x y) := by
    filter_upwards [hx.norm, hy.norm, hx.same, hy.same] with _ hx hy ex ey
    rw [← cdist_left ex, ← cdist_right ey]
    exact ⟨d.cdist_nonneg .., hf _ _ _ hx hy⟩
  ugrow [le, hb]

theorem Here.near (hx : Here d C r x) (hc : Arena C) :
    ‖C.focus d x - C.base d‖ ≲ C.R := by
  ugrow [(hx.paired hc).rate (hc.paired d), hx.cost]

theorem Match.near (hx : Match d C r x X) (hc : Arena C) :
    ‖intoCube X - C.base d‖ ≲ C.R := by
  ugrow [(hx.paired hc).rate (hc.paired d), hx.here.cost]

theorem Match.offset {z : Hy ESU} {Z : Hy (V 4)} (hx : Match .cyl C r z Z) (hc : Arena C) :
    ‖C.offset Z‖ ≲ 1 := by
  change ‖C.R⁻¹ • (intoCube Z - C.base .cyl)‖ ≲ 1
  vgrow [hx.near hc]

theorem There.touch (hx : There d C r X) (hc : Arena C) (hs : Touch C X Y) :
    There d C r Y := by
  obtain ⟨x, hx⟩ := hx
  have hm : ‖intoCube Y - intoCube X‖ ≺ C.R := by
    have hd := hs.unwrap hc.scale ((hx.cube hc).mono fun v => v.trans (by norm_num))
    ugrow [hd, pitch_scale]
  have hn : Ev (‖intoCube Y‖ ≤ 25/64) := by
    have lt : Ev (‖intoCube Y - intoCube X‖ ≤ 0.1) := by ugrow [hm, hc.scale.radius_small]
    filter_upwards [hx.cube hc, lt] with _ hx lt
    exact ((norm_le_norm_sub_add ..).trans (add_le_add lt hx)).trans (by norm_num)
  refine ⟨C.pt d (intoCube Y), hx.here.shift hc ?_, hn.mono fun v => (d.focus_pt _ v).symm⟩
  ugrow [(paired_pt C hn).rate (hx.paired hc), hm]

end

/-! ## A larger pocket -/

omit [Request] [Design] [Scene] in
theorem jet_gap {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Hy (E → F)} {A : Hy ℝ} {b : Budget}
    {K : Hy (Set E)} (hv : Ev (Convex ℝ K))
    (hf : ∀ x : Hy E, Ev (x ∈ K) → JetAt b 1 A f x)
    {x y : Hy E} (hx : Ev (x ∈ K)) (hy : Ev (y ∈ K)) :
    ‖f x - f y‖ ≲[b] A * ‖x - y‖ := by
  obtain ⟨D, hD, -, he⟩ := jetAt_uniform b (· ∈ K)
    (fun _ => 1) (fun _ => A) (fun _ => f) id hf
  have h : Ev (‖f x - f y‖ ≤ D * |A| * ‖x - y‖) := by
    filter_upwards [he, hv, hx, hy] with _ he hv hx hy
    exact hv.norm_image_sub_le_of_norm_fderiv_le
      (fun _ hz => (he _ hz).1.differentiableAt (by simp))
      (fun _ hz => (fderiv_le_jnorm le_rfl).trans (he _ hz).2) hy hx
  ugrow [h, hD]

section

open scoped Years.TimePrice RM.BudgetPrice SessionPrice

def stretch [Moment] : ℝ := Real.log m⁻¹

theorem stretch_scale :
    Ev (0 < stretch) ∧ (1 ≺ stretch) ∧ (stretch ≲[faint] 1) := by
  unfold stretch
  exact ⟨BudgetPrice.huge.log.pos, by price [], BudgetPrice.huge.log_subpow⟩

theorem room_time : RoomVol timeVol where
  finite := .of_forall (by intro; infer_instance)
  size := by
    simp only [timeVol, measureReal_restrict_apply_univ, Real.volume_real_Ioc, sub_zero]
    change max (2 * π * Years.Yradius) 0 ≲[coarse] 1
    unfold Years.Yradius
    price []

end

theorem room_space : RoomVol area3 where
  finite := .of_forall (by intro; infer_instance)
  size := Budget.Bound.const _

theorem room_cyl : RoomVol cylVol where
  finite := .of_forall (by intro; infer_instance)
  size := by
    have e : Ev (cylVol.real Set.univ = timeVol.real Set.univ * area3.real Set.univ) := by
      apply Ev.of_forall
      intro
      rw [← measureReal_prod_prod, Set.univ_prod_univ]
      rfl
    ugrow [e, room_time.size, room_space.size]

theorem room_page (d : Page) : RoomVol d.waves.μ := by
  cases d
  · exact room_space
  · exact room_cyl

section

variable [Moment]

def Cell.halo (C : Cell) (d : Page) : Set d.Vec :=
  Metric.closedBall (C.base d) (C.R * stretch)

def Cell.pocket (C : Cell) (d : Page) : Pocket d.M d.Vec where
  left := {x | d.valid (C.board d) x ∧ C.focus d x ∈ C.halo d}
  right := intoCube ⁻¹' C.halo d
  point X := d.waves.wrap (C.pt d (intoCube X))
  weight X := C.half d (intoCube X) ^ 2

end

theorem BasicScale.vol_scale (hc : BasicScale C) (d : Page) : C.R ^ d.dim ≐[coarse] 1 := by
  have h : C.R ≐[coarse] 1 := by ugrow [hc.fast, hc.radius, faint_coarse]
  cases d
  · change C.R ^ 3 ≐[coarse] 1; ugrow [h]
  · change C.R ^ 4 ≐[coarse] 1; ugrow [h]

theorem Arena.halo_volume (hc : Arena C) (d : Page) :
    volume.real (C.halo d) ≲[faint] C.R ^ d.dim := by
  have e : Ev (volume.real (C.halo d) = (2 * (C.R * stretch)) ^ d.dim) := by
    filter_upwards [stretch_scale.1, hc.scale.radius] with _ hs hr
    rw [Measure.real, Cell.halo, Real.volume_pi_closedBall _ (mul_pos hr.1 hs).le,
        ENNReal.toReal_ofReal (by have := hr.1; positivity), Fintype.card_fin]
  aprice [e, stretch_scale, hc.scale.radius]

theorem Arena.halo_small (hc : Arena C) (d : Page) :
    Ev (∀ X ∈ C.halo d, ‖X‖ ≤ 0.12) := by
  have h : Ev (C.R * stretch ≤ 0.01) := by ugrow [stretch_scale, hc.scale.radius_small]
  filter_upwards [hc.base d, h] with _ hx h X hX
  exact ((norm_le_norm_sub_add ..).trans (add_le_add
    ((dist_eq_norm ..).symm.trans_le ((Metric.mem_closedBall.mp hX).trans h)) hx.2)).trans
      (by norm_num)

theorem Arena.mem_halo (hc : Arena C) (h : ‖X - C.base d‖ ≲ C.R) :
    Ev (X ∈ C.halo d) := by
  simp only [Cell.halo, Metric.mem_closedBall, dist_eq_norm]
  ugrow [h, hc.scale.radius, stretch_scale]

theorem halo_rate (h : Ev (X ∈ C.halo d)) :
    ‖X - C.base d‖ ≲[faint] C.R := by
  simp only [Cell.halo, Metric.mem_closedBall, dist_eq_norm] at h
  ugrow [h, stretch_scale]

variable [LocalGeoAPI]

theorem Arena.half_rate (hc : Arena C) (d : Page) : C.half d (C.base d) ≐[faint] 1 := by
  have hx : Ev (‖C.base d‖ ≤ 25/64) := (hc.base d).mono fun v => v.2.trans (by norm_num)
  have hp : Ev (0 < d.half (C.board d) (C.base d)) := .of_forall (d.half_pos ..)
  unfold Cell.half
  ugrow [(d.jet_half (C.board d) faint hx 0).val, (d.jet_half_inv (C.board d) faint hx 0).val, hp]

theorem Arena.jac_rate (hc : Arena C) (d : Page) : C.jac d ≐[faint] 1 := by
  unfold Cell.jac
  ugrow [hc.half_rate d]

theorem Arena.half_echo (hc : Arena C) (h : Ev (X ∈ C.halo d)) :
    Echo 1 (C.half d X) (C.half d (C.base d)) := by
  have cen : Ev (C.base d ∈ C.halo d) := hc.mem_halo (by simp; ugrow [])
  have jets (Z : Hy d.Vec) (hz : Ev (Z ∈ C.halo d)) : JetAt faint 1 1 (C.half d) Z :=
    d.jet_half _ _ (((hc.halo_small d).and hz).mono fun v =>
      (v.1 _ v.2).trans (by norm_num)) 1
  have v : Ev (Convex ℝ (C.halo d)) := by
    apply Ev.of_forall; intro; exact convex_closedBall ..
  have gap := jet_gap v jets h cen
  exact ⟨(jets X h).val, by ugrow [gap, halo_rate h, hc.scale.dust_scale, dust_scale]⟩

theorem Arena.half_pair (hc : Arena C) (hx : Ev (X ∈ C.halo d)) (hy : Ev (Y ∈ C.halo d)) :
    Echo 1 (C.half d X * C.half d Y) (C.jac d) := by
  simp only [Cell.jac, sq]
  exact (hc.half_echo hy).scale (hc.half_echo hx)

/-! ## Pocket comparison -/

variable [BaseAPI]

theorem pocket_pair (hc : Arena C) (hm : Ev (intoCube X ∈ C.halo d))
    (h : Here d C r ((C.pocket d).point X) ∨ There d C r X) :
    Match d C r ((C.pocket d).point X) X := by
  have eq : Ev (intoCube X = C.focus d ((C.pocket d).point X)) := by
    filter_upwards [hc.halo_small d, hm] with _ hs hm
    exact ((Page.Per.wrap d (d.per_focus _) _).trans
      (d.focus_pt _ ((hs _ hm).trans (by norm_num)))).symm
  refine ⟨?_, eq⟩
  rcases h with h|⟨x, hx⟩
  · exact h
  have ez : Ev (d.cdist ((C.pocket d).point X) x = 0) := by
    filter_upwards [(hx.paired hc).same] with _ he
    change d.cdist (d.waves.wrap _) _ = _
    rwa [d.cdist_comm, Page.Per.wrap d (d.per_cdist _), d.cdist_comm]
  exact hx.here.shift hc (by ugrow [ez, hc.scale.radius])

/-- The transfer setup for localization near the cell.
This permits comparison of integrals, via `FitsPocket.integral`,
and L² estimates, via `FitsPocket.lpOn`. -/
theorem Arena.pocket (hc : Arena C) (d : Page) (r : WithTop ℝ) :
    FitsPocket d.waves.μ tvol (C.R ^ d.dim) (C.jac d)
      (Here d C r) (There d C r) (Match d C r) (C.pocket d) := by
  have hm : Ev (MeasurableSet (C.halo d)) := .of_forall measurableSet_closedBall
  have hk : Ev (C.halo d ⊆ Metric.ball 0 (1/2)) :=
    (hc.halo_small d).mono fun v _ hx =>
      mem_ball_zero_iff.mpr ((v _ hx).trans_lt (by norm_num))
  have hs : Ev (∀ Z ∈ C.halo d, ‖Z‖ ≤ 25/64) :=
    (hc.halo_small d).mono fun v _ hz => (v _ hz).trans (by norm_num)
  refine {
    roomLeft := room_page d
    roomRight := room_tvol _
    measurableLeft := hm.mono fun v =>
      (d.isOpen_valid _).measurableSet.inter (d.measurable_focus _ v)
    measurableRight := hm.mono fun v => cube_measurable v
    volume_scale := hc.scale.vol_scale d
    size := ?_
    density := hc.jac_rate d
    includesLeft := fun h =>
      ((h.chart hc).and (hc.mem_halo (h.near hc))).mono fun v => ⟨v.1.1, v.2⟩
    includesRight := fun ⟨_, h⟩ => hc.mem_halo (h.near hc)
    pair := fun hy h => pocket_pair hc hy h
    echo := ?_
    transport := ?_
  }
  · have e : Ev (tvol.real (C.pocket d).right = volume.real (C.halo d)) :=
      (hm.and hk).mono fun v => volume_cube v.1 v.2
    ugrow [e, hc.halo_volume d]
  · intro X hx
    change Echo 1 (C.half d (intoCube X) ^ 2) (C.jac d)
    simp only [sq]
    exact hc.half_pair hx hx
  · intro B _ _ f
    constructor
    · filter_upwards [hm, hk, hs] with _ hm hk hs
      exact (d.integral_pt _ hm hs f).trans (setIntegral_cube hm hk _).symm
    · filter_upwards [hm, hk, hs] with _ hm hk hs
      exact ((d.integrableOn_pt _ hm hs f).trans (integrableOn_cube hm hk _).symm).mp

end

section Tile
variable [Request] [Design] [Scene]

/-! ## Choosing a cutoff -/

/-- If amplitude `a` is negligible whenever size `s` exceeds subpower, then
the same applies already beyond a suitable subpower. -/
theorem pare {I : Type*} [Nonempty I] (s a : Hy (I → ℝ))
    (h : ∀ i : Hy I, 1 ≺[faint] s i → a i ≺[coarse] 1) :
    ∃ K ε : Hy ℝ, Ev (1 ≤ K ∧ 0 < ε ∧ ∀ i, K < s i → |a i| ≤ ε) ∧
      (K ≲[faint] 1) ∧ (ε ≺[coarse] 1) := by
  have hp : Ev (1 < pitch⁻¹) := by ugrow [pitch_scale]
  have hp' : Ev (0 < pitch ∧ pitch ≤ 1) := by ugrow [pitch_scale]
  have fin (n : ℕ) : Ev (∃ K : ℝ, 1 ≤ K ∧ K ^ (n+1) = pitch⁻¹ ∧
      ∀ i, K < s i → |a i| ≤ pitch ^ n) := by
    let K : Hy ℝ := (pitch⁻¹ : ℝ) ^ ((n : ℝ)+1)⁻¹
    have he : Ev (K ^ (n+1) = pitch⁻¹) := by
      filter_upwards [hp] with _ v
      simpa using Real.rpow_inv_natCast_pow (zero_le_one.trans v.le) (Nat.succ_ne_zero n)
    have hb : Ev (1 ≤ K) := hp.mono fun v => Real.one_le_rpow v.le (by positivity)
    refine ev_exists.mpr ⟨K, hb.and (he.and (ev_forall.mpr fun i => ev_imp.mpr fun hi => ?_))⟩
    have hs : 1 ≺[faint] s i := by aprice [hb, hi, he, pitch_scale]
    aprice [h i hs, pitch_scale]
  obtain ⟨n, hn, h⟩ := overspill _ fin
  obtain ⟨K, hK⟩ := ev_exists.mp h
  refine ⟨K, pitch ^ n, ?_, ?_, ?_⟩
  · filter_upwards [hK, hp'] with _ v vp using ⟨v.1, pow_pos vp.1 _, v.2.2⟩
  · by_contra h
    obtain ⟨j, hj⟩ := power_over (B := pitch⁻¹) h (by ugrow [pitch_scale])
    have hb : Ev (0 ≤ K ^ j ∧ K ^ j ≤ pitch⁻¹) := by
      filter_upwards [hK, near_atTop.mp hn j] with _ v hj
      rw [← v.2.1]
      exact ⟨pow_nonneg (zero_le_one.trans v.1) _, pow_le_pow_right₀ v.1 (Nat.le_succ_of_le hj)⟩
    exact hj (by ugrow [hb])
  · apply power_decay (A := pitch⁻¹) (B := 1) (by ugrow [pitch_scale]) (by ugrow [])
    intro j
    rw [show (fun [UIdx] => 1 / pitch⁻¹ ^ j) = (fun [UIdx] => pitch ^ j) by simp]
    have he : Ev (0 ≤ pitch ^ n ∧ pitch ^ n ≤ pitch ^ j) :=
      (hp'.and (near_atTop.mp hn j)).mono fun v =>
        ⟨pow_nonneg v.1.1.le _, pow_le_pow_of_le_one v.1.1.le v.1.2 v.2⟩
    ugrow [he]

omit [Request] [Design] [Scene] in
/-- IBP with jet bounds. -/
theorem decay_ft {n : ℕ} {b : Budget} {k : ℕ} {f : Hy (V n → ℂ)}
    {r A : Hy ℝ} {x : Hy (V n)} (hr : Ev (0 ≤ r))
    (hs : Ev (tsupport f ⊆ Metric.closedBall x r))
    (hf : ∀ y : Hy (V n), JetAt b k A f y)
    (ξ : Hy (V n)) :
    brk ξ ^ k * ‖ft f ξ‖ ≲[b] A * r ^ n := by
  obtain ⟨D, hD, -, he⟩ := jetAt_uniform b (fun _ => True) (fun _ => k)
    (fun _ => A) (fun _ => f) id (fun y _ => hf y)
  have h : Ev (0 ≤ brk ξ ^ k * ‖ft f ξ‖ ∧
      ‖ft f ξ‖ * brk ξ ^ k ≤ (1 + (n : ℝ)) ^ k * (D * |A|) * (2 ^ n * r ^ n)) := by
    filter_upwards [hr, hs, he] with _ hr hs he
    refine ⟨mul_nonneg (pow_nonneg (brk_nonneg _) _) (norm_nonneg _), ?_⟩
    have hc := contDiff_iff_contDiffAt.mpr (fun y => (he y trivial).1)
    simpa only [one_smul, Fintype.card_fin, mul_pow] using
      norm_ft_decay one_pos hr hc hs (fun _ hl y => by
        simpa using (norm_pds_le_jnorm hc.contDiffAt hl).trans (he y trivial).2) ξ (B := D * |A|)
  ugrow [h, hD]

/-! ## Truncating the series -/

section
omit [Request] [Design] [Scene]

private theorem tail {f : V 4 → ℂ} (hc : HasCompactSupport f) (hf : Continuous f)
    (S : Finset (Λ 4)) {ε : ℝ} (he : 0 < ε)
    (h : ∀ j ∉ S, brk (freq j) ^ 5 * ‖ft f (freq j)‖ ≤ ε)
    (X : V 4) :
    ‖periodSum f X - ∑ j ∈ S, ft f (freq j) * osc j X‖ ≤
      ε * ∑' j : Λ 4, sob (-5) j := by
  let a : Arr (Λ 4) := fun j => ft f (freq j)
  have hw : HasSum (fun j : Λ 4 => ε * sob (-5) j) (ε * ∑' j : Λ 4, sob (-5) j) :=
    (summable_sob (by norm_num)).hasSum.mul_left _
  have hb (j : Λ 4) : ‖(a - projOp S a) j‖ ≤ ε * sob (-5) j := by
    rw [Pi.sub_apply, projOp_apply]
    split
    · rw [sub_self, norm_zero]
      exact (mul_pos he ((sob _).pos j)).le
    · rename_i hj
      rw [sub_zero, sob_apply, Real.rpow_neg (brk_nonneg _), ← div_eq_mul_inv,
        Real.rpow_ofNat]
      exact (le_div_iff₀' (pow_pos (brk_pos _) _)).mpr (h _ hj)
  have ht := hw.summable.of_norm_bounded hb
  have hp : Summable (projOp S a) :=
    (hasSum_sum_of_ne_finset_zero (s := S) (fun j hj => by simp [projOp_apply, hj])).summable
  have hs : Summable a := by simpa only [Pi.sub_apply, sub_add_cancel] using ht.add hp
  have hp' : ∑ j ∈ S, ft f (freq j) * osc j X = synth (projOp S a) X := by
    rw [synth_proj]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm ..)
  rw [← synth_ft_period hc hf hs, hp', ← Pi.sub_apply, ← map_sub]
  refine (hasSum_synth ht X).norm_le_of_bounded hw fun j => ?_
  rw [norm_mul, norm_osc, one_mul]
  exact hb j

end

omit [Request] [Design] [Scene] in
theorem budget_card {I : Type*} [Nonempty I] {b : Budget}
    {s : Hy (Finset I)} {f : Hy (I → ℝ)} {A : Hy ℝ}
    (h : ∀ i : Hy I, Ev (i ∈ s) → f i ≲[b] A) :
    ∑ i ∈ s, f i ≲[b] s.card * A := by
  obtain ⟨D, hD, -, he⟩ := b.uniform (· ∈ s) f (fun _ => A) h
  refine b.of_at hD (he.mono fun v => ?_)
  rw [abs_mul, Nat.abs_cast, mul_left_comm,
    ← nsmul_eq_mul, ← Finset.sum_const]
  exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum v)

variable {C : Hy Cell}

theorem truncate {f : Hy Shade} (hc : BasicScale C)
    (hf : Ev (HasCompactSupport f ∧ Continuous f))
    (decay : ∀ (k : ℕ) (ξ : Hy (V 4)),
      (C.R * brk ξ) ^ k * ‖ft f ξ‖ ≲[faint] C.R ^ 4) :
    ∃ w : Hy Shade, Window C w ∧
      ∀ X : Hy (V 4), ‖periodSum f X - w X‖ ≺[coarse] 1 := by
  have low (ξ : Hy (V 4)) : ‖ft f ξ‖ ≲[faint] C.R ^ 4 := by
    simpa using decay 0 ξ
  have save (ξ : Hy (V 4)) (hs : 1 ≺[faint] C.R * ‖ξ‖) :
      brk ξ ^ 5 * ‖ft f ξ‖ ≺[coarse] 1 := by
    have hb : Ev (‖ξ‖ ≤ brk ξ) := .of_forall (norm_le_brk _)
    apply power_decay (A := C.R * brk ξ) (B := C.R⁻¹) (by ugrow [hb, hs])
      (by ugrow [hc.fast, faint_coarse])
    intro n
    have h := decay (n+5) ξ
    simp only [pow_add] at h
    have hn : Ev (0 < (C.R * brk ξ) ^ n) :=
      hc.radius.mono fun v => pow_pos (mul_pos v.1 (brk_pos _)) _
    ugrow [h, hn, hc.radius]
  obtain ⟨K, ε, he, hk, hs⟩ :=
    pare (fun ξ : V 4 => C.R * ‖ξ‖) (fun ξ => brk ξ ^ 5 * ‖ft f ξ‖) save
  let s : Hy (Finset (Λ 4)) := freqBall 4 (K / C.R)
  have freq_mem : Ev (∀ j, j ∈ s ↔ C.R * ‖freq j‖ ≤ K) := by
    filter_upwards [hc.radius] with _ v j
    exact mem_freqBall.trans (le_div_iff₀' v.1)
  refine ⟨fun X => ∑ j ∈ s, ft f (freq j) * osc j X,
    ⟨s, fun j => ft f (freq j), .of_forall (fun _ => rfl), ?_, ?_⟩, ?_⟩
  · apply (budget_card (A := C.R ^ 4) (b := faint) (fun j _ => low (freq j))).trans
    have hb : Ev ((s.card : ℝ) ≤ (2 * (K / C.R)) ^ 4) :=
      (he.and hc.radius).mono fun v =>
        card_freqBall_le' ((one_le_div v.2.1).mpr (v.2.2.trans v.1.1))
    have hn : Ev (0 ≤ (s.card : ℝ)) := .of_forall (Nat.cast_nonneg _)
    ugrow [hk, hb, hc.radius, hn]
  · intro j hj
    have hb := (freq_mem.and hj).mono fun v => (v.1 j).mp v.2
    ugrow [hb, hk, hc.radius]
  · intro X
    have hb : Ev (‖periodSum f X - ∑ j ∈ s, ft f (freq j) * osc j X‖ ≤
        ε * ∑' j : Λ 4, sob (-5) j) := by
      filter_upwards [hf, he, freq_mem] with _ vf v vm
      exact tail vf.1 vf.2 s v.2.1 (fun j hj => le_of_abs_le
        (v.2.2 _ (lt_of_not_ge (mt (vm j).mpr hj)))) X
    ugrow [hb, hs]

/-! ## Local cutoffs -/

section

omit [Request] [Design] [Scene]
variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def mask (f : V n → E) (X : V n) : E := meshCap X • f X

variable [LocalGeoAPI]

theorem mask_ne {f : V n → E} {X : V n} (h : mask f X ≠ 0) :
    ‖X‖ < 1/4 ∧ f X ≠ 0 := by
  constructor
  · by_contra! hx
    exact h (by rw [mask, meshCap_eq_zero hx, zero_smul])
  · exact fun he => h (by rw [mask, he, smul_zero])

theorem mask_eq (f : V n → E) {X : V n} (hx : ‖X‖ ≤ 1/6) : mask f X = f X := by
  rw [mask, meshCap_eq_one hx, one_smul]

theorem mask_period (f : V n → E) (X : V n) :
    periodSum (mask f) X = mask f (intoCube X) := by
  rw [← cube_per (tper_periodSum _) X]
  exact periodSum_eq_of_small (fun _ h => (mask_ne h).1.le)
    ((norm_intoCube X).trans_lt (by norm_num))

theorem mask_jet {f : Hy (V n → E)} {X : Hy (V n)} {b : Budget} {k : ℕ} {A : Hy ℝ}
    (hf : Ev (‖X‖ ≤ 1/4) → JetAt b k A f X) :
    JetAt b k A (mask f) X := by
  by_cases hx : Ev (‖X‖ ≤ 1/4)
  · simpa only [one_mul] using! ((bump_meshCap b).jet X k).smul (hf hx) (.const _)
  · apply JetAt.zero.congr ((ev_not.mpr hx).mono ?_)
    intro _ v
    filter_upwards [continuous_norm.continuousAt.eventually
      (lt_mem_nhds (lt_of_not_ge v))] with y hy
    exact not_ne_iff.mp (fun h => (mask_ne h).1.not_ge (le_of_lt hy))

omit [LocalGeoAPI] in
theorem fixed_list {I : Type*} [Finite I] {w : Hy (List I)} {k : ℕ}
    (h : Ev (w.length ≤ k)) : ∃ l : List I, Ev (w = l) :=
  std_zero_iff.mp (.of_mem_finite (.const _)
    (.of_forall (List.finite_length_le I k)) h)

open scoped ContDiff

theorem patch_jet {s : Hy Patch} {X : Hy (V 4)} {f : Hy (ESU → E)}
    {k : ℕ} {b : Budget} {A : Hy ℝ} (hx : Ev (‖X‖ ≤ 25/64))
    (hf : Ev (CmAt ESU k f (s.pt X)))
    (hb : ∀ w : List (Fin 4), w.length ≤ k → ‖Ederivs w f (s.pt X)‖ ≲[b] A) :
    JetAt b k A (fun Y => f (s.pt Y)) X := by
  have hb' (w : Hy (List (Fin 4))) (hw : Ev (w.length ≤ k)) :
      ‖Ederivs w f (s.pt X)‖ ≲[b] A := by
    obtain ⟨l, hl⟩ := fixed_list hw
    have gl : l.length ≤ k := ev_const.mp ((hw.and hl).mono fun v => v.2 ▸ v.1)
    have ee : Ev (‖Ederivs w f (s.pt X)‖ = ‖Ederivs l f (s.pt X)‖) := by
      filter_upwards [hl] with _ h using (by rw [h])
    ugrow [ee, hb l gl]
  obtain ⟨D, hD, -, he⟩ := b.uniform (fun w : List (Fin 4) => w.length ≤ k)
    (fun w => ‖Ederivs w f (s.pt X)‖) (fun _ => A) hb'
  obtain ⟨B, hB⟩ := Patch.jnorm_pt (E := E) k
  have hd : D ≲[b] 1 := b.bound_one.mpr hD
  apply JetAt.of_bound (B := B * (D * |A|)) (by ugrow [hd])
  filter_upwards [hx, hf, he] with _ hx hf he
  refine ⟨(s.cmAt_pt (n := k) (WithTop.coe_le_coe.mpr le_top)).mp hf, (hB s X hx _ hf).1 _ ?_⟩
  exact fun l h => le_of_abs_le (he l h)

end

/-! ## Tile bumps -/

open Years
open scoped ContDiff

def shadow [Horizon] (C : Cell) (e : Event) : Shade :=
  mask fun X => (e.tile.weight (C.chart.pt X) : ℂ)

variable [Pace] [Mosaic] [MosaicOK] {e : Hy Event}

namespace Home

theorem mosaic (he : Home C e) : Ev (e.tile.Shape e.k ∧ Cm ESU ∞ e.tile.bump) := by
  filter_upwards [MosaicOK.shape, he.k, he.tile] with _ h hk ht using h _ hk _ ht

theorem shape (he : Home C e) : Ev (e.tile.Shape e.k) :=
  he.mosaic.mono fun v => v.1

theorem limits (he : Home C e) : Ev (0 < e.tile.R ∧ e.tile.R ≤ 1) :=
  he.shape.mono fun v => ⟨v.pos, v.hi⟩

theorem radius (he : Home C e) : e.tile.R ≐[faint] C.R := by
  ugrow [he.limits, he.small, he.large]

theorem bump_deriv (he : Home C e) (k : ℕ) (w : List (Fin 4)) (hw : w.length ≤ k)
    (x : Hy ESU) :
    ‖Ederivs w e.tile.bump x‖ ≲[faint] (C.R⁻¹)^k := by
  have hb := MosaicOK.bump he.k he.tile w x
  simp only [Real.norm_eq_abs]
  aprice [hb, he.limits, he.radius, hw]

variable [Span]

theorem per (he : Home C e) : Ev (Per e.tile.weight) :=
  he.shape.mono fun v p => congrArg (fun a => e.tile.factor tT * a) (v.bump_per p)

theorem continuous (he : Home C e) : Ev (Continuous e.tile.weight) :=
  he.mosaic.mono fun v => continuous_const.mul v.2.continuous

theorem weight (he : Home C e) (x : Hy ESU) : e.tile.weight x ≲ 1 := by
  unfold Tile.weight
  have hb : Ev ((0 ≤ e.tile.factor tT ∧ e.tile.factor tT ≤ 1) ∧
      (0 ≤ e.tile.bump x ∧ e.tile.bump x ≤ 1)) :=
    he.shape.mono fun v => ⟨v.factor_bounds tT, v.bump_bounds x⟩
  ugrow [hb]

variable [LocalGeoAPI]

theorem supp (he : Home C e) :
    Ev (∀ x, e.tile.weight x ≠ 0 → cdist x C.c ≤ 0.000052 * C.R) := by
  filter_upwards [he.shape, he.near, he.small] with _ v vn vs x hx
  have h := v.supp x (right_ne_zero_of_mul hx)
  linarith only [h, cdist_triangle x e.tile.center C.c, vn, vs]

theorem shadow_jet (he : Home C e) (k : ℕ) (X : Hy (V 4)) :
    JetAt faint k (C.R⁻¹ ^ k) (shadow C e) X := by
  apply mask_jet
  intro hx
  have hb : JetAt faint k (C.R⁻¹ ^ k) (fun Y => e.tile.bump (C.chart.pt Y)) X :=
    patch_jet (hx.mono fun v => v.trans (by norm_num))
      (he.mosaic.mono fun h => h.2.cmAt.of_le (WithTop.coe_le_coe.mpr le_top))
      (fun w hw => he.bump_deriv k w hw _)
  have hf : e.tile.factor tT ≲[faint] 1 := by
    ugrow [show Ev (0 ≤ e.tile.factor tT ∧ e.tile.factor tT ≤ 1)
      from he.shape.mono fun v => v.factor_bounds tT]
  simpa only [one_mul] using! (hb.const_smul hf).map Complex.ofRealCLM

end Home

def booth : WithTop ℝ := ((0.0001 : ℝ) : WithTop ℝ)

omit [Request] [Design] [Scene] [Pace] [Mosaic] [MosaicOK] in
theorem booth_le_view : booth ≤ view := WithTop.coe_le_coe.mpr (by norm_num)

variable [Span] [LocalGeoAPI]

theorem Home.here (he : Home C e) {x : Hy ESU} (hne : Ev (e.tile.weight x ≠ 0)) :
    Here .cyl C booth x :=
  ⟨0.000052, WithTop.coe_lt_coe.mpr (by norm_num),
   (he.supp.and hne).mono fun v => v.1 _ v.2⟩

theorem Home.shadow_support (he : Home C e) (hc : Arena C)
    {X : Hy (V 4)} (hne : Ev (shadow C e X ≠ 0)) :
    Here .cyl C booth (C.pt .cyl X) ∧ Ev (X ∈ C.halo .cyl) := by
  have h : Ev (‖X‖ ≤ 25/64 ∧ e.tile.weight (C.pt .cyl X) ≠ 0) := by
    filter_upwards [hne] with _ h
    obtain ⟨v, hn⟩ := mask_ne h
    exact ⟨v.le.trans (by norm_num), Complex.ofReal_ne_zero.mp hn⟩
  have hx := he.here (h.mono fun v => v.2)
  refine ⟨hx, hc.mem_halo ?_⟩
  ugrow [(paired_pt C (h.mono fun v => v.1)).rate (hc.paired .cyl), hx.cost]

theorem Home.window (he : Home C e) (hc : Arena C) :
    ∃ w : Hy Shade, Window C w ∧
      ∀ X : Hy (V 4), ‖shadow C e (intoCube X) - w X‖ ≺[coarse] 1 := by
  have hs : Ev (tsupport (shadow C e) ⊆ C.halo .cyl) := by
    have h : Ev (∀ X, shadow C e X ≠ 0 → X ∈ C.halo .cyl) :=
      ev_forall.mpr fun _ => ev_imp.mpr fun hx => (he.shadow_support hc hx).2
    exact h.mono fun v => closure_minimal v Metric.isClosed_closedBall
  simp only [shadow, ← mask_period]
  apply truncate hc.scale
  · apply ev_and.mpr
    refine ⟨hs.mono fun h => (isCompact_closedBall ..).of_isClosed_subset
      (isClosed_tsupport _) h, ?_⟩
    simp only [continuous_iff_continuousAt]
    exact ev_forall.mpr fun X => (he.shadow_jet 0 X).cd.mono fun v => v.continuousAt
  · intro k ξ
    have hr := hc.scale.radius
    have h := decay_ft (by ugrow [hr, stretch_scale]) hs (he.shadow_jet k) ξ
    change (C.R * brk ξ) ^ k * ‖ft (shadow C e) ξ‖ ≲[faint] _
    simp only [mul_pow]
    simp only [inv_pow] at h
    ugrow [h, stretch_scale]

/-- Model of a home tile. We match the weight near the cell; both weights
are localized still closer. -/
structure WindowModel (C : Hy Cell) (e : Hy Event) (w : Hy Shade) : Prop
    extends Home C e where
  window : Window C w
  stereo (x : Hy ESU) (X : Hy (V 4)) :
    Stereo 1 (Match .cyl C view x X)
      (Here .cyl C booth x) (There .cyl C booth X)
      (Complex.ofReal (e.tile.weight x)) (w X)

theorem Home.model [BaseAPI] (he : Home C e) (hc : Arena C) :
    ∃ w : Hy Shade, WindowModel C e w := by
  obtain ⟨w, hw, h⟩ := he.window hc
  refine ⟨w, he, hw, ?_⟩
  intro x X
  have hx : ‖(e.tile.weight x : ℂ)‖ ≲ 1 := by
    simp only [Complex.norm_real]
    ugrow [he.weight x]
  refine ⟨⟨by ugrow [hx], fun hn => ?_⟩, ⟨by ugrow [hw.bound X, faint_coarse], fun hn => ?_⟩,
    fun hm => ⟨by ugrow [hx], ?_⟩⟩
  · have hz : Ev (e.tile.weight x = 0) := by
      by_contra h; exact hn (he.here (ev_not.mpr h))
    simp only [Complex.norm_real]
    ugrow [hz]
  · have hz : Ev (shadow C e (intoCube X) = 0) := by
      by_contra h
      obtain ⟨hy, hY⟩ := he.shadow_support hc (ev_not.mpr h)
      exact hn ⟨_, hy, ((hc.halo_small _).and hY).mono fun v =>
        (Page.focus_pt _ _ ((v.1 _ v.2).trans (by norm_num))).symm⟩
    vgrow! [hz, h X]
  · have eq : Ev ((e.tile.weight x : ℂ) - w X = shadow C e (intoCube X) - w X) := by
      filter_upwards [hm.cube hc, (hm.paired hc).same, he.per] with _ hb hm he
      have same : e.tile.weight (C.chart.pt (intoCube X)) = e.tile.weight x :=
        Page.Per.eq_of_cdist .cyl he hm
      rw [shadow, mask_eq _ (hb.trans (by norm_num)), same]
    vgrow [eq, h X, dust_scale]

omit [LocalGeoAPI] in
theorem WindowModel.source {w : Hy Shade} (hm : WindowModel C e w) (hk : High C e.k) :
    Source C e w where
  k := hk
  pos := hm.limits.mono fun v => v.1
  radius := hm.radius
  window := hm.window

end Tile

/-! ## Time coordinates -/

namespace Cell

variable [Period] (C : Cell)

def tick (t : ℝ) := (t - C.c.1) / 8 + C.base .cyl 0

def stamp (T : ℝ) := C.c.1 + 8 * (T - C.base .cyl 0)

/-- Unwrap a time to the copy near the center. -/
def unwind (t : ℝ) := C.c.1 + fold (t - C.c.1)

theorem tick_stamp (T) : C.tick (C.stamp T) = T := by unfold tick stamp; ring

theorem stamp_tick (t) : C.stamp (C.tick t) = t := by unfold stamp tick; ring

theorem tick_measure : MeasurePreserving C.tick volume ((8 : ENNReal) • volume) := by
  let D := 8 * C.base .cyl 0 - C.c.1
  have h : MeasurePreserving (fun x : ℝ => x * 8⁻¹) volume ((8 : ENNReal) • volume) :=
    ⟨by fun_prop, by rw [Real.map_volume_mul_right (by norm_num)]; norm_num⟩
  rw [show C.tick = (fun x => x * (8 : ℝ)⁻¹) ∘ (fun x => x + D) by
    funext x; unfold tick D Function.comp; ring]
  exact h.comp (measurePreserving_add_right volume D)

theorem stamp_measure : MeasurePreserving C.stamp volume ((8 : ENNReal)⁻¹ • volume) := by
  refine ⟨by unfold stamp; fun_prop, ?_⟩
  let D := C.c.1 / 8 - C.base .cyl 0
  rw [show C.stamp = (fun x => (8 : ℝ) * x) ∘ (fun x => x + D) by
    funext x; unfold stamp D Function.comp; ring,
    ← Measure.map_map (by fun_prop) (by fun_prop)]
  rw [(measurePreserving_add_right volume D).map_eq, Real.map_volume_mul_left (by norm_num)]
  rw [abs_of_pos (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num

theorem unwind_abs (t) : |C.unwind t - C.c.1| = arc t C.c.1 := by
  rw [unwind, add_sub_cancel_left]; rfl

theorem unwind_eq {t} (ht : |t - C.c.1| < Period.len / 2) : C.unwind t = t := by
  rw [unwind, fold_self ht, add_sub_cancel]

theorem unwind_shift (t) : ∃ n : ℤ, C.unwind t = t + n • Period.len := by
  obtain ⟨n, h⟩ := exists_fold (t - C.c.1)
  exact ⟨n, by rw [unwind, h, ← add_assoc, add_sub_cancel]⟩

theorem per_unwind {E : Type*} {f : ESU → E} (hf : Per f) (t y) :
    f (C.unwind t, y) = f (t, y) := by
  obtain ⟨n, h⟩ := C.unwind_shift t
  have h' : Function.Periodic (fun t => f (t,y)) Period.len := fun t => hf (t, y)
  rw [h]
  exact h'.zsmul n t

theorem base_time : C.base .cyl 0 = fold (C.c.1 - C.chart.t)/8 := rfl

theorem pt_shift (T) :
    ∃ n : ℤ, C.chart.t + 8 * T = C.stamp T + n • Period.len := by
  obtain ⟨n, h⟩ := exists_fold (C.c.1 - C.chart.t)
  exact ⟨n, by rw [stamp, C.base_time, h]; ring⟩

theorem time_focus {t} (h : |C.tick t| < Period.len / 16) y :
    C.focus .cyl (t,y) = vecT (C.tick t) (C.focus .space y) := by
  change vecT (fold (t - C.chart.t) / 8) (C.focus .space y) = _
  obtain ⟨n, hn⟩ := C.pt_shift (C.tick t)
  rw [stamp_tick] at hn
  have hh : |8 * C.tick t| < Period.len / 2 := by rw [abs_mul, abs_of_pos (by norm_num)]; linarith
  rw [← fold_add_zsmul (t - C.chart.t) n, sub_add_eq_add_sub, ← hn, add_sub_cancel_left,
    fold_self hh]
  congr 1; ring

end Cell

theorem cube_vecT {t : ℝ} (ht : |t| < 1/2) (X : V 3) :
    intoCube (vecT t X) = vecT t (intoCube X) := by
  funext i
  fin_cases i
  · exact (toIcoMod_eq_self _).mpr
      ⟨(abs_lt.mp ht).1.le, (abs_lt.mp ht).2.trans_eq (by norm_num)⟩
  all_goals rfl

variable {C : Hy Cell} {x : Hy S3} {X : Hy (V 3)} {t : Hy ℝ} {r : WithTop ℝ}

/-- Unwrapped-time neighborhood. -/
def Now (C : Hy Cell) (r : WithTop ℝ) (t : Hy ℝ) : Prop :=
  ∃ a : ℝ, (a : WithTop ℝ) < r ∧ Ev (|t - C.c.1| ≤ a * C.R)

theorem Now.cost (ht : Now C r t) : |t - C.c.1| ≲ C.R := by
  obtain ⟨_, _, h⟩ := ht
  ugrow [h]

theorem of_times (ht : Ev (t ∈ C.times)) : Now C view t :=
  ⟨0.0002, WithTop.coe_lt_coe.mpr (by norm_num), ht⟩

variable [Request] [Design] [Scene]

theorem Here.space (h : Here .cyl C r (t, x)) : Here .space C r x := by
  obtain ⟨a, ha, h⟩ := h
  exact ⟨a, ha, h.mono fun v => (max_le_iff.mp v).2⟩

theorem Here.now (h : Here .cyl C r (t, x)) : Now C r (C.unwind t) := by
  obtain ⟨a, ha, h⟩ := h
  exact ⟨a, ha, h.mono fun v => (C.unwind_abs t).trans_le (max_le_iff.mp v).1⟩

theorem Here.join (hx : Here .space C r x) (hc : Arena C) (ht : Now C r t) :
    Here .cyl C r (t, x) := by
  obtain ⟨a, ha, ht⟩ := ht
  obtain ⟨b, hb, hx⟩ := hx
  refine ⟨max a b, ?_, ?_⟩
  · rcases le_total a b with h|h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  filter_upwards [hc.scale.radius, ht, hx] with _ hr ht hx
  exact max_le ((arc_le ..).trans (ht.trans (mul_le_mul_of_nonneg_right (le_max_left ..) hr.1.le)))
    (hx.trans (mul_le_mul_of_nonneg_right (le_max_right ..) hr.1.le))

theorem Now.tick (ht : Now C r t) (hc : Arena C) : Ev (|C.tick t| ≤ 0.12) := by
  have h : Ev (|t-C.c.1| ≤ 0.01) := by ugrow [ht.cost, hc.scale.radius_small]
  filter_upwards [h, hc.base .cyl] with _ h hx
  apply (abs_add_le ..).trans
  rw [abs_div, abs_of_pos (show 0 < (8 : ℝ) by norm_num)]
  have hb : |C.base .cyl 0| ≤ 0.11 :=
    (norm_le_pi_norm (C.base .cyl) 0).trans hx.2
  linarith

theorem Now.focus (ht : Now C r t) (hc : Arena C) (x : Hy S3) :
    Ev (C.focus .cyl (t,x) = vecT (C.tick t) (C.focus .space x)) :=
  (ht.tick hc).mono fun h => C.time_focus (h.trans_lt (by linarith [four_le_len])) x

theorem Match.join (hx : Match .space C r x X) (hc : Arena C) (ht : Now C r t) :
    Match .cyl C r (t, x) (vecT (C.tick t) X) := by
  refine ⟨hx.here.join hc ht, ?_⟩
  filter_upwards [hx.eq, ht.tick hc, ht.focus hc x] with _ hx ht he
  rw [he, cube_vecT (ht.trans_lt (by norm_num)), hx]

variable {z : Hy ESU} {Z : Hy (V 4)}

theorem Match.space (h : Match .cyl C r z Z) : Match .space C r z.2 (space Z) := by
  refine ⟨h.here.space, ?_⟩
  filter_upwards [h.eq] with _ he
  change ADS.space (intoCube Z) = _
  rw [he]
  exact space_vecT ..

theorem Match.time [LocalGeoAPI] (h : Match .cyl C r z Z) (hc : Arena C) :
    Ev (intoCube Z 0 = C.tick (C.unwind z.1)) := by
  filter_upwards [h.eq, h.here.now.focus hc z.2] with _ he hh
  have hu : C.focus .cyl (C.unwind z.1, z.2) = C.focus .cyl z :=
    C.per_unwind (C.chart.per_focus) ..
  rw [he, ← hu, hh]; rfl

theorem Here.zone (h : Here .cyl C booth z) (hc : Arena C) :
    Ev (z ∈ C.zone) := by
  obtain ⟨a, ha, h⟩ := h
  filter_upwards [h, hc.scale.radius] with _ h hr
  exact h.trans (mul_le_mul_of_nonneg_right
    ((WithTop.coe_lt_coe.mp ha).le.trans (by norm_num)) hr.1.le)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core
