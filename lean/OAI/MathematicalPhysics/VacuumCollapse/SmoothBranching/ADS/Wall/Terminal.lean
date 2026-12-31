module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall.BoundaryCausalShort
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.CausalVariationFiniteAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall.BoundaryCausalDelayFinite
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.InnerEndWallGeoAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.InnerEndShadeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoReshape
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundarySection
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTangentBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManVel
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorCone

/-!
# Terminal barrier from a first-arrival support

We prove the shade and delay lemmas by a common terminal barrier argument:

* `Contact`: from a locally closed reachability relation (on the wall),
  produce a supporting ball at a nearby first arrival.
* `Segment` is a bulk null ray arriving transversely at the face;
  to guarantee transversality we check (when source and target are both
  on the face) that ordering on the cylinder fails.
* `Segment.arrival`: launch causal geodesics backwards from the wall.
  Pull back the supporting function, which thus locally minimizes
  on the reachable set at each sufficiently late point of the ray.
* `Segment.barrier`: there is a late **physical** point on the ray where
  this function has negative definite Hessian on the screen.
  Parallel transport shows vanishing in the degenerate slot. In compactification
  the Hessian stays bounded; since we approach the wall transversely,
  the conformal term wins.
* `Segment.trace`: we can take physical affine parameter back to the start
  (infinite past if started on the wall).

Second variation (Einstein condition) then applies.
* `shadeAPI`: if the source is a trapped surface, the reachable set on the
  wall cannot have boundary; global hyperbolicity then implies this set is empty.
* `delayFiniteAPI` (thus also `delayAPI`): if the source is a point on the wall
  and the reached set is locally closed, this set cannot have boundary
  in the region ahead of propagation on the cylinder.
  The second variation uses infinite past affine length here.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall.Terminal

set_option autoImplicit false

noncomputable section

section
open SmoothBranching.Extensions

open Lor _root_.Set _root_.Filter
open scoped _root_.ContDiff Topology _root_.Matrix

section Support

lemma uniform {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {K : Set Y} (ck : IsCompact K) {x : X} {P : X → Y → Prop}
    (h : ∀ y ∈ K, ∀ᶠ z in 𝓝 (x, y), P z.1 z.2) :
    ∀ᶠ a in 𝓝 x, ∀ b ∈ K, P a b := by
  have : {z : X × Y | P z.1 z.2} ∈ 𝓝 x ×ˢ 𝓝ˢ K := by
    rw [← nhdsSet_singleton, ← isCompact_singleton.nhdsSet_prod_eq ck, mem_nhdsSet_iff_forall]
    rintro ⟨_, y⟩ ⟨rfl, hy⟩
    exact h y hy
  obtain ⟨_, m, _, n, p⟩ := mem_prod_iff.mp this
  exact mem_of_superset m fun _ ha _ hb => p (mk_mem_prod ha (subset_of_mem_nhdsSet n hb))

variable {n : ℕ} {N : Mfd n} {x : N} {K : Set N}

/-- Support the closed set by touching with the exterior of a ball in coordinates. -/
lemma support (r : Reg N 2) (cl : IsClosed K) (hx : x ∈ K) (bd : K ∉ 𝓝 x) :
    ∃ᶠ p in 𝓝 x, p ∈ K ∧ ∃ φ, CdAt N line 2 φ p ∧ jac N line φ p ≠ 0 ∧
      ∀ᶠ q in 𝓝 p, q ∈ K → φ p ≤ φ q := by
  have fr : ∃ᶠ q in 𝓝 x, q ∉ K := not_eventually.mp bd
  rw [frequently_iff]
  intro V hv
  let e := N.chart x
  have m := N.mem x
  obtain ⟨B, cb, xb, sub⟩ := exists_compact_subset
    (isOpen_interior.inter e.open_source) ⟨mem_interior_iff_mem_nhds.mpr hv, m⟩
  have um : ∀ᶠ q in 𝓝 x, ∀ z ∈ B \ interior B, rad (e x - e q) < rad (e z - e q) := by
    apply uniform (cb.diff isOpen_interior)
    rintro z ⟨hz, hn⟩
    have c : ContinuousAt (fun z' : N.carrier × N.carrier => e z'.1) (x, z) :=
      (e.continuousAt m).comp continuousAt_fst
    refine (continuous_rad.continuousAt.comp (continuousAt_const.sub c)).eventually_lt
      (continuous_rad.continuousAt.comp
        (((e.continuousAt (sub hz).2).comp continuousAt_snd).sub c)) ?_
    change rad (e x - e x) < rad (e z - e x)
    rw [sub_self, rad_zero, rad_pos_iff, sub_ne_zero]
    exact fun eq => hn ((e.injOn (sub hz).2 m eq).symm ▸ xb)
  obtain ⟨q, hq, mq, uq⟩ := (fr.and_eventually
    ((eventually_mem_set.mpr (e.open_source.mem_nhds m)).and um)).exists
  let g (z : SmoothBranching.V n) := rad (z - e q)
  obtain ⟨p, ⟨hp, kp⟩, small⟩ := (cb.inter_right cl).exists_isMinOn
    ⟨x, interior_subset xb, hx⟩ (f := g ∘ e)

    (fun y hy => (continuous_rad.continuousAt.comp
      ((e.continuousAt (sub hy.1).2).sub continuousAt_const)).continuousWithinAt)
  have ip : p ∈ interior B := by
    by_contra hn
    exact (uq _ ⟨hp, hn⟩).not_ge (small ⟨interior_subset xb, hx⟩)
  have mp := (sub hp).2
  have nz : e p - e q ≠ 0 := sub_ne_zero.mpr fun eq => hq ((e.injOn mp mq eq) ▸ kp)
  have cg : CdAt (flat n) line 2 g (e p) := (cdAt_iff_contDiffAt (flat n) line).mpr
    ((contDiffAt_rad nz).comp (f := fun z => z - e q) (e p) (contDiffAt_id.sub contDiffAt_const))
  refine ⟨p, interior_subset (sub hp).1, kp, g ∘ e, cg.comp p ((r.isChart x).cdAt mp), ?_,
    mem_of_superset (mem_interior_iff_mem_nhds.mp ip) fun _ hy ky => small ⟨hy, ky⟩⟩
  rw [jac_comp p (cg.of_le (by decide)) ((N.isChart x).cdAt mp)]
  let v := dir (e p - e q)
  obtain ⟨w, ew⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr
      ((N.isChart x).det_jac_ne mp))) v
  have ng : (jac (flat n) line g (e p) *ᵥ v) 0 = 1 := by
    rw [jac_eq_fderiv, linCL_symm_mulVec]
    change fderiv ℝ (rad ∘ fun z => z - e q) (e p) v = 1
    rw [((differentiableAt_rad nz).hasFDerivAt.comp (f := fun z => z - e q) (e p)
      ((hasFDerivAt_id _).sub_const (e q))).fderiv]
    change fderiv ℝ rad (e p - e q) v = 1
    rw [fderiv_rad nz]
    exact rad_eq_one.mp (rad_dir nz)
  intro zero
  rw [← ew, Matrix.mulVec_mulVec, zero, Matrix.zero_mulVec] at ng
  exact zero_ne_one ng

end Support

open Hess
variable {M : Mfd 4} {W : Wall M} {U S : Set M} {y : M}

/-- Local lower support test on the reachable part of the wall. -/
def Contact (W : Wall M) (U S : Set M) (y : M) : Prop :=
  ∃ D f p φ, W.IsParam 30 U D f ∧ p ∈ D ∧ f p = y ∧
    CdAt cyl line 2 φ p ∧ jac cyl line φ p ≠ 0 ∧
    ∀ᶠ q in 𝓝 p, f q ∈ W.h.future U S → φ p ≤ φ q

lemma contact (h : W.Local 30 U) (hy : y ∈ W.face U) (r : y ∈ W.h.future U S)
    (bd : W.h.future U S ∉ 𝓝[W.face U] y)
    (cl : ∀ᶠ z in 𝓝[W.face U] y, z ∈ closure (W.face U ∩ W.h.future U S) →
      z ∈ W.h.future U S) :
    ∃ᶠ z in 𝓝[W.face U] y, z ∈ W.face U ∧ z ∈ W.h.future U S ∧ Contact W U S z := by
  obtain ⟨D, f, par, p, hp, rfl⟩ := h.param_exists _ hy
  let K := closure (D ∩ f ⁻¹' W.h.future U S)
  have m := par.isOpen.mem_nhds hp
  have t : Tendsto f (𝓝 p) (𝓝[W.face U] (f p)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(par.cdAt hp).continuousAt, mem_of_superset m par.maps⟩
  have c : ∀ᶠ q in 𝓝 p, q ∈ D ∧ (q ∈ K → f q ∈ W.h.future U S) := by
    filter_upwards [m, t.eventually cl] with q hq b
    exact ⟨hq, fun k => b (closure_mono (image_subset_iff.mpr
      (show D ∩ f ⁻¹' W.h.future U S ⊆ f ⁻¹' (W.face U ∩ W.h.future U S) from
        fun _ h => ⟨par.maps h.1, h.2⟩)) (mem_closure_image (par.cdAt hq).continuousAt k))⟩
  have no : K ∉ 𝓝 p := by
    intro k
    apply bd
    have v := h.cd_mark.continuousOn (f p) hy
    change Tendsto W.mark _ _ at v
    rw [par.mark _ hp] at v
    filter_upwards [v.eventually c, v k, (par.relOpen h.toBasic).mem _ ⟨_, hp, rfl⟩]
      with z e kz mz
    exact (par.inv mz).2 ▸ e.2 kz
  apply t.frequently
  have fr := support reg_cyl isClosed_closure (show p ∈ K from subset_closure ⟨hp, r⟩) no
  refine (fr.and_eventually c).mono ?_
  rintro q ⟨⟨k, φ, cd, nz, low⟩, hq, m⟩
  refine ⟨par.maps hq, m k, D, f, q, φ, par, hq, rfl, cd, nz, ?_⟩
  filter_upwards [par.isOpen.mem_nhds hq, low] with _ hs b j
  exact b (subset_closure ⟨hs, j⟩)

lemma Contact.prompt [PathCalc] [CausalAPI] (c : Contact W U S y) (h : W.Local 30 U)
    {x : M} (hx : x ∈ S) : ¬ W.h.Chron U x y := by
  obtain ⟨D, f, p, φ, par, hp, rfl, cd, nz, low⟩ := c
  intro chr
  have : Ici (φ p) ∈ map φ (𝓝 p) := by
    rw [mem_map]
    have t : Tendsto f (𝓝 p) (𝓝[U] (f p)) := tendsto_nhdsWithin_iff.mpr
      ⟨(par.cdAt hp).continuousAt, mem_of_superset (par.isOpen.mem_nhds hp)
        fun _ hq => (par.maps hq).1⟩
    filter_upwards [t.eventually (h.eventually_chron_right (by decide) chr), low]
      with q b a
    exact a ⟨x, hx, b.causal h.goodOn⟩
  rw [map_nhds_of_jac_ne_zero (cd.of_le (by decide)) nz, ← mem_interior_iff_mem_nhds,
    interior_Ici] at this
  exact lt_irrefl (φ p : ℝ) this

/-! ## Launch from the face

We need a smooth family of backwards causal launches agreeing with a given
null geodesic at the central parameter. We don't even need to keep them null;
one Newton step from the constant (chart) direction already puts the initial
velocity in the cone. This only uses smoothness of the metric, not field equations.
-/

section Correction

variable {g : Lor M}

lemma section_at (hg : g.Regular 2 U) (hy : y ∈ U) (v : V 4) :
    ∃ w : M → V 4, CdAt M (M.TM hg.reg₂) 2 (fun z => ⟨z, w z⟩) y ∧ w y = v := by
  have r := hg.reg.cdAt (hg.isOpen.mem_nhds hy)
  refine ⟨fun z => (jac M (flat 4) (M.chart y) z)⁻¹ *ᵥ v, ?_,
    by simp [jac_chart]⟩
  rw [cdAt_tangent_iff_of_reg r (M.mem y)]
  refine ⟨r.of_le (by decide), (cdAt_const (y := v)).congr_of_eventuallyEq ?_⟩
  filter_upwards [(M.chart y).open_source.mem_nhds (M.mem y)] with z hz
  exact mulVec_inv_mulVec₀ ((M.isChart y).det_jac_ne hz) v

lemma step {b : Mat 4 4} (sym : b.IsSymm) {k t : V 4} (ht : bil b t t < 0)
    (hn : bil b t k < 0) {r : ℝ} (e : r = -bil b k k / (2 * bil b t k)) :
    bil b (k + r • t) (k + r • t) ≤ 0 := by
  rw [bil_add_left, bil_add_right, bil_add_right, bil_smul_smul, bil_smul_left,
    bil_smul_right, sym.bil_comm k t]
  linarith only [(eq_div_iff (mul_ne_zero two_ne_zero hn.ne)).mp e,
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r) ht.le]

lemma launch_field [ConnectAPI] (hg : g.Regular 2 U) (hy : y ∈ U)
    {v : V 4} (hv : g.causal y v) (ne : v ≠ 0) (nv : bil (g.mat y) v v = 0) :
    ∃ w : M → V 4, CdAt M (M.TM hg.reg₂) 2 (fun z => ⟨z, w z⟩) y ∧
      w y = v ∧ ∀ᶠ z in 𝓝 y, g.causal z (w z) := by
  have good := hg.good y hy
  obtain ⟨t₀, ht⟩ := good.exists_time
  obtain ⟨t, ct, rfl⟩ := section_at hg hy t₀
  obtain ⟨k, ck, rfl⟩ := section_at hg hy v
  let r z := -bil (g.mat z) (k z) (k z) / (2 * bil (g.mat z) (t z) (k z))
  let w z := k z + r z • t z
  have wy : w y = k y := by
    unfold w r; rw [nv, neg_zero, zero_div, zero_smul, add_zero]
  have neg : bil (g.mat y) (t y) (k y) < 0 := good.bil_time_causal ht hv ne
  have m := hg.isMetricAt hy
  have b := m.cdAt_bil ct ck
  have cr : CdAt M line 2 r y := (m.cdAt_bil ck ck).neg.div
    (cdAt_const.mul b) (mul_ne_zero two_ne_zero neg.ne)
  have cw : CdAt M (M.TM hg.reg₂) 2 (fun z => ⟨z, w z⟩) y :=
    ck.tangentAdd (cr.tangentSMul ct)
  refine ⟨w, cw, wy, ?_⟩
  have nw : bil (g.mat y) (t y) (w y) < 0 := wy.symm ▸ neg
  filter_upwards [ct.continuousAt ((hg.isOpen_time hg.isOpen).mem_nhds ⟨hy, ht⟩),
    b.continuousAt (Iio_mem_nhds neg), (m.cdAt_bil ct cw).continuousAt (Iio_mem_nhds nw)]
    with z ⟨hz, tz⟩ nk (nw : bil (g.mat z) (t z) (w z) < 0)
  have gz := hg.good z hz
  exact (gz.causal_iff tz).mpr ⟨step gz.isSymm (gz.neg tz) nk rfl, nw.le⟩

end Correction

section Launch

variable {D : Set cyl} {f : cyl → M} {p : cyl}

lemma det (h : W.Local 30 U) (par : W.IsParam 30 U D f) (hp : p ∈ D)
    {F : cyl.carrier × ℝ → M} (cd : CdAt (cyl ×ᵐ line) M 1 F (p, 0))
    (e : ∀ q, F (q, 0) = f q) {v : V 4} (vel : HasVelAt M (fun t => F (p, t)) v 0)
    (neg : d M W.Ω (f p) v < 0) :
    (jac (cyl ×ᵐ line) M F (p, 0)).det ≠ 0 := by
  intro z
  obtain ⟨w, ne, k⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr z
  obtain ⟨⟨a, b⟩, rfl⟩ := (vprod 3 1).surjective w
  rw [jac_mulVec_vprod cd, funext e, mulVec_one_col, ← SmoothBranching.vel, vel.vel] at k
  dsimp only at k
  have t := congrArg (jac M line W.Ω (f p) *ᵥ ·) k
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, par.tangent h.toBasic hp,
    Matrix.zero_mulVec, zero_add, Matrix.mulVec_smul, Matrix.mulVec_zero] at t
  have u : b 0 = 0 := (mul_eq_zero.mp (congrFun t 0)).resolve_right neg.ne
  rw [u, zero_smul, add_zero] at k
  have a0 := (par.rank hp) (k.trans (Matrix.mulVec_zero _).symm)
  have b0 : b = 0 := funext fun i => by rw [Subsingleton.elim i 0]; exact u
  rw [a0, b0] at ne
  exact ne ((vprod 3 1).map_zero)

lemma continuous_d {u : M → ℝ} {v : Tangent M} (h : CdAt M line 1 u v.base) :
    ContinuousAt (fun w : Tangent M => d M u w.base w.vec) v := by
  have t := ((Tangent.tendsto_iff _ (line.mem _)).mp (continuousAt_tangentMap h)).2
  have e (x : line) : Tangent.coord line (line.chart x) = Tangent.vec := by
    funext z
    change Tangent.coord line (line.chart z.base) z = z.vec
    exact Tangent.coord_self z
  rw [e] at t
  exact tendsto_pi_nhds.mp t 0

variable [GeoAPI] [PathCalc]

lemma stays {B : Set M} (h : W.Local 30 U) (r : W.h.Regular 2 B)
    {v : Tangent M} (hv : v.base ∈ U) (mb : v.base ∈ B)
    (neg : d M W.Ω v.base v.vec < 0) :
    ∀ᶠ z : Tangent M × ℝ in 𝓝 (v, 0), z.1.base ∈ U → W.h.IsCausal z.1 → z.2 ≤ 0 →
      W.h.Causal U (W.h.pos B z.1 z.2) z.1.base := by
  have a := r.lives_zero (p := v) mb
  have t := (a.continuousAt_flow r).tendsto
  rw [Function.uncurry_apply_pair, flow_zero] at t
  have b := (Tangent.continuous_base.tendsto v).comp t
  have cd := h.cdNear.of_le h.one_le
  have dneg := continuous_d (v := v) (cd.cdAt hv)
  have e := (a.eventually r).and ((b.eventually (cd.eventually hv)).and
    ((b.eventually (h.eventually hv)).and (t.eventually (dneg.eventually (Iio_mem_nhds neg)))))
  rw [nhds_prod_eq] at e ⊢
  obtain ⟨_, m, K, k, s⟩ := mem_prod_iff.mp e
  obtain ⟨l, u, z, i⟩ := mem_nhds_iff_exists_Ioo_subset.mp k
  refine mem_of_superset (prod_mem_prod m (Ioo_mem_nhds z.1 z.2)) ?_
  rintro ⟨w, t⟩ ⟨mw, mt⟩ hw cw ht
  change t ≤ 0 at ht
  have g := fun x (hx : x ∈ Ioo l u) => s (mk_mem_prod mw (i hx))
  let c := W.h.pos B w
  have dd (x) (hx : x ∈ Ioo l u) (T : Set ℝ) :
      HasDerivWithinAt (W.Ω ∘ c) (d M W.Ω (c x) (W.h.flow B w x).vec) T x :=
    curve (g x hx).2.1 ((g x hx).1.hasVelAt_pos r).hasVelWithinAt
  have ma : AntitoneOn (W.Ω ∘ c) (Ioo l u) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioo ..)
      (fun x hx => (dd x hx _).continuousWithinAt)
      (fun x hx => dd x (interior_subset hx) _)
      fun x hx => (g x (interior_subset hx)).2.2.2.le
  have sub : Icc t 0 ⊆ Ioo l u := fun _ hx => ⟨mt.1.trans_le hx.1, hx.2.trans_lt z.2⟩
  rw [← pos_zero W.h B (w, t).1]
  refine ((r.causalOn_pos cw).mono (fun x hx => (g _ (sub hx)).1)).causal_of_le ?_ ht subset_rfl
  intro x hx
  have init : 0 ≤ W.Ω (W.h.pos B w 0) := by rw [pos_zero]; exact h.nonneg hw
  exact (g x (sub hx)).2.2.1.mpr (init.trans (ma (sub hx) z hx.2))

end Launch

abbrev J : Set ℝ := Icc (0 : ℝ) 1
abbrev I : Set ℝ := Ioo (0 : ℝ) 1

lemma j0 : (0 : ℝ) ∈ J := left_mem_Icc.mpr zero_le_one
lemma j1 : (1 : ℝ) ∈ J := right_mem_Icc.mpr zero_le_one
lemma late : I ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT zero_lt_one

structure Segment (W : Wall M) (U S : Set M) (γ : ℝ → Tangent M) : Prop extends
    W.NullSegment U γ where
  reg : W.Local 30 U
  start : (γ 0).base ∈ S
  phys : ∀ t ∈ I, (γ t).base ∈ interior U
  face : (γ 1).base ∈ W.face U
  neg : d M W.Ω (γ 1).base (γ 1).vec < 0

/-- Extension of the test function back along a transverse ray.
Key is that the same minimum value on the reachable set persists
(locally) at late points of the ray. -/
structure Arrival (W : Wall M) (U S : Set M) (γ : ℝ → Tangent M) (u : M → ℝ) : Prop where
  cd : CdAt M line 2 u (γ 1).base
  ne : jac M line u (γ 1).base ≠ 0
  along : ∀ᶠ t in 𝓝[<] (1 : ℝ), u (γ t).base = u (γ 1).base ∧
    ∀ᶠ y in 𝓝 (γ t).base, y ∈ W.h.future U S → u (γ t).base ≤ u y

variable {γ : ℝ → Tangent M}

section Arrival
variable [GeoAPI] [ConnectAPI] [PathCalc] (s : Segment W U S γ)
include s

lemma shoot {D f p} (par : W.IsParam 30 U D f)
    (hp : p ∈ D) (ep : f p = (γ 1).base) :
    ∃ e : OpenPartialHomeomorph (cyl.carrier × ℝ) M,
      (p, 0) ∈ e.source ∧ (∀ q, e (q, 0) = f q) ∧
      CdAt M (cyl ×ᵐ line) 2 e.symm (γ 1).base ∧
      (∀ᶠ z in 𝓝 (p, 0), z.2 ≤ 0 → W.h.Causal U (e z) (f z.1)) ∧
      ∀ t ∈ J, e (p, t-1) = (γ t).base := by
  obtain ⟨B, sub, r⟩ := s.reg.regularNear
  have b := r.of_le (by decide : (2 : ℕ∞ω) ≤ 30)
  have m : MapsTo (fun t => (γ t).base) J B := fun _ ht => sub (s.mem _ ht)
  obtain ⟨w, cw, w1, cone⟩ :=
    launch_field b (sub s.face.1) (s.causal _ j1) (s.ne _ j1) (s.null _ j1)
  let v (q : cyl) : Tangent M := ⟨f q, w (f q)⟩
  let l (z : cyl.carrier × ℝ) := (v z.1, z.2)
  let F := Function.uncurry (W.h.pos B) ∘ l
  have vp : v p = γ 1 := by unfold v; rw [ep, w1]
  have cf := (par.cdAt hp).of_le (by decide : (2 : ℕ∞ω) ≤ 30)
  have cl : CdAt (cyl ×ᵐ line) (M.TM b.reg₂ ×ᵐ line) 2 l (p, 0) :=
    (((ep.symm ▸ cw).comp p cf).comp (f := Prod.fst) (p, 0)
      (cd_fst reg_cyl _)).prodMk (cd_snd reg_line _)
  have a := b.lives_zero (p := γ 1) (m j1)
  have cd : CdAt (cyl ×ᵐ line) M 2 F (p, 0) := by
    refine CdAt.comp _ ?_ cl
    change CdAt (M.TM b.reg₂ ×ᵐ line) M 2 _ (v p, 0)
    rw [vp]
    exact a.cdAt_pos (r.of_le (by decide)) (by decide) (by decide)
  have ez (q) : F (q, 0) = f q := pos_zero W.h B (v q)
  have hvel : HasVelAt M (fun t => F (p, t)) (γ 1).vec 0 := by
    change HasVelAt M (W.h.pos B (v p)) _ _
    rw [vp]
    simpa only [flow_zero] using a.hasVelAt_pos b
  have hd := det s.reg par hp (cd.of_le (by decide)) ez hvel (ep.symm ▸ s.neg)
  obtain ⟨e, src, eq, inv⟩ := cd.local_inverse' (by decide) hd
  rw [ez, ep] at inv
  refine ⟨e, src, by rw [← eq]; exact ez, inv, ?_, fun t ht => ?_⟩
  · rw [← eq]
    have proj := continuous_fst.tendsto (p, (0:ℝ))
    have lct := cl.continuousAt.tendsto
    change Tendsto l _ (𝓝 (v p, 0)) at lct
    rw [vp] at lct
    filter_upwards [lct.eventually (stays s.reg b s.face.1 (m j1) s.neg),
      proj (par.isOpen.mem_nhds hp),
      proj.eventually (cf.continuousAt.eventually (ep.symm ▸ cone))]
      with z st hz vz
    exact st (par.maps hz).1 vz
  · rw [← eq]
    change (W.h.flow B (v p) _).base = _
    rw [vp, s.geo.flow_sub b m (ordConnected_Icc.uIcc_subset j1 ht)]

lemma Segment.arrival (c : Contact W U S (γ 1).base) :
    ∃ u, Arrival W U S γ u := by
  obtain ⟨D, f, p, φ, par, hp, ep, cd, nz, low⟩ := c
  obtain ⟨e, src, e0, ce, caus, ray⟩ := shoot s par hp ep
  let u (x : M) := φ (e.symm x).1
  have i : e.symm (γ 1).base = (p, 0) := by rw [← ep, ← e0, e.left_inv src]
  have cu : CdAt M line 2 u (γ 1).base :=
    CdAt.comp _ (by dsimp only; rw [i]; exact cd) ce.fst
  refine ⟨u, cu, ?_, ?_⟩
  · have eq : φ =ᶠ[𝓝 p] u ∘ f := by
      filter_upwards [(continuousAt_id.prodMk continuousAt_const)
        (e.open_source.mem_nhds src)] with q hq
      rw [Function.comp_apply, ← e0]
      unfold u; rw [e.left_inv (show (q, 0) ∈ e.source from hq)]
    rw [jac_congr eq, jac_comp p ((ep.symm ▸ cu).of_le (by decide))
      ((par.cdAt hp).of_le (by decide)), ep] at nz
    intro z; rw [z, Matrix.zero_mul] at nz
    exact nz rfl
  · have bound : ∀ᶠ z in 𝓝 (p, 0), z.2 ≤ 0 →
        e z ∈ W.h.future U S → φ p ≤ φ z.1 := by
      filter_upwards [caus, (continuous_fst.tendsto (p, (0:ℝ))).eventually low]
        with z b a hz ⟨x, hx, xe⟩
      exact a ⟨_, hx, xe.trans (b hz)⟩
    have t : Tendsto (fun x : ℝ => (p, x-1)) (𝓝[<] 1) (𝓝 (p, 0)) := by
      rw [← sub_self (1:ℝ)]
      exact tendsto_const_nhds.prodMk_nhds (tendsto_nhdsWithin_of_tendsto_nhds
        (tendsto_id.sub_const _))
    filter_upwards [late, t.eventually (eventually_eventually_nhds.mpr bound),
      t (e.open_source.mem_nhds src)] with x hx b (m : (p, x-1) ∈ e.source)
    unfold u
    rw [← ray x (Ioo_subset_Icc_self hx), e.left_inv m, i, ← e.map_nhds_eq m,
      eventually_map]
    refine ⟨rfl, ?_⟩
    filter_upwards [b, e.open_source.mem_nhds m,
      continuousAt_snd (Iic_mem_nhds (sub_neg.mpr hx.2))] with z bz mz nz
    rw [e.left_inv mz]
    exact bz nz

end Arrival

/-! ## First variation and Hessian on the ray -/

variable {u : M → ℝ}

lemma polar [GeoAPI] [PathCalc] {g : Lor M} (r : g.Regular 2 U)
    (hy : y ∈ U) {k : V 4} (hk : g.causal y k) (ne : k ≠ 0)
    (cu : CdAt M line 1 u y) (eq : d M u y k = 0)
    (low : ∀ᶠ x in 𝓝 y, g.Causal U y x → u y ≤ u x) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ v, d M u y v = -a * bil (g.mat y) k v := by
  have pos (v : V 4) (hv : g.causal y v) : 0 ≤ d M u y v := by
    let p : Tangent M := ⟨y, v⟩
    have l := r.lives_zero (p := p) hy
    have vel := l.hasVelAt_pos r
    rw [flow_zero] at vel
    have base : g.pos U p 0 = y := pos_zero ..
    have b := curve (base.symm ▸ cu) (vel.hasVelWithinAt (s := univ))
    rw [base, hasDerivWithinAt_univ] at b
    apply ge_of_tendsto (b.tendsto_slope.mono_left (nhdsGT_le_nhdsNE _))
    filter_upwards [self_mem_nhdsWithin,
      (vel.continuousAt.eventually (base.symm ▸ low)).filter_mono nhdsWithin_le_nhds,
      nhdsWithin_le_nhds ((r.isOpen_life p).mem_nhds l)]
      with t (ht : 0 < t) e (lt : g.Lives U p t)
    rw [slope_def_field, Function.comp_apply, Function.comp_apply, base, sub_zero]
    rw [base] at e
    exact div_nonneg (sub_nonneg.mpr (e (lt.causal r hv ht.le))) ht.le
  let w := - M.gradUp g.mat u y
  have gd := r.good y hy
  have id (v) : bil (g.mat y) v w = -d M u y v := by
    rw [show w = -_ from rfl, bil_neg_right, bil_grad (r.isMetricAt hy).det_ne]
  have hw := (gd.causal_iff_forall_causal (v := w)).mpr
    (fun v hv => (id v).trans_le (neg_nonpos.mpr (pos v hv)))
  have zero : bil (g.mat y) k w = 0 := by rw [id, eq, neg_zero]
  obtain ⟨a, ha, e⟩ := (gd.sameRay hk hw zero).exists_nonneg_left ne
  refine ⟨a, ha, fun v => ?_⟩
  rw [neg_mul, (r.isMetricAt hy).isSymm.bil_comm k v, ← bil_smul_right, e, id, neg_neg]

lemma often {P : ℝ → Prop} (h : ∀ᶠ t in 𝓝[<] (1 : ℝ), P t) :
    ∀ᶠ t in 𝓝[<] (1 : ℝ), ∀ᶠ z in 𝓝 t, P z := by
  filter_upwards [eventually_eventually_nhdsWithin.mpr h, self_mem_nhdsWithin] with t ht tm
  rwa [isOpen_Iio.nhdsWithin_eq tm] at ht

namespace Segment

variable (s : Segment W U S γ)
include s

lemma lim [GeoCore] : Tendsto γ (𝓝[<] (1 : ℝ)) (𝓝 (γ 1)) :=
  (s.geo.continuousOn _ j1).tendsto.mono_left
    (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (mem_of_superset late Ioo_subset_Icc_self)))

lemma lim_base [GeoCore] :
    Tendsto (fun t => (γ t).base) (𝓝[<] (1 : ℝ)) (𝓝 (γ 1).base) :=
  (Tangent.continuous_base.tendsto _).comp s.lim

lemma cd [GeoCore] (a : Arrival W U S γ u) :
    ∀ᶠ t in 𝓝[<] (1 : ℝ), CdAt M line 2 u (γ t).base :=
  s.lim_base.eventually (a.cd.eventually s.reg.reg₂ reg_line (by decide))

/-- First-variation sign: du annihilates the ray velocity and pairs
nonnegatively with future vectors; so a nonpositive multiple of the
metric dual of the velocity. -/
lemma polar_late [GeoAPI] [PathCalc] (a : Arrival W U S γ u) :
    ∀ᶠ t in 𝓝[<] (1 : ℝ), ∃ r : ℝ, 0 ≤ r ∧ ∀ v, d M u (γ t).base v =
      -r * bil (W.h.mat (γ t).base) (γ t).vec v := by
  filter_upwards [often a.along, s.cd a, late] with t m c ht
  have j := Ioo_subset_Icc_self ht
  have c1 := c.of_le (by decide : (1 : ℕ∞ω) ≤ 2)
  refine polar (s.reg.regular.of_le (by decide)) (s.phys _ ht)
    (s.causal _ j) (s.ne _ j) c1 ?_ ?_
  · have k := (curve c1 (s.geo.hasVelWithinAt j)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    exact k.unique ((hasDerivAt_const t (u (γ 1).base)).congr_of_eventuallyEq
      (m.mono fun _ i => i.1))
  · exact m.self_of_nhds.2.mono fun _ i c => i ⟨_, s.start,
      (s.causal_pair j0 j j.1).trans (c.mono interior_subset)⟩

variable [ParallelAPI]

lemma transport [GeoCore] {t : ℝ} (ht : t ∈ J) (c : CdAt M line 2 u (γ t).base)
    (v : V 4) :
    ∃ w : ℝ → V 4, w t = v ∧
    (∀ x ∈ J, bil (W.h.mat (γ x).base) (γ x).vec (w x) =
      bil (W.h.mat (γ t).base) (γ t).vec v) ∧
    HasDerivWithinAt (fun x => d M u (γ x).base (w x))
      (bil (M.hessian W.h.mat u (γ t).base) (γ t).vec v) J t := by
  obtain ⟨B, sub, r⟩ := s.reg.regularNear
  have b := r.of_le (by decide : (2 : ℕ∞ω) ≤ 30)
  have cc : CdOn line M 1 (W.h.pos B (γ 0)) J :=
    fun x hx => ((s.eval b sub hx).1.cdAt_path_one b).cdWithinAt
  have cg : CdOn line M 1 (fun x => (γ x).base) J :=
    cc.congr fun x hx => congrArg Tangent.base (s.eval b sub hx).2.symm
  have m := fun x hx => (s.reg.isMetricAt (s.mem x hx)).of_le s.reg.one_le
  obtain ⟨w, par, rfl⟩ := ParallelAPI.exists_parallel s.reg.reg₂ m cg isPreconnected_Icc ht v
  refine ⟨w, rfl, fun x hx => ParallelAPI.bil_eq
    (fun x hx => ⟨_, s.geo x hx⟩) par m isPreconnected_Icc hx ht, ?_⟩
  obtain ⟨k, hk⟩ := par _ ht
  obtain rfl := hk.hasVel.unique (uniqueDiffOn_Icc zero_lt_one _ ht) (s.geo.hasVelWithinAt ht)
  simpa only [d, Matrix.mulVec_zero, Pi.zero_apply, add_zero] using curve_d c hk

variable [GeoAPI] [PathCalc]

/-- Compact Hessian on velocity-perp annihilates velocity.
Transport v parallel along the ray: du on that field is identically zero. -/
lemma radical (a : Arrival W U S γ u) :
    ∀ᶠ t in 𝓝[<] (1 : ℝ), ∀ v, bil (W.h.mat (γ t).base) (γ t).vec v = 0 →
      bil (M.hessian W.h.mat u (γ t).base) (γ t).vec v = 0 := by
  filter_upwards [often (s.polar_late a), s.cd a, late] with t p c ht v hv
  obtain ⟨w, -, k, r⟩ := s.transport (Ioo_subset_Icc_self ht) c v
  have m := Icc_mem_nhds ht.1 ht.2
  refine (r.hasDerivAt m).unique ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq ?_)
  filter_upwards [m, p] with x hx ⟨r, _, eq⟩
  exact (eq _).trans (by rw [k x hx, hv, mul_zero])

/-- du pairs uniformly positively with grad Ω at late points,
by the first-variation sign, strict transversality, and nonvanishing at
the endpoint (test du on a parallel field). -/
lemma dominance (a : Arrival W U S γ u) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ t in 𝓝[<] (1 : ℝ),
      (∃ r : ℝ, 0 < r ∧ ∀ v, d M u (γ t).base v =
        -r * bil (W.h.mat (γ t).base) (γ t).vec v) ∧
      L < d M u (γ t).base (M.gradUp W.h.mat W.Ω (γ t).base) := by
  obtain ⟨v, hv⟩ : ∃ v, d M u (γ 1).base v ≠ 0 := by
    by_contra! q
    apply a.ne
    ext i j
    rw [Subsingleton.elim i 0]
    have e := q (Pi.single j 1)
    rw [d, Matrix.mulVec_single_one] at e
    exact e
  obtain ⟨w, rfl, k, r⟩ := s.transport j1 a.cd v
  let D t := d M W.Ω (γ t).base (γ t).vec
  let C := |bil (W.h.mat (γ 1).base) (γ 1).vec (w 1)|
  let F t := |d M u (γ t).base (w t)| * -D t / (C + 1)
  have cp : 0 < C + 1 := add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one
  have fp : 0 < F 1 := div_pos (mul_pos (abs_pos.mpr hv) (neg_pos.mpr s.neg)) cp
  have td : Tendsto D (𝓝[<] 1) (𝓝 (D 1)) :=
    (continuous_d ((s.reg.cdNear.cdAt s.face.1).of_le s.reg.one_le)).tendsto.comp s.lim
  have tu := r.continuousWithinAt.tendsto.mono_left (show 𝓝[<] (1 : ℝ) ≤ _ from
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (mem_of_superset late Ioo_subset_Icc_self)))
  have tf : Tendsto F (𝓝[<] 1) (𝓝 (F 1)) := (tu.abs.mul td.neg).div_const _
  obtain ⟨L, lp, lf⟩ := exists_between fp
  refine ⟨L, lp, ?_⟩
  filter_upwards [late, tf.eventually (eventually_gt_nhds lf), td.eventually
    (eventually_lt_nhds s.neg), s.polar_late a] with t ht f dneg ⟨r, hr, eq⟩
  have j := Ioo_subset_Icc_self ht
  have lt : L < r * -D t := by
    refine f.trans_le ((div_le_iff₀ cp).mpr ?_)
    rw [eq, k _ j, abs_mul, abs_neg, abs_of_nonneg hr, mul_right_comm r]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (mul_nonneg hr (neg_nonneg.mpr dneg.le))
  have pr := pos_of_mul_pos_left (lp.trans lt) (neg_nonneg.mpr dneg.le)
  refine ⟨⟨r, pr, eq⟩, ?_⟩
  rw [eq, bil_grad (s.reg.isMetricAt (s.mem _ j)).det_ne, neg_mul, ← mul_neg]
  exact lt

end Segment

/-! ## Uniform domination

Spacelike representatives can be chosen perpendicular to a fixed local
timelike field. On that positive definite complement the desired estimate
is immediate from continuity and Ω = 0 at the face.
-/

lemma small_chart {G H : M → Mat 4 4} {T : V 4} {f : M → ℝ}
    (cg : ContinuousAt G y) (ch : ContinuousAt H y) (cf : ContinuousAt f y)
    (zero : f y = 0)
    (pos : ∀ v, bil (G y) T v = 0 → v ≠ 0 → 0 < bil (G y) v v)
    {C : ℝ} (cp : 0 < C) :
    ∀ᶠ x in 𝓝 y, ∀ v, bil (G x) T v = 0 →
      f x * bil (H x) v v ≤ C * bil (G x) v v := by
  have ev : ∀ᶠ x in 𝓝 y, ∀ v ∈ {v | rad v = 1}, bil (G x) T v = 0 →
      f x * bil (H x) v v ≤ C * bil (G x) v v := by
    apply uniform (isCompact_rad_eq _)
    rintro v (hv : rad v = 1)
    have g : ContinuousAt (fun z : M.carrier × V 4 => G z.1) (y, v) :=
      cg.comp continuousAt_fst
    by_cases e : bil (G y) T v = 0
    · have lt : f y * bil (H y) v v < C * bil (G y) v v := by
        rw [zero, zero_mul]
        exact mul_pos cp (pos v e (rad_pos_iff.mp (hv.symm ▸ zero_lt_one)))
      exact (((cf.comp continuousAt_fst).mul
        ((ch.comp continuousAt_fst).bil continuousAt_snd continuousAt_snd)).eventually_lt
        (continuousAt_const.mul (g.bil continuousAt_snd continuousAt_snd)) lt).mono
        fun _ l _ => l.le
    · exact ((g.bil continuousAt_const continuousAt_snd).eventually_ne e).mono fun _ h q =>
        (h q).elim
  filter_upwards [ev] with x hx v e
  rcases eq_or_ne v 0 with rfl | ne
  · rw [bil_zero_left, bil_zero_left, mul_zero, mul_zero]
  have d : bil (G x) T (dir v) = 0 := by rw [dir, bil_smul_right, e, mul_zero]
  rw [← rad_smul_dir v, bil_smul_smul, bil_smul_smul, mul_left_comm, mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (hx _ (rad_dir ne) d) (sq_nonneg _)

open scoped Matrix.Norms.Elementwise in
lemma small [CurvatureAPI] (h : W.Local 30 U) (hy : y ∈ W.face U)
    (cu : CdAt M line 2 u y) {C : ℝ} (cp : 0 < C) :
    ∀ᶠ x in 𝓝 y, ∃ T, bil (W.h.mat x) T T < 0 ∧ ∀ v, bil (W.h.mat x) T v = 0 →
      W.Ω x * bil (M.hessian W.h.mat u x) v v ≤ C * bil (W.h.mat x) v v := by
  obtain ⟨B, sub, r⟩ := h.regularNear
  have g := h.good hy.1
  obtain ⟨t, ht⟩ := g.exists_time
  let e := M.chart y
  let G := M.inChart W.h.mat e ∘ e
  let H := M.inChart (M.hessian W.h.mat u) e ∘ e
  have m := M.mem y
  have cg : ContinuousAt G y :=
    ((h.isMetricAt hy.1).chart m).contDiffAt.continuousAt.comp (e.continuousAt m)
  have ch : ContinuousAt H y :=
    ((ambient_tensors (r.of_le (by decide)) (sub hy.1) cu).1 y m).continuousAt.comp
      (e.continuousAt m)
  have y0 : G y = W.h.mat y := M.inChart_center ..
  have ev := small_chart (T := t) cg ch (h.cdNear.cdAt hy.1).continuousAt hy.2
    (by rw [y0]; exact fun _ => g.perp_pos (g.neg ht)) cp
  have ty : bil (G y) t t < 0 := y0.symm ▸ g.neg ht
  filter_upwards [ev, e.open_source.mem_nhds m,
    (cg.bil continuousAt_const continuousAt_const).eventually (eventually_lt_nhds ty)]
    with x est hx neg
  obtain ⟨T, et⟩ := mulVec_surjective_iff_det_ne.mpr ((M.isChart y).det_jac_ne hx) t
  refine ⟨T, ?_, fun v => ?_⟩
  · rw [← Mfd.bil_inChart (M.isChart y) hx, et]; exact neg
  · rw [← Mfd.bil_inChart (M.isChart y) hx W.h.mat T v, et,
      ← Mfd.bil_inChart (M.isChart y) hx W.h.mat v v,
      ← Mfd.bil_inChart (M.isChart y) hx (M.hessian _ _)]
    exact est _

lemma hess_symm [CurvatureAPI] {g : M → Mat 4 4}
    (m : M.IsMetricAt 1 g y) (c : CdAt M line 2 u y) (v w : V 4) :
    bil (M.hessian g u y) v w = bil (M.hessian g u y) w v := by
  have a := c.linear_target _ (M.mem y)
  rw [Mfd.hessian, Coord.bil_hessian a, Coord.bil_hessian a,
    (a.isSymmSndFDerivAt (by simp)).eq, m.coord.christApply_symm]

lemma shift {g b : Mat 4 4} {k T : V 4} {c d : ℝ}
    (m : Lorentz g) (sym : ∀ v w, bil b v w = bil b w v)
    (hk : bil g k k = 0) (ne : k ≠ 0)
    (radical : ∀ v, bil g k v = 0 → bil b k v = 0)
    (ht : bil g T T < 0)
    (smallT : ∀ v, bil g T v = 0 → d * bil b v v ≤ c * bil g v v)
    {v : V 4} (hv : bil g k v = 0) :
    d * bil b v v ≤ c * bil g v v := by
  have hit : bil g T k ≠ 0 := fun z => (m.perp_pos ht z ne).ne hk.symm
  let r := -bil g T v / bil g T k
  have eq : bil g T (v + r • k) = 0 := by
    rw [bil_add_right, bil_smul_right, div_mul_cancel₀ _ hit, add_neg_cancel]
  have id (A : Mat 4 4) (e : bil A v k = bil A k v) (z : bil A k v = 0) (n : bil A k k = 0) :
      bil A v v = bil A (v + r • k) (v + r • k) := by
    rw [bil_add_left, bil_smul_left, bil_add_right, bil_add_right,
      bil_smul_right, bil_smul_right, e, z, n, mul_zero, add_zero, add_zero, mul_zero, add_zero]
  rw [id b (sym v k) (radical _ hv) (radical _ hk), id g (m.isSymm.bil_comm ..) hv hk]
  exact smallT _ eq

lemma scale (hy : 0 < W.Ω y) : W.h.mat y = W.Ω y ^ 2 • W.g.mat y := by
  have e : W.g.mat y = (W.Ω y ^ 2)⁻¹ • W.h.mat y :=
    congrArg Cone.g (g_cone hy)
  rw [e, smul_smul, mul_inv_cancel₀ (pow_pos hy _).ne', one_smul]

lemma of_tensor [ConnectAPI] (reg : Reg M 2) {g : Lor M} {p : Tangent M}
    (c : CdAt M line 2 u p.base) {r δ : ℝ} (hr : 0 < r) (hd : 0 < δ)
    (e : ∀ v, d M u p.base v = -r * bil (g.mat p.base) p.vec v)
    (b : ∀ v, bil (g.mat p.base) v v = 1 → bil (g.mat p.base) p.vec v = 0 →
      bil (M.hessian g.mat u p.base) v v ≤ -δ) :
    g.Barrier p u r δ := by
  refine ⟨c, hr, hd, e, fun f hf z unit ort => ?_⟩
  rw [← z] at c e b unit ort ⊢
  have eq : deriv (u ∘ f) =ᶠ[𝓝 0] fun t => d M u (f t) (vel M f t) := by
    filter_upwards [hf.continuousAt.eventually (c.eventually reg reg_line (by decide)),
      hf.eventually reg_line reg (by decide)] with t ct ft
    exact (hasDerivWithinAt_univ.mp (curve (ct.of_le (by decide))
      (ft.hasVelAt (by decide)).hasVelWithinAt)).deriv
  have d₁ := hasDerivWithinAt_univ.mp (curve_d c (hf.hasCovAt_accel g.mat))
  rw [(d₁.congr_of_eventuallyEq eq).deriv, e, neg_mul, ← sub_eq_add_neg]
  exact sub_le_sub_right (b _ unit ort) _

lemma point_barrier [CurvatureAPI] [ConformalAPI] [ConnectAPI] (h : W.Local 30 U)
    {p : Tangent M} (hp : p.base ∈ interior U) (n : p.vec ≠ 0) (k : W.h.normSq p = 0)
    (c : CdAt M line 2 u p.base) {r L : ℝ} (pr : 0 < r) (lp : 0 < L)
    (pol : ∀ v, d M u p.base v = -r * bil (W.h.mat p.base) p.vec v)
    (rad : ∀ v, bil (W.h.mat p.base) p.vec v = 0 →
      bil (M.hessian W.h.mat u p.base) p.vec v = 0)
    (dom : L < d M u p.base (M.gradUp W.h.mat W.Ω p.base)) {T : V 4}
    (ht : bil (W.h.mat p.base) T T < 0)
    (smallT : ∀ v, bil (W.h.mat p.base) T v = 0 →
      W.Ω p.base * bil (M.hessian W.h.mat u p.base) v v ≤ L/2 * bil (W.h.mat p.base) v v) :
    W.g.Barrier p u (r * W.Ω p.base ^ 2) (W.Ω p.base * (L/2)) := by
  have x := interior_subset hp
  have z := h.pos hp
  have z2 := pow_pos z 2
  refine of_tensor h.reg₂ c (mul_pos pr z2) (mul_pos z (half_pos lp)) (fun v => ?_) ?_
  · rw [pol, scale z, smul_bil, ← mul_assoc, neg_mul]
  intro v unit ort
  have orth : bil (W.h.mat p.base) p.vec v = 0 := by rw [scale z, smul_bil, ort, mul_zero]
  have un : bil (W.h.mat p.base) v v = W.Ω p.base ^ 2 := by rw [scale z, smul_bil, unit, mul_one]
  have m := (h.isMetricAt x).of_le h.one_le
  have est := shift (h.good x).toLorentz (hess_symm m c) k n rad ht smallT orth
  rw [un] at est
  apply (mul_le_mul_iff_right₀ z).mp
  rw [conformal m ((h.phys.isMetricAt hp).of_le h.one_le)
    ((h.cdNear.cdAt x).of_le h.one_le) z.ne'
    (mem_of_superset (isOpen_interior.mem_nhds hp) fun _ hy => scale (h.pos hy)) c,
    pol v, orth, mul_zero, mul_zero, add_zero, un]
  linarith only [est, mul_lt_mul_of_pos_left dom z2]

/-- Terminal barrier for a prompt ray landing at contact. -/
lemma Segment.barrier [GeoAPI] [PathCalc] [ConnectAPI] [ParallelAPI] [CurvatureAPI]
    [ConformalAPI] (s : Segment W U S γ) (c : Contact W U S (γ 1).base) :
    ∃ t ∈ I, ∃ u r δ, W.g.Barrier (γ t) u r δ ∧
      ∀ᶠ y in 𝓝 (γ t).base, y ∈ W.h.future U S → u (γ t).base ≤ u y := by
  obtain ⟨u, a⟩ := s.arrival c
  obtain ⟨L, lp, dom⟩ := s.dominance a
  have est := s.lim_base.eventually (small s.reg s.face a.cd (half_pos lp))
  obtain ⟨t, ⟨T, ht, e⟩, ⟨⟨r, pr, pol⟩, d⟩, rad, cu, m, i⟩ :=
    (est.and (dom.and ((s.radical a).and ((s.cd a).and (a.along.and late))))).exists
  have j : t ∈ J := Ioo_subset_Icc_self i
  exact ⟨_, i, u, _, _, point_barrier s.reg (s.phys _ i) (s.ne _ j) (s.null _ j) cu
    pr lp pol rad d ht e, m.2⟩

/-! ## Return along a physical affine parametrization -/

def Run (W : Wall M) (U S : Set M) (q p : Tangent M) (b : ℝ) : Prop :=
  W.g.IsCausal q ∧ q.vec ≠ 0 ∧ W.g.normSq q = 0 ∧
  W.g.Lives (interior U) q b ∧ W.g.flow (interior U) q b = p ∧
  q.base ∈ W.h.future U S

section Return

variable [GeoAPI] [ReshapeAPI] [PathCalc]

lemma Segment.trace (s : Segment W U S γ) {t : ℝ} (ht : t ∈ I) :
    ((γ 0).base ∈ interior U →
      ∃ q b, 0 < b ∧ Run W U S q (γ t) b ∧ q.base ∈ S) ∧
    (WallGeoAPI → (γ 0).base ∈ W.face U →
      ∀ b, 0 < b → ∃ q, Run W U S q (γ t) b) := by
  let B := interior U
  let p := γ t
  let L := W.g.life B p
  let K := W.h.life B p
  have g := s.reg.phys.of_le (by decide : (2 : ℕ∞ω) ≤ 30)
  have h := s.reg.regular.of_le (by decide : (2 : ℕ∞ω) ≤ 30)
  have hp := s.phys _ ht
  have j := Ioo_subset_Icc_self ht
  have null : W.g.normSq p = 0 := by
    have k := s.null _ j
    rw [normSq, scale (s.reg.pos hp), smul_bil] at k
    exact (mul_eq_zero.mp k).resolve_left (pow_pos (s.reg.pos hp) 2).ne'
  have ne := s.ne _ j
  have pc : W.g.IsCausal p := by rw [IsCausal, W.g_causal]; exact s.causal _ j
  obtain ⟨f, fz, mo, image, eq⟩ := g.conformal_null h W.Ω
    (fun x hx => (s.reg.cdNear.cdAt (interior_subset hx)).of_le s.reg.one_le)
    (fun _ => s.reg.pos) (fun _ hx => scale (s.reg.pos hx)) hp null
  have z : (0 : ℝ) ∈ L := g.lives_zero hp
  have maps : MapsTo f L K := fun _ hx => image.le ⟨_, hx, rfl⟩
  obtain ⟨A, sub, r⟩ := s.reg.regularNear
  have eval (b : ℝ) (hb : W.h.Lives B p b) (m : b + t ∈ J) :
      W.h.flow B p b = γ (b+t) := by
    have hr := r.of_le (by decide : (2 : ℕ∞ω) ≤ 30)
    have e := s.geo.flow_sub hr (fun x hx => sub (s.mem _ hx)) (ordConnected_Icc.uIcc_subset j m)
    rw [add_sub_cancel_right] at e
    exact (hb.flow_mono hr (interior_subset.trans sub)).symm.trans e
  have val (a : ℝ) (ha : a ∈ L) (m : f a + t ∈ J) :
      (W.g.flow B p a).base = (γ (f a + t)).base :=
    (congrArg Tangent.base (eq a ha).2).trans (by
      rw [Tangent.smul_base]; exact congrArg Tangent.base (eval _ (maps ha) m))
  have run (a : ℝ) (ha : W.g.Lives B p a) (m : f a + t ∈ J) :
      Run W U S (W.g.flow B p a) p (-a) :=
    ⟨ha.isCausal g pc, ha.flow_vec_ne_zero g ne, (ha.normSq_flow g).trans null, ha.back g,
      ha.flow_back g, (val _ ha m).symm ▸ ⟨_, s.start, s.causal_pair j0 m m.1⟩⟩
  have contains (x : ℝ) (hx : x ∈ J) (i : x ≤ t) (mx : (γ x).base ∈ B) :
      x - t ∈ f '' L := by
    have sub := ordConnected_Icc.uIcc_subset j hx
    refine image.ge ((s.geo.mono sub).lives ?_ subset_rfl)
    intro y hy
    rw [uIcc_of_ge i] at hy
    rcases hy.1.eq_or_lt with rfl | l
    · exact mx
    · exact s.phys y ⟨hx.1.trans_lt l, hy.2.trans_lt ht.2⟩
  constructor
  · intro ini
    obtain ⟨a, ma, ea⟩ := contains 0 j0 j.1 ini
    have lt : f a < f 0 := by rw [ea, fz]; exact sub_neg.mpr ht.1
    have e : f a + t = 0 := by rw [ea, sub_add_cancel]
    have m : f a + t ∈ J := by rw [e]; exact j0
    refine ⟨_, _, neg_pos.mpr ((mo.lt_iff_lt ma z).mp lt), run a ma m, ?_⟩
    rw [val a ma m, e]
    exact s.start
  · intro _ ini
    have lo (a) (ha : a ∈ L) : 0 ≤ f a + t := by
      by_contra! bad
      have ma : W.h.Lives B p (f a) := maps ha
      have l := ma.of_mem (Icc_subset_uIcc' ⟨(lt_sub_iff_add_lt.mpr bad).le,
        (sub_nonpos.mpr ht.1.le)⟩)
      have e := eval _ l (by rw [sub_add_cancel]; exact j0)
      rw [sub_add_cancel] at e
      have i : (γ 0).base ∈ B := e ▸ (show (W.h.flow B p _).base ∈ B from l.pos_mem)
      exact (s.reg.pos i).ne' ini.2
    have m (a) (ha : a ∈ L) (ha' : a ≤ 0) : f a + t ∈ J :=
      ⟨lo a ha, (add_le_of_nonpos_left ((mo.monotoneOn ha z ha').trans_eq fz)).trans j.2⟩
    have lm : ∀ᶠ a in lowerEnd L, a ∈ L ∧ f a + t ∈ J :=
      ((lowerEnd_mem L).and (lowerEnd_ge z)).mono fun a i => ⟨i.1, m a i.1 i.2⟩
    have lt : Tendsto (fun a => f a + t) (lowerEnd L) (𝓝[J] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_order.2 ⟨fun _ h =>
        lm.mono fun a i => h.trans_le i.2.1, ?_⟩, lm.mono fun _ i => i.2⟩
      intro b hb
      obtain ⟨x, hx, hx'⟩ := exists_between (lt_min ht.1 hb)
      obtain ⟨i, j⟩ := lt_min_iff.mp hx'
      have xi := show x ∈ I from ⟨hx, i.trans ht.2⟩
      obtain ⟨u, hu, eu⟩ := contains x (Ioo_subset_Icc_self xi) i.le (s.phys _ xi)
      filter_upwards [lowerEnd_mem L, lowerEnd_ge hu] with a ha h
      exact (le_sub_iff_add_le.mp ((mo.monotoneOn ha hu h).trans_eq eu)).trans_lt j
    have endpt : Tendsto (W.g.pos B p) (lowerEnd L) (𝓝 (γ 0).base) :=
      ((Tangent.continuous_base.tendsto _).comp ((s.geo.continuousOn _ j0).tendsto.comp lt)).congr'
        (lm.mono fun _ i => (val _ i.1 i.2).symm)
    have all := (WallGeoAPI.lower s.reg.toDirichlet ne null.le hp isOpen_interior
      subset_rfl ini endpt).2
    intro b hb
    have nb := neg_nonpos.mpr hb.le
    exact ⟨_, by simpa only [neg_neg] using run (-b) (all nb) (m _ (all nb) nb)⟩

end Return

lemma up {x y : M} (p : W.g.Causal (interior U) x y) : W.h.Causal U x y :=
  (p.change (h := W.h) (by rw [g_causal]; exact fun _ _ _ => id)).mono interior_subset

lemma vert {a b : ℝ} (p : sph 2) (e : a ≤ b) : cylLE (a, p) (b, p) := by
  change Real.arccos (p.1 ⬝ᵥ p.1) ≤ b - a
  rw [p.2, Real.arccos_one]
  exact sub_nonneg.mpr e

variable [PathCalc] [CausalAPI]

lemma Contact.segment (c : Contact W U S y) (h : W.Local 30 U)
    (hy : y ∈ W.face U) (fy : y ∈ W.h.future U S)
    (no : ∀ x ∈ S, x ∈ W.face U → ¬ cylLE (W.mark x) (W.mark y)) :
    ∃ γ, Segment W U S γ ∧ (γ 1).base = y := by
  obtain ⟨x, hx, xy⟩ := fy
  have ne : x ≠ y := by
    rintro rfl
    exact no x hx hy (vert _ le_rfl)
  obtain ⟨γ, g, rfl, rfl⟩ := h.exists_nullSegment (by decide) xy (c.prompt h hx) ne
  rcases h.nullSegment_cases (by decide) g with ⟨m, le⟩ | ⟨p, -, t⟩
  · exact (no _ hx (m _ j0) le).elim
  · exact ⟨γ, ⟨g, h, hx, p, hy, t hy⟩, rfl⟩

omit [PathCalc] in
/-- For compact S in a development there is always a relative boundary point of the
part of the face reached by S, unless that part is empty. -/
lemma boundary {σ : V 3 → M} (h : W.Dev U σ)
    (ck : IsCompact S) (sub : S ⊆ U) (hy : y ∈ W.face U) (fy : y ∈ W.h.future U S) :
    ∃ x ∈ W.face U, x ∈ W.h.future U S ∧ W.h.future U S ∉ 𝓝[W.face U] x := by
  have d := h.whole.gh.diamond ck sub isCompact_singleton (singleton_subset_iff.mpr hy.1)
  have d' : IsCompact (W.h.future U S ∩ W.h.past U {y} ∩ W.face U) := by
    rw [h.face_eq, ← inter_sdiff_assoc, inter_eq_self_of_subset_left
      (inter_subset_left.trans future_subset)]
    exact d.diff isOpen_interior
  obtain ⟨x, ⟨⟨fx, px⟩, hx⟩, min⟩ := d'.exists_isMinOn
    ⟨y, ⟨fy, y, rfl, .refl hy.1⟩, hy⟩
    ((h.cd_mark.continuousOn.mono inter_subset_right).fst)
  refine ⟨x, hx, fx, fun nh => ?_⟩
  obtain ⟨_, f, par, hp, ep⟩ := h.through hx
  let q (t : ℝ) : cyl := (t, (W.mark x).2)
  have t : Tendsto q (𝓝[<] (W.mark x).1) (𝓝 (W.mark x)) :=
    (tendsto_id.prodMk_nhds tendsto_const_nhds).mono_left nhdsWithin_le_nhds
  have m := par.isOpen.eventually_mem hp
  have lim : Tendsto f (𝓝 (W.mark x)) (𝓝[W.face U] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa only [ep] using (par.cdAt hp).continuousAt.tendsto,
      m.mono par.maps⟩
  obtain ⟨a, lt, ma, fa⟩ := (eventually_mem_nhdsWithin.and
    ((t.eventually m).and (t.eventually (lim.eventually (eventually_mem_set.mpr nh))))).exists
  have ha := par.maps ma
  have l : a < (W.mark x).1 := lt
  have c := h.whole.causal_of_cylLE ha hx (by rw [par.mark _ ma]; exact vert _ l.le)
  have le : (W.mark x).1 ≤ (W.mark (f (q a))).1 := min ⟨⟨fa, c.mem_past px⟩, ha⟩
  rw [par.mark _ ma] at le
  exact l.not_ge le

variable [GeoAPI] [ConnectAPI] [ParallelAPI] [CurvatureAPI] [ConformalAPI]
  [ReshapeAPI]

section
variable [Cau.VarEinAPI]

lemma trap {σ : V 3 → M} (h : W.Dev U σ)
    (ht : W.g.TrapSet (interior U) S) (hy : y ∈ W.face U) (fy : y ∈ W.h.future U S) : False := by
  have sub := ht.subset.trans interior_subset
  obtain ⟨x, hx, fx, bd⟩ := boundary h ht.compact sub hy fy
  have cl := h.whole.gh.relClosed_future ht.compact sub
  have lo : W.Local 30 U := h.toLocal.of_le (by decide) (by decide)
  obtain ⟨z, hz, fz, c⟩ := (contact lo hx fx bd (eventually_mem_nhdsWithin.mono
    fun _ hz cz => cl ⟨hz.1, closure_mono inter_subset_right cz⟩)).exists
  obtain ⟨γ, s, rfl⟩ := c.segment lo hz fz (fun _ mx hx _ =>
    (h.pos (ht.subset mx)).ne' hx.2)
  obtain ⟨t, i, u, r, δ, bar, low⟩ := s.barrier c
  obtain ⟨q, b, pb, ⟨qc, ne, n, l, e, -⟩, qs⟩ := (s.trace i).1 (ht.subset s.start)
  rw [← e] at bar low
  refine Cau.VarEinAPI.trap_barrier_false h.phys h.einstein.ricci ht qs qc ne n pb.le l bar ?_
  filter_upwards [low] with _ m ⟨x, hx, xy⟩
  exact m ⟨_, hx, up xy⟩

public theorem shadeAPI : ShadeAPI where
  hidden hd ht := by
    rw [disjoint_left]
    rintro _ mx ⟨_, hy, c⟩
    exact trap hd (Cau.VarEinAPI.surface_traps hd.phys ht) hy ⟨_, mx, c⟩

end

public theorem delayFiniteAPI [w : WallGeoAPI] [Cau.VarFiniteAPI] : DelayFiniteAPI where
  open_shortcut₃₀ {M W U} h {x y} hx hy hc hn hcl := by
    have n : ∀ᶠ z in 𝓝 (W.mark y), ¬ cylLE (W.mark x) z := by
      simp only [cylLE, not_le] at hn ⊢
      exact (continuousAt_fst.sub continuousAt_const).eventually_lt
        (continuousAt_const.dotProduct (continuous_subtype_val.continuousAt.comp
          continuousAt_snd)).arccos hn
    by_contra no
    have fy : y ∈ W.h.future U {x} := ⟨_, rfl, hc⟩
    have bd : W.h.future U {x} ∉ 𝓝[W.face U] y :=
      fun b => no (mem_of_superset b (by rintro _ ⟨_, rfl, c⟩; exact c))
    have cf := contact h hy fy bd (hcl.mono fun _ i cz => ⟨_, rfl, i cz⟩)
    obtain ⟨z, ⟨hz, fz, c⟩, nz⟩ := (cf.and_eventually
      ((h.cd_mark.continuousOn _ hy).eventually n)).exists
    obtain ⟨γ, s, rfl⟩ := c.segment h hz fz (by rintro _ rfl _; exact nz)
    obtain ⟨t, i, u, r, δ, bar, low⟩ := s.barrier c
    have ini : (γ 0).base = x := s.start
    obtain ⟨b, big⟩ := exists_gt (r/δ)
    have pos : 0 < b := (div_pos bar.r_pos bar.δ_pos).trans big
    obtain ⟨q, qc, ne, n0, l, e, fq⟩ := (s.trace i).2 w (ini.symm ▸ hx) b pos
    rw [← e] at bar low
    apply ((div_lt_iff₀' bar.δ_pos).mp big).not_ge
    refine Cau.VarFiniteAPI.point_barrier (h.phys.of_le (by decide))
      h.einstein.ricci l.base_mem qc ne n0 pos l bar ?_
    exact low.mono fun _ m p => m ((up p).mem_future fq)

end

public theorem delayAPI [DelayFiniteAPI] : DelayAPI where
  open_shortcut h := (h.of_le (l := 30) (by decide) (by decide)).open_shortcut₃₀

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Wall.Terminal.shadeAPI SmoothBranching.ADS.Wall.Terminal.delayAPI
  SmoothBranching.ADS.Wall.Terminal.delayFiniteAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall.Terminal
