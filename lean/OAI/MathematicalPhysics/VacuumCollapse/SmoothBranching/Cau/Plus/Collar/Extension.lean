module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Plus.Collar.Blaze
public import Mathlib.Analysis.Calculus.FDeriv.Extend

/-!
# Comparing collars: extension

We package the comparison argument into two steps:

* `Match`: the comparison map extends continuously up to the boundary (on
  some relatively open subset S of the sky collar), onto the comparison
  collar, with the right limits for the derivative and conformal ratio.
  This is built using the ray pins in `Blaze`.
* Given such extension we prove it is one-to-one and C¹ up to the
  boundary in both directions, using connectedness and the mean-value
  theorem. Also the conformal identity and generator scaling.

We finish the comparison by proving the transport and affine conditions.

MAIN: `Setting.canonical`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Plus.Collar

set_option autoImplicit false

@[expose] public section

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter Asymptotics
open scoped _root_.Matrix Matrix.Norms.Elementwise _root_.ContDiff Topology
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

variable {N X : Mfd 4}

variable {a : Collar N} {c : Collar X}
  {e : CoordChart N} {d : CoordChart X}
  {S : Set N} {f : N → X} {i : X → N} {r : N → ℝ}
  {x : N} {y : X}

/-- Jacobian (interior) expressed in charts. -/
def mx (N X : Mfd 4) (f : N → X) (e : CoordChart N) (d : CoordChart X) (x : N) : Mat 4 4 :=
  jac X (flat 4) d (f x) * jac N X f x * (jac N (flat 4) e x)⁻¹

def DerivativeLimit (a : Collar N) (X : Mfd 4) (f : N → X) (x : N) : Prop :=
  ∀ ⦃e : CoordChart N⦄ ⦃d : CoordChart X⦄, IsChart N 1 e → IsChart X 1 d →
    x ∈ e.source → f x ∈ d.source → ∃ B, Tendsto (mx N X f e d) (𝓝[a.P] x) (𝓝 B)

/-- Data for a match extending i⁻¹. -/
structure Match (a : Collar N) (c : Collar X) (i : X → N) (S : Set N)
    (f : N → X) (r : N → ℝ) : Prop where
  left : a.Good
  right : c.Good
  subset : S ⊆ a.D
  nhds : ∀ ⦃x⦄, x ∈ S → S ∈ 𝓝[a.D] x
  maps : MapsTo f S c.D
  onto : SurjOn f S c.D
  mem : ∀ ⦃x⦄, x ∈ S → (f x ∈ c.P ↔ x ∈ a.P)
  inv_left : LeftInvOn i f (S ∩ a.P)
  ci : ∀ ⦃y⦄, y ∈ c.P → CdAt X N 1 i y
  cf : ∀ ⦃x⦄, x ∈ S → x ∈ a.P → CdAt N X 1 f x
  lim : ∀ ⦃x⦄, x ∈ S → Tendsto f (𝓝[a.P] x) (𝓝 (f x))
  derivative : ∀ ⦃x⦄, x ∈ S → x ∈ a.face → DerivativeLimit a X f x
  pos : ∀ ⦃x⦄, x ∈ S → 0 < r x
  lim_ratio : ∀ ⦃x⦄, x ∈ S → Tendsto r (𝓝[a.P] x) (𝓝 (r x))
  ratio : ∀ ⦃x⦄, x ∈ S → c.Ω (f x) = r x * a.Ω x
  iso : ∀ ⦃x⦄, x ∈ S → x ∈ a.P →
    (jac N X f x)ᵀ * c.g.mat (f x) * jac N X f x = a.g.mat x

/-! ## Calculation of coordinate derivatives -/

lemma mx_vel (he : IsChart N 1 e) (f : N → X) (d : CoordChart X)
    {p : Tangent N} (hb : p.base ∈ e.source) :
    mx N X f e d p.base *ᵥ vel e p = vel d (tangentMap N X f p) := by
  rw [mx, ← Matrix.mulVec_mulVec, vel, Tangent.coord,
    inv_mulVec_mulVec₀ (he.det_jac_ne hb), ← Matrix.mulVec_mulVec]
  rfl

lemma mx_deriv (he : IsChart N 1 e) (hd : IsChart X 1 d)
    {z} (hz : z ∈ e.target) (hd' : f (e.symm z) ∈ d.source)
    (hf : CdAt N X 1 f (e.symm z)) :
    HasFDerivAt (d ∘ f ∘ e.symm) (matCL 4 4 (mx N X f e d (e.symm z))) z := by
  rw [mx, ← he.jac_symm (e.map_target hz), e.right_inv hz]
  have t := ((((hd.cdAt hd').hasJacAt le_rfl).comp _
    (hf.hasJacAt le_rfl)).comp (M := flat 4) z ((he.symm_cdAt hz).hasJacAt le_rfl))
  exact hasJacAt_flat_iff.mp t

lemma mx_deriv_center (he : IsChart N 1 e) (hd : IsChart X 1 d)
    (hb : x ∈ e.source) (hd' : f x ∈ d.source) (hf : CdAt N X 1 f x) :
    HasFDerivAt (d ∘ f ∘ e.symm) (matCL 4 4 (mx N X f e d x)) (e x) := by
  have := mx_deriv (f := f) he hd (e.map_source hb)
  rw [e.left_inv hb] at this
  exact this hd' hf

lemma mx_cont (he : IsChart N 1 e) (hd : IsChart X 1 d)
    (hb : x ∈ e.source) (hd' : f x ∈ d.source) (hf : CdAt N X 1 f x) :
    ContinuousAt (mx N X f e d) x := by
  have hz := ((cdAt_iff he hd hb hd').mp hf).2
  have t := ((matCL 4 4).symm.continuous.continuousAt.tendsto.comp
    ((hz.continuousAt_fderiv one_ne_zero).tendsto.comp (e.continuousAt hb).tendsto))
  rw [(mx_deriv_center he hd hb hd' hf).fderiv, ContinuousLinearEquiv.symm_apply_apply] at t
  refine t.congr' ?_
  filter_upwards [e.open_source.eventually_mem hb,
    hf.continuousAt.tendsto.eventually (d.open_source.eventually_mem hd'),
    hf.eventually N.reg_one X.reg_one (by decide)] with x hb hd' hf
  rw [Function.comp_apply, Function.comp_apply, (mx_deriv_center he hd hb hd' hf).fderiv,
    ContinuousLinearEquiv.symm_apply_apply]

lemma derivativeLimit_of_cdAt (hf : CdAt N X 1 f x) : DerivativeLimit a X f x :=
  fun _ _ he hd hb hd' => ⟨_, (mx_cont he hd hb hd' hf).continuousWithinAt⟩

/-! ## Through the boundary -/

lemma extend_cont {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] [RegularSpace F]
    {U T : Set E} {f g : E → F} (hs : T ⊆ closure U)
    (h : ∀ x ∈ T, Tendsto g (𝓝[U] x) (𝓝 (f x))) :
    ContinuousOn f T := by
  intro x hx A hA
  obtain ⟨B, ⟨hb, hc⟩, hs'⟩ := (closed_nhds_basis (f x)).mem_iff.mp hA
  rw [mem_map]
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (mem_nhdsWithin_iff_eventually.mp (h x hx hb)).eventually_nhds] with y hy hm
  have : (𝓝[U] y).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hs hy)
  exact hs' (hc.mem_of_tendsto (h y hy) (mem_nhdsWithin_iff_eventually.mpr hm))

lemma Good.extend_cont (ha : a.Good) {F : Type*} [TopologicalSpace F] [RegularSpace F]
    {f g : N → F} (hs : S ⊆ a.D)
    (h : ∀ x ∈ S, Tendsto g (𝓝[a.P] x) (𝓝 (f x))) :
    ContinuousOn f S :=
  Collar.extend_cont (fun _ hx => ha.dense (hs hx)) h

private lemma extend_model {U : Set (V 4)} {f : V 4 → V 4}
    (ho : IsOpen U) (hv : Convex ℝ U) (hu : UniqueDiffOn ℝ (closure U))
    (hc : ContinuousOn f (closure U)) (hd : DifferentiableOn ℝ f U)
    (lim : ∀ z ∈ closure U, ∃ A, Tendsto (fderiv ℝ f) (𝓝[U] z) (𝓝 A)) :
    ContDiffOn ℝ 1 f (closure U) := by
  have step (z) (hz : z ∈ closure U) : DifferentiableWithinAt ℝ f (closure U) z ∧
      Tendsto (fderiv ℝ f) (𝓝[U] z) (𝓝 (fderivWithin ℝ f (closure U) z)) := by
    obtain ⟨_, ht⟩ := lim z hz
    have he := hasFDerivWithinAt_closure_of_tendsto_fderiv hd hv ho
      (fun _ hy => (hc _ hy).mono subset_closure) ht
    rw [he.fderivWithin (hu z hz)]
    exact ⟨he.differentiableWithinAt, ht⟩
  rw [← zero_add (1:ℕ∞ω), contDiffOn_succ_iff_fderivWithin hu, contDiffOn_zero]
  exact ⟨fun z hz => (step z hz).1, fun h => ((by decide : (0:ℕ∞ω) ≠ ω) h).elim,
    extend_cont Subset.rfl (fun z hz => (step z hz).2)⟩

lemma Good.extend_cd (ha : a.Good)
    (hs : S ⊆ a.D) (ho : ∀ ⦃x⦄, x ∈ S → S ∈ 𝓝[a.D] x)
    (hc : ContinuousOn f S)
    (hf : ∀ ⦃x⦄, x ∈ S → x ∈ a.P → CdAt N X 1 f x)
    (lim : ∀ ⦃x⦄, x ∈ S → DerivativeLimit a X f x) :
    CdOn N X 1 f S := by
  intro x hx
  let d := X.chart (f x)
  have hm : S ∩ f ⁻¹' d.source ∈ 𝓝[a.D] x :=
    inter_mem (ho hx) (((hc _ hx).mono_of_mem_nhdsWithin (ho hx))
      (d.open_source.mem_nhds (X.mem _)))
  obtain ⟨e, U, b, hb⟩ := ha.box (hs hx) hm
  have hd : IsChart X 1 d := X.isChart _
  have der {z} (hz : z ∈ U) := mx_deriv b.chart hd (b.target (subset_closure hz))
    (f := f) (hb (subset_closure hz)).2 (hf (hb (subset_closure hz)).1 (b.inner hz))
  have ext : ContDiffOn ℝ 1 (d ∘ f ∘ e.symm) (closure U) := by
    refine extend_model b.openU b.convex b.ud (d.continuousOn.comp
      (hc.comp (e.continuousOn_symm.mono b.target) (fun _ hz => (hb hz).1))
      (fun _ hz => (hb hz).2)) (fun _ hz => (der hz).differentiableAt.differentiableWithinAt) ?_
    intro z hz
    obtain ⟨_, t⟩ := lim (hb hz).1 b.chart hd (e.map_target (b.target hz)) (hb hz).2
    refine ⟨_, (((matCL 4 4).continuous.continuousAt.tendsto.comp t).comp
      ((e.continuousAt_symm (b.target hz)).continuousWithinAt.tendsto_nhdsWithin b.inner)).congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz using (der hz).fderiv.symm
  rw [cdWithinAt_iff b.chart hd b.source (X.mem _)]
  exact ⟨hc _ hx, (ext _ b.center).mono_of_mem_nhdsWithin
    (nhdsWithin_mono _ (preimage_mono hs) b.fullD)⟩

namespace Match

variable (m : a.Match c i S f r)
include m

lemma limit (hx : x ∈ S) : DerivativeLimit a X f x := by
  rcases cases_mem (m.subset hx) with hp|hb
  · exact derivativeLimit_of_cdAt (m.cf hx hp)
  exact m.derivative hx hb

lemma cont : ContinuousOn f S :=
  m.left.extend_cont m.subset fun _ hx => m.lim hx

lemma continuous : ContinuousOn r S :=
  m.left.extend_cont m.subset fun _ hx => m.lim_ratio hx

lemma cd : CdOn N X 1 f S :=
  m.left.extend_cd m.subset m.nhds m.cont m.cf (fun _ hx => m.limit hx)

lemma nhdsP (hx : x ∈ S) : S ∈ 𝓝[a.P] x := nhdsWithin_mono x m.left.subset (m.nhds hx)

lemma nhds_of_phys (hx : x ∈ S) (hp : x ∈ a.P) : S ∈ 𝓝 x := by
  simpa only [nhdsWithin_eq_nhds.mpr (m.left.regular.isOpen.mem_nhds hp)] using m.nhdsP hx

lemma uniqueJac : UniqueJacOn N S :=
  fun _ hx => (m.left.uniqueJac _ (m.subset hx)).mono_of_mem_nhdsWithin (m.nhds hx)

lemma ud (he : IsChart N 1 e) : UniqueDiffOn ℝ (e.symm ⁻¹' S ∩ e.target) := by
  intro z hz
  have hu := m.left.ud_inner he (m.subset hz.1) (e.map_target hz.2)
  rw [e.right_inv hz.2] at hu
  exact hu.mono_nhds (nhdsWithin_le_iff.mpr (inter_mem
    (((e.continuousAt_symm hz.2).continuousWithinAt.tendsto_nhdsWithin (mapsTo_preimage ..))
      (m.nhdsP hz.1)) (mem_nhdsWithin_of_mem_nhds (e.open_target.mem_nhds hz.2))))

lemma limit_center (hx : x ∈ S) :
    Tendsto (mx N X f (N.chart x) (X.chart (f x))) (𝓝[a.P] x)
      (𝓝 (jacWithin N X f S x)) := by
  let e := N.chart x
  let d := X.chart (f x)
  let T := e.symm ⁻¹' S ∩ e.target
  have mem {x} (hx : x ∈ S) (hb : x ∈ e.source) : e x ∈ T :=
    ⟨by rwa [mem_preimage, e.left_inv hb], e.map_source hb⟩
  have hu := m.ud (N.isChart x)
  have hT := mem hx (N.mem x)
  let p := d ∘ f ∘ e.symm
  have cd : ContDiffWithinAt ℝ 1 p T (e x) :=
    ((m.cd x hx).2 _ _ (N.mem x) (X.mem _)).mono inter_subset_left
  have eb : e.source ∈ 𝓝[a.P] x := mem_nhdsWithin_of_mem_nhds (e.open_source.mem_nhds (N.mem x))
  have te : Tendsto e (𝓝[a.P] x) (𝓝[T] (e x)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(e.continuousAt (N.mem _)).continuousWithinAt, ?_⟩
    filter_upwards [m.nhdsP hx, eb] with z hz hb using mem hz hb
  have t := (matCL 4 4).symm.continuous.continuousAt.tendsto.comp
    ((cd.continuousWithinAt_fderivWithin hu one_ne_zero hT).tendsto.comp te)
  have eq : fderivWithin ℝ p T (e x) = matCL 4 4 (jacWithin N X f S x) :=
    (((m.cd x hx).hasJacWithinAt le_rfl).2.mono inter_subset_left).fderivWithin (hu _ hT)
  rw [eq, ContinuousLinearEquiv.symm_apply_apply] at t
  refine t.congr' ?_
  filter_upwards [m.nhdsP hx, self_mem_nhdsWithin, eb,
    m.lim hx (d.open_source.mem_nhds (X.mem _))] with z hz hp hb hd'
  have eq : fderivWithin ℝ p T (e z) = matCL 4 4 (mx N X f e d z) :=
    (mx_deriv_center (N.isChart x) (X.isChart _) hb hd'
      (m.cf hz hp)).hasFDerivWithinAt.fderivWithin (hu _ (mem hz hb))
  rw [Function.comp_apply, Function.comp_apply, eq, ContinuousLinearEquiv.symm_apply_apply]

/-! ## Conformal identity -/

end Match

section
variable {k : ℕ}

lemma pull_det {A G H : Mat k k} {r : ℝ}
    (h : pull G A = r • H) (hn : H.det ≠ 0) (hr : r ≠ 0) : A.det ≠ 0 := by
  have ht : (pull G A).det ≠ 0 := by
    rw [h, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hr) hn
  rw [pull, Matrix.det_mul] at ht
  exact (mul_ne_zero_iff.mp ht).2

lemma pull_H (a : Collar N) (he : IsChart N 1 e) (hb : x ∈ e.source) :
    pull (a.H e (e x)) (jac N (flat 4) e x) = a.h.mat x :=
  congrArg Cone.g ((a.h.isoEmb_chart₁ he).cone x hb)

lemma H_center (a : Collar N) (x : N) :
    a.H (N.chart x) (N.chart x x) = a.h.mat x := by
  have eq := pull_H a (N.isChart x) (N.mem x)
  rwa [jac_chart, pull_one] at eq

end

namespace Match

variable (m : a.Match c i S f r)
include m

lemma conformal_inner (hx : x ∈ S) (hp : x ∈ a.P) :
    pull (c.h.mat (f x)) (jac N X f x) = r x ^ 2 • a.h.mat x := by
  rw [m.right.conformal _ ((m.mem hx).mpr hp), m.left.conformal _ hp, m.ratio hx,
    smul_pull, pull, m.iso hx hp, mul_pow, smul_smul]

lemma conformal_limit (hx : x ∈ S) (he : IsChart N 1 e) (hd : IsChart X 1 d)
    (hb : x ∈ e.source) (hd' : f x ∈ d.source) {B : Mat 4 4}
    (t : Tendsto (mx N X f e d) (𝓝[a.P] x) (𝓝 B)) :
    pull (c.H d (d (f x))) B = r x ^ 2 • a.H e (e x) := by
  have := m.left.neBot (m.subset hx)
  have ht : Tendsto id (𝓝[a.P] x) (𝓝 x) := tendsto_id.mono_left nhdsWithin_le_nhds
  have ha := m.left.tendsto_H he (m.subset hx) hb ht
    (mem_of_superset self_mem_nhdsWithin m.left.subset)
  have hc := m.right.tendsto_H hd (m.maps hx) hd' (m.lim hx)
    (mem_of_superset (m.nhdsP hx) m.maps)
  refine tendsto_nhds_unique_of_eventuallyEq ((t.matrix_transpose.matrix_mul hc).matrix_mul t)
    (((m.lim_ratio hx).pow 2).smul ha) ?_
  filter_upwards [ht (e.open_source.mem_nhds hb),
    m.lim hx (d.open_source.mem_nhds hd'), m.nhdsP hx, self_mem_nhdsWithin] with x hb hd' hx hp
  change pull _ _ = _
  rw [mx, pull_mul, pull_mul, pull_H c hd hd', m.conformal_inner hx hp,
    smul_pull, ← pull_H a he hb, ← pull_mul,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (he.det_jac_ne hb)), pull_one, id_eq]

lemma conformal (hx : x ∈ S) :
    pull (c.h.mat (f x)) (jacWithin N X f S x) = r x ^ 2 • a.h.mat x := by
  have hm := m.conformal_limit hx (N.isChart x) (X.isChart _) (N.mem x) (X.mem _)
    (m.limit_center hx)
  rwa [H_center, H_center] at hm

lemma det (hx : x ∈ S) : (jacWithin N X f S x).det ≠ 0 :=
  pull_det (m.conformal hx) (m.left.continuous.good _ (m.subset hx)).det_ne
    (pow_ne_zero _ (m.pos hx).ne')

/-! ## Inverse -/

lemma isolated (hx : x ∈ S) : ∀ᶠ z in 𝓝[S] x, f z = f x → z = x := by
  have hi := LinearMap.isClosedEmbedding_of_injective
    (f := (matCL 4 4 (jacWithin N X f S x)).toLinearMap)
    (LinearMap.ker_eq_bot.mpr (mulVec_injective_iff_det_ne.mpr (m.det hx)))
  have he := (((m.cd x hx).hasJacWithinAt le_rfl).2.isTheta_sub hi.isInducing).eq_zero_iff
  rw [eventually_nhdsWithin_iff] at he
  rw [eventually_nhdsWithin_iff]
  filter_upwards [((N.chart x).continuousAt (N.mem x)).tendsto.eventually he,
    (N.chart x).open_source.eventually_mem (N.mem x)] with z hz hb hm eq
  apply (N.chart x).injOn hb (N.mem x)
  refine sub_eq_zero.mp ((hz (by rwa [mem_preimage, (N.chart x).left_inv hb])).mp ?_)
  rw [inCharts, Function.comp_apply, Function.comp_apply, Function.comp_apply, Function.comp_apply,
    (N.chart x).left_inv hb, (N.chart x).left_inv (N.mem x), eq, sub_self]

lemma inner_inverse (hy : y ∈ c.P) : i y ∈ S ∩ a.P ∧ f (i y) = y := by
  obtain ⟨x, hx, rfl⟩ := m.onto (m.right.subset hy)
  have h : x ∈ S ∩ a.P := ⟨hx, (m.mem hx).mp hy⟩
  rw [m.inv_left h]
  exact ⟨h, rfl⟩

lemma inv_limit (hx : x ∈ S) : Tendsto i (𝓝[c.P] (f x)) (𝓝 x) := by
  intro U hU
  obtain ⟨K, hk, hc, hsub, hus⟩ := compact_near (m.left.closed_near (m.subset hx))
    (inter_mem (inter_mem (m.nhds hx) (mem_nhdsWithin_of_mem_nhds hU))
      ((nhdsWithin_le_iff.mpr (m.nhds hx)) (m.isolated hx)))
  obtain ⟨O, ho, hxo, hok⟩ := mem_nhdsWithin.mp hk
  have sep : (f '' (K \ O))ᶜ ∈ 𝓝 (f x) := by
    refine ((hc.diff ho).image_of_continuousOn
      (m.cont.mono (fun _ hz => (hus hz.1).1.1))).isClosed.isOpen_compl.mem_nhds ?_
    rintro ⟨z, hz, he⟩
    exact hz.2 ((hus hz.1).2 he ▸ hxo)
  obtain ⟨T, ht, hco, hp, hs⟩ := m.right.connected_basis (m.maps hx)
    (mem_nhdsWithin_of_mem_nhds sep)
  have hD : i '' T ⊆ a.D := image_subset_iff.mpr (fun _ hy =>
    m.subset (m.inner_inverse (hp hy)).1.1)
  have hhit : (i '' T ∩ O).Nonempty := by
    have t : Tendsto f (𝓝[a.P] x) (𝓝[c.P] (f x)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨m.lim hx, ?_⟩
      filter_upwards [m.nhdsP hx, self_mem_nhdsWithin] with z hz hp using (m.mem hz).mpr hp
    have := m.left.neBot (m.subset hx)
    obtain ⟨z, hz, hm, ho⟩ := Filter.nonempty_of_mem (inter_mem (show f ⁻¹' T ∈ 𝓝[a.P] x from t ht)
      (inter_mem (inter_mem (m.nhdsP hx) self_mem_nhdsWithin)
        (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hxo))))
    exact ⟨z, ⟨_, hz, m.inv_left hm⟩, ho⟩
  have sub : i '' T ⊆ O ∪ Kᶜ := by
    rintro _ ⟨y, hy, rfl⟩
    exact or_iff_not_imp_left.mpr fun hn hk =>
      hs hy ⟨_, ⟨hk, hn⟩, (m.inner_inverse (hp hy)).2⟩
  have conn := hco.image i (fun _ hy => (m.ci (hp hy)).continuousAt.continuousWithinAt)
  refine mem_of_superset (image_mem_map ht) ?_
  intro z hz
  suffices z ∈ K from (hus this).1.2
  by_contra hn
  obtain ⟨_, hw, ho, hk⟩ := conn O Kᶜ ho hc.isClosed.isOpen_compl sub hhit ⟨_, hz, hn⟩
  exact hk (hok ⟨ho, hD hw⟩)

lemma inj : InjOn f S := by
  intro x hx z hz eq
  have := m.right.neBot (m.maps hx)
  exact tendsto_nhds_unique (m.inv_limit hx) (eq.symm ▸ m.inv_limit hz)

variable {j : X → N}

lemma mx_inverse (he : IsChart N 1 e) (hd : IsChart X 1 d)
    (hy : y ∈ c.P) (hb : j y ∈ e.source) (hd' : y ∈ d.source)
    (hj : EqOn j i c.P) (cd : CdAt X N 1 j y) :
    (mx N X f e d (j y))⁻¹ = mx X N j d e y := by
  have hs : j y ∈ S ∩ a.P := hj hy ▸ (m.inner_inverse hy).1
  have eq : f ∘ j =ᶠ[𝓝 y] id := by
    filter_upwards [m.right.regular.isOpen.eventually_mem hy] with z hz
    exact (congrArg f (hj hz)).trans (m.inner_inverse hz).2
  have jac := jac_left_inv cd (m.cf hs.1 hs.2) eq
  apply Matrix.inv_eq_right_inv
  rw [mx, mx, show f (j y) = y from eq.self_of_nhds, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_right _ _
      (isUnit_iff_ne_zero.mpr (he.det_jac_ne hb)), Matrix.mul_assoc (SmoothBranching.jac X (flat 4) d y), jac,
    Matrix.mul_one, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hd.det_jac_ne hd'))]

lemma inverse [Nonempty N] :
    ∃ j, MapsTo j c.D S ∧ InvOn j f S c.D ∧ CdOn X N 1 j c.D ∧ EqOn j i c.P := by
  let j := Function.invFunOn f S
  have hinv : InvOn j f S c.D :=
    (show BijOn f S c.D from ⟨m.maps, m.inj, m.onto⟩).invOn_invFunOn
  have eq : EqOn j i c.P := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := m.onto (m.right.subset hy)
    rw [hinv.1 hx, m.inv_left ⟨hx, (m.mem hx).mp hy⟩]
  have cd {y} (hy : y ∈ c.P) : CdAt X N 1 j y :=
    (m.ci hy).congr_of_eventuallyEq ((m.right.regular.isOpen.eventually_mem hy).mono (fun _ h => eq h))
  have ht {y} (hy : y ∈ c.D) : Tendsto j (𝓝[c.P] y) (𝓝[a.P] (j y)) := by
    obtain ⟨x, hx, rfl⟩ := m.onto hy
    rw [hinv.1 hx]
    refine (tendsto_nhdsWithin_iff.mpr ⟨m.inv_limit hx,
      eventually_mem_nhdsWithin.mono (fun _ h => (m.inner_inverse h).1.2)⟩).congr'
        (eventually_mem_nhdsWithin.mono (fun _ h => (eq h).symm))
  refine ⟨j, ?_, hinv, m.right.extend_cd Subset.rfl (fun _ _ => self_mem_nhdsWithin)
    (m.right.extend_cont Subset.rfl fun _ hy => (ht hy).mono_right nhdsWithin_le_nhds)
      (fun _ _ hy => cd hy) ?_, eq⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := m.onto hy
    rwa [hinv.1 hx]
  · intro y hy d e hd he hd' hb
    obtain ⟨x, hx, rfl⟩ := m.onto hy
    have tj := ht hy
    rw [hinv.1 hx] at hb tj
    obtain ⟨B, t⟩ := m.limit hx he hd hb hd'
    have hn := pull_det (m.conformal_limit hx he hd hb hd' t)
      (m.left.H_Lorentz he (m.subset hx) hb).det_ne (pow_ne_zero _ (m.pos hx).ne')
    refine ⟨_, ((t.matrix_inv hn).comp tj).congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (d.open_source.mem_nhds hd'),
      tj (mem_nhdsWithin_of_mem_nhds (e.open_source.mem_nhds hb))] with y hy hd' hb
    exact m.mx_inverse he hd hy hb hd' eq (cd hy)

/-! ## Generator scaling -/

omit m in
private lemma times_zero {z : V 4} {U : Set (V 4)} {p : V 4 → V 1} {L : V 4 →L[ℝ] V 1}
    {r : V 4 → ℝ} {b : ℝ}
    (hp : HasFDerivWithinAt p L U z) (hz : p z = 0) (hr : Tendsto r (𝓝[U] z) (𝓝 b)) :
    HasFDerivWithinAt (fun w => r w • p w) (b • L) U z := by
  have ht := hr.sub_const b
  rw [sub_self] at ht
  have ho := ((isLittleO_one_iff ℝ).mpr ht).smul_isBigO hp.isBigO_sub
  simp only [one_smul] at ho
  rw [hasFDerivWithinAt_iff_isLittleO]
  refine ((hp.const_smul b).isLittleO.add ho).congr_left (fun w => ?_)
  rw [Pi.smul_apply, Pi.smul_apply, hz, smul_zero, smul_zero, sub_zero, sub_smul, sub_zero,
    sub_zero]
  abel

lemma d_ratio (hx : x ∈ S) (hb : x ∈ a.face) :
    jac X line c.Ω (f x) * jacWithin N X f S x = r x • jac N line a.Ω x := by
  have hc := ((m.right.cd _ (m.maps hx)).hasJacAt (by decide)).comp_hasJacWithinAt x
    ((m.cd x hx).hasJacWithinAt le_rfl)
  have ha : HasJacWithinAt N line _ _ S x :=
    ((m.left.cd _ hb.1).hasJacAt (by decide)).hasJacWithinAt
  have hz : inCharts N line a.Ω x (a.Ω x) (N.chart x x) = 0 := by
    rw [inCharts, Function.comp_apply, Function.comp_apply, (N.chart x).left_inv (N.mem x),
      m.left.zero hb]
    rfl
  refine hc.unique (m.uniqueJac x hx) ⟨hc.1, ?_⟩
  rw [map_smul]
  refine (times_zero ha.2 hz ((m.continuous _ hx).tendsto.comp
    ((N.chart x).tendsto_symm_nhdsWithin S (N.mem x)))).congr' ?_ ?_
  · intro z hz
    exact congrArg (line.chart _) (m.ratio hz)
  · rwa [mem_preimage, (N.chart x).left_inv (N.mem x)]

lemma normal (hx : x ∈ S) (hb : x ∈ a.face) :
    jacWithin N X f S x *ᵥ a.normal x = r x • c.normal (f x) := by
  have h1 : (a.h.mat x).det ≠ 0 := (m.left.continuous.good _ (m.subset hx)).det_ne
  have h2 : (c.h.mat (f x)).det ≠ 0 := (m.right.continuous.good _ (m.maps hx)).det_ne
  apply mulVec_injective_iff_det_ne.mpr h2
  let J := jacWithin N X f S x
  apply mulVec_injective_iff_det_ne.mpr (show (Jᵀ).det ≠ 0 from
    Matrix.det_transpose J ▸ m.det hx)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  change pull _ _ *ᵥ _ = _
  have eq : jac X line c.Ω (f x) 0 ᵥ* J = r x • jac N line a.Ω x 0 :=
    congrArg (fun A => A 0) (m.d_ratio hx hb)
  rw [m.conformal hx, Matrix.smul_mulVec, Collar.normal, mulVec_inv_mulVec₀ h1,
    Matrix.mulVec_smul, Collar.normal, mulVec_inv_mulVec₀ h2, Matrix.mulVec_smul,
    Matrix.mulVec_transpose, eq, smul_smul, sq]

end Match

/-! ## Construction from rays -/

lemma tangent_cont {p : Tangent N} (hf : CdAt N X 1 f p.base) :
    ContinuousAt (tangentMap N X f) p := by
  have t := Tangent.continuous_base (M := N) |>.continuousAt (x := p)
  have he := N.isChart p.base
  have hb := N.mem p.base
  have hd := X.isChart (f p.base)
  have hd' := X.mem (f p.base)
  refine (Tangent.tendsto_iff_chart hd hd').mpr ⟨hf.continuousAt.tendsto.comp t.tendsto, ?_⟩
  rw [← vel, ← mx_vel he _ _ hb]
  refine ((((mx_cont he hd hb hd' hf).tendsto.comp t.tendsto).matrix_mulVec
    (continuousAt_vel he hb).tendsto)).congr' ?_
  filter_upwards [t ((N.chart _).open_source.mem_nhds hb)] with p hb
  exact mx_vel he _ _ hb

lemma tangent_left {p : Tangent N} (hf : CdAt N X 1 f p.base)
    (hi : CdAt X N 1 i (f p.base)) (eq : i ∘ f =ᶠ[𝓝 p.base] id) :
    tangentMap X N i (tangentMap N X f p) = p := by
  refine Tangent.ext eq.self_of_nhds ?_
  change jac X N i (f p.base) *ᵥ jac N X f p.base *ᵥ p.vec = _
  rw [Matrix.mulVec_mulVec, jac_left_inv hf hi eq, Matrix.one_mulVec]

lemma tangent_smul (N X : Mfd 4) (f : N → X) (p : Tangent N) (s : ℝ) :
    tangentMap N X f (s • p) = s • tangentMap N X f p :=
  Tangent.ext rfl (Matrix.mulVec_smul (jac N X f p.base) s p.vec)

/-- Paired terminal data. -/
def Pair (a : Collar N) (c : Collar X) (i : X → N) (q : Tangent N) (u : Tangent X) : Prop :=
  ∃ p, c.Blaze p u ∧ a.Blaze (tangentMap X N i p) q

def rate (a : Collar N) (c : Collar X) (q : Tangent N) (u : Tangent X) : ℝ :=
  (-c.dy u)⁻¹ / (-a.dy q)⁻¹

def Link (a : Collar N) (c : Collar X) (i : X → N) (x : N) (y : X) (s : ℝ) : Prop :=
  (y ∈ c.P ∧ x = i y ∧ s = c.Ω y / a.Ω x) ∨
    ∃ q u, a.Pair c i q u ∧ x = q.base ∧ y = u.base ∧ s = a.rate c q u

def domain (a : Collar N) (c : Collar X) (i : X → N) := {x | ∃ y s, a.Link c i x y s}

section
variable {p u : Tangent X} {q : Tangent N} {s : ℝ}

lemma Pair.left (h : a.Pair c i q u) : a.Target q := h.choose_spec.2.target
lemma Pair.right (h : a.Pair c i q u) : c.Target u := h.choose_spec.1.target

lemma Pair.pos (h : a.Pair c i q u) : 0 < a.rate c q u :=
  div_pos (inv_pos.mpr (neg_pos.mpr h.right.neg)) (inv_pos.mpr (neg_pos.mpr h.left.neg))

lemma Pair.link (h : a.Pair c i q u) : a.Link c i q.base u.base (a.rate c q u) :=
  .inr ⟨_, _, h, rfl, rfl, rfl⟩

lemma Pair.mem (h : a.Pair c i q u) : q.base ∈ a.domain c i := ⟨_, _, h.link⟩

lemma Link.phys (h : a.Link c i x y s) (hp : x ∈ a.P) :
    y ∈ c.P ∧ x = i y ∧ s = c.Ω y / a.Ω x := by
  apply h.resolve_right
  rintro ⟨_, _, k, rfl, -⟩
  exact k.left.face.2 hp

/-- Temporary choices for constructing match data. -/
structure Setup (a : Collar N) (c : Collar X) (i : X → N)
    (f : N → X) (r : N → ℝ) : Prop where
  left : a.Good
  right : c.Good
  uniqueness : a.Uniqueness
  emb : c.g.IsoEmb a.g 1 c.P a.P i
  cover : ∀ ⦃p u⦄, c.Blaze p u → ∃ q, a.Blaze (tangentMap X N i p) q
  choice : ∀ ⦃x⦄, x ∈ a.domain c i → a.Link c i x (f x) (r x)

namespace Setup
open Collar.Extensions

variable (m : a.Setup c i f r)
include m

lemma spec (h : a.Link c i x y s) :
    x ∈ a.D ∧ y ∈ c.D ∧ (y ∈ c.P ↔ x ∈ a.P) ∧
      0 < s ∧ c.Ω y = s * a.Ω x := by
  rcases h with ⟨hp, rfl, rfl⟩|⟨q, u, h, rfl, rfl, rfl⟩
  · have hl := m.emb.mapsTo hp
    exact ⟨m.left.subset hl, m.right.subset hp, iff_of_true hp hl,
      div_pos (m.right.Ω_pos hp) (m.left.Ω_pos hl),
      (div_mul_cancel₀ _ (m.left.Ω_pos hl).ne').symm⟩
  · exact ⟨h.left.face.1, h.right.face.1, iff_of_false h.right.face.2 h.left.face.2, h.pos,
      by rw [m.left.zero h.left.face, m.right.zero h.right.face, mul_zero]⟩

omit m in
lemma range : i '' c.P ⊆ a.domain c i := by
  rintro _ ⟨_, hp, rfl⟩
  exact ⟨_, _, .inl ⟨hp, rfl, rfl⟩⟩

lemma image (hx : x ∈ a.domain c i) (hp : x ∈ a.P) : x ∈ i '' c.P :=
  ⟨_, ((m.choice hx).phys hp).1, ((m.choice hx).phys hp).2.1.symm⟩

lemma inv_left : LeftInvOn f i c.P := by
  intro y hy
  obtain ⟨hp, eq, _⟩ := ((m.choice (range ⟨_, hy, rfl⟩)).phys (m.emb.mapsTo hy))
  exact m.emb.injOn hp hy eq.symm

lemma inv_right : LeftInvOn i f (i '' c.P) := by
  rintro _ ⟨_, hy, rfl⟩
  rw [m.inv_left hy]

lemma f_emb : a.g.IsoEmb c.g 1 (i '' c.P) c.P f :=
  m.emb.inverse m.inv_left

lemma tangent_inv (hp : p.base ∈ c.P) :
    tangentMap N X f (tangentMap X N i p) = p :=
  tangent_left (m.emb.cdAt_one hp) (m.f_emb.cdAt_one ⟨_, hp, rfl⟩)
    ((m.emb.isOpen.eventually_mem hp).mono (fun _ h => m.inv_left h))

lemma tangent_rays (hp : p ∈ c.rays) :
    map (tangentMap X N i) (𝓝[c.rays] p) = 𝓝[a.rays] (tangentMap X N i p) := by
  apply le_antisymm
  · exact (tangent_cont (m.emb.cdAt_one hp.1)).continuousWithinAt.tendsto_nhdsWithin
      (fun _ hz => ⟨m.emb.mapsTo hz.1, hz.2.map m.emb.toLocalIso hz.1⟩)
  intro U hU
  have hb : (tangentMap X N i p).base ∈ i '' c.P := ⟨_, hp.1, rfl⟩
  have h := (tangent_cont (m.f_emb.cdAt_one hb)).tendsto
  rw [m.tangent_inv hp.1] at h
  rw [mem_map, mem_nhdsWithin_iff_eventually] at hU
  rw [mem_nhdsWithin_iff_eventually]
  filter_upwards [h.eventually hU,
    Tangent.continuous_base.continuousAt.tendsto.eventually (m.f_emb.isOpen.eventually_mem hb)]
    with z hz hb hm
  have eq := tangent_left (m.f_emb.cdAt_one hb) (m.emb.cdAt_one (m.f_emb.mapsTo hb))
    ((m.f_emb.isOpen.eventually_mem hb).mono (fun _ h => m.inv_right h))
  rw [← eq]
  exact hz ⟨m.f_emb.mapsTo hb, hm.2.map m.f_emb.toLocalIso hb⟩

lemma phys_rate (hx : x ∈ i '' c.P) : r x = c.Ω (f x) / a.Ω x :=
  ((m.choice (range hx)).phys (m.emb.mapsTo.image_subset hx)).2.2

variable [Lor.GeoAPI]

lemma sample {t : ℝ} (ht : c.live p t) :
    let z := a.lift (tangentMap X N i p) t
    let v := c.lift p t
    z.base ∈ a.domain c i ∧ f z.base = v.base ∧ r z.base = c.y v / a.y z ∧
      tangentMap N X f z = (r z.base)^2 • v := by
  have hp := ht.pos_mem
  rw [lift, go, ← m.emb.map_flow m.right.regular m.left.regular ht]
  let w := c.go p t
  have hx : i w.base ∈ i '' c.P := ⟨_, hp, rfl⟩
  have eq : r (i w.base) = c.y w / a.Ω (i w.base) := by
    rw [m.phys_rate hx, m.inv_left hp]
  refine ⟨range hx, m.inv_left hp, eq, ?_⟩
  change tangentMap N X f ((a.Ω (i w.base) ^ 2)⁻¹ • tangentMap X N i w) =
    r (i w.base)^2 • (c.y w ^ 2)⁻¹ • w
  rw [tangent_smul, m.tangent_inv hp, eq, smul_smul, div_pow, div_eq_mul_inv,
    mul_right_comm, mul_inv_cancel₀ (pow_ne_zero _ (m.right.Ω_pos hp).ne'), one_mul]

variable [ConnectAPI] [CurvatureAPI]

/-- Joint pinning in phase space. The filter of all interior light states near q
is dominated by samples along paired rays, with launches near p and times
near infinity. Thus each state is in the domain; the position comparison,
conformal ratio and tangent comparison all have limits at q. -/
lemma probe (h : a.Pair c i q u) :
    (∀ᶠ z in 𝓝[a.rays] q, z.base ∈ a.domain c i) ∧
    Tendsto (f ∘ Tangent.base) (𝓝[a.rays] q) (𝓝 u.base) ∧
    Tendsto (r ∘ Tangent.base) (𝓝[a.rays] q) (𝓝 (a.rate c q u)) ∧
    Tendsto (tangentMap N X f) (𝓝[a.rays] q) (𝓝 (a.rate c q u ^ 2 • u)) := by
  obtain ⟨p, hc, ha⟩ := h
  let l := 𝓝[c.rays] p ×ˢ (atTop : Filter ℝ)
  have hf : Tendsto Prod.fst l (𝓝[c.rays] p) := tendsto_fst
  have ht : Tendsto Prod.snd l atTop := tendsto_snd
  have he := m.tangent_rays hc.ray
  let z (b : Tangent X × ℝ) := a.lift (tangentMap X N i b.1) b.2
  let v (b : Tangent X × ℝ) := c.lift b.1 b.2
  have pin : 𝓝[a.rays] q ≤ map z l := by
    have pin := m.left.pin m.uniqueness ha
    rw [← he, prod_map_left, map_map] at pin
    exact pin
  have hl : ∀ᶠ b in l, c.live b.1 b.2 := by
    filter_upwards [hf.eventually (hc.eventually_blaze m.right),
      ht.eventually (eventually_ge_atTop 0)] with b hb ht
    exact hb.choose_spec.live ht
  have tv : Tendsto v l (𝓝 u) := hc.joint m.right hf ht
  have ti : Tendsto (tangentMap X N i) (𝓝[c.rays] p) _ := he.le
  have tr : Tendsto (fun b => r (z b).base) l (𝓝 (a.rate c q u)) := by
    refine ((hc.rate m.right hf ht).div (ha.rate m.left (ti.comp hf) ht)
      (inv_ne_zero (neg_ne_zero.mpr ha.target.neg.ne))).congr' ?_
    filter_upwards [hl, ht.eventually (eventually_gt_atTop 0)] with b hb ht
    rw [Pi.div_apply, mul_div_mul_left _ _ ht.ne']
    exact (m.sample hb).2.2.1.symm
  refine ⟨?_, Tendsto.mono_left (tendsto_map'_iff.mpr ?_) pin,
    Tendsto.mono_left (tendsto_map'_iff.mpr ?_) pin,
    Tendsto.mono_left (tendsto_map'_iff.mpr ?_) pin⟩
  · exact Eventually.filter_mono pin (eventually_map.mpr (hl.mono (fun _ hb => (m.sample hb).1)))
  · exact tv.skyBase.congr' (hl.mono (fun _ hb => (m.sample hb).2.1.symm))
  · exact tr
  · exact ((tr.pow 2).smul tv).congr' (hl.mono (fun _ hb => (m.sample hb).2.2.2.symm))

lemma pair_near (h : a.Pair c i q u) :
    ∀ᶠ z in 𝓝[a.sky] q, z.base ∉ a.P → ∃ v, a.Pair c i z v := by
  obtain ⟨p, hc, ha⟩ := h
  have hm := image_mem_map (m := tangentMap X N i) (hc.eventually_blaze m.right)
  rw [m.tangent_rays hc.ray] at hm
  filter_upwards [m.left.pin_face m.uniqueness ha hm] with z hz hb
  obtain ⟨_, ⟨p, ⟨_, hc⟩, rfl⟩, ha⟩ := hz hb
  exact ⟨_, p, hc, ha⟩

lemma limits (h : a.Link c i x y s) :
    a.domain c i ∈ 𝓝[a.D] x ∧
    Tendsto f (𝓝[a.P] x) (𝓝 y) ∧ Tendsto r (𝓝[a.P] x) (𝓝 s) := by
  rcases h with ⟨hy, rfl, rfl⟩|⟨q, u, h, rfl, rfl, rfl⟩
  · have hx : i y ∈ i '' c.P := ⟨_, hy, rfl⟩
    have hp := m.emb.mapsTo hy
    have hm := m.f_emb.isOpen.mem_nhds hx
    have t : Tendsto f (𝓝 (i y)) (𝓝 y) := by
      have t := (m.f_emb.continuousAt hx).tendsto
      rwa [m.inv_left hy] at t
    have tr := ((m.right.cont (m.right.subset hy)).tendsto.comp t).div
      (m.left.cont (m.left.subset hp)).tendsto (m.left.Ω_pos hp).ne'
    exact ⟨mem_nhdsWithin_of_mem_nhds (mem_of_superset hm range), t.mono_left nhdsWithin_le_nhds,
      (tr.congr' (eventually_of_mem hm (fun _ hx => (m.phys_rate hx).symm))).mono_left nhdsWithin_le_nhds⟩
  · obtain ⟨Q, hb, t, hm⟩ := m.left.field h.left.mem
    have ts := tendsto_nhdsWithin_iff.mpr ⟨t, hm⟩
    have tp := m.left.field_inner hb t hm
    obtain ⟨he, tf, tr, _⟩ := m.probe h
    refine ⟨?_, (tf.comp tp).congr (fun x => congrArg f (hb x)),
      (tr.comp tp).congr (fun x => congrArg r (hb x))⟩
    filter_upwards [ts.eventually (m.pair_near h),
      (eventually_nhdsWithin_iff.mp (tp.eventually he)).filter_mono nhdsWithin_le_nhds]
      with x hx hf
    rw [← hb x]
    by_cases hp : (Q x).base ∈ a.P
    · exact hf (hb x ▸ hp)
    obtain ⟨_, hv⟩ := hx hp
    exact hv.mem

lemma image_base (h : a.Pair c i q u) : f q.base = u.base := by
  have := m.left.neBot h.left.mem.1
  exact tendsto_nhds_unique (m.limits (m.choice h.mem)).2.1 (m.limits h.link).2.1

lemma derivative (h : a.Pair c i q u) : DerivativeLimit a X f q.base := by
  intro e d he hd hb hd'
  refine m.left.matrix_limit h.left.mem he hb _ ?_
  filter_upwards [eventually_nhdsWithin_iff.mp (m.pair_near h)] with z hz hm hzb Q hQ t
  obtain ⟨v, hv⟩ := hz hm (hzb.symm ▸ h.left.face.2)
  have hd'' : (a.rate c z v ^ 2 • v).base ∈ d.source := by
    rwa [Tangent.smul_base, ← m.image_base hv, hzb]
  have tv := (m.probe hv).2.2.2.comp t
  refine ⟨_, ((continuousAt_vel hd hd'').tendsto.comp tv).congr' ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (e.open_source.mem_nhds hb)] with x hb
  rw [Function.comp_apply, Function.comp_apply, ← mx_vel he _ _ (by rwa [hQ]), hQ]

lemma build : a.Match c i (a.domain c i) f r where
  left := m.left
  right := m.right
  subset _ hx := (m.spec (m.choice hx)).1
  nhds _ hx := (m.limits (m.choice hx)).1
  maps _ hx := (m.spec (m.choice hx)).2.1
  onto := by
    intro y hy
    rcases cases_mem hy with hp|hb
    · exact ⟨_, range ⟨_, hp, rfl⟩, m.inv_left hp⟩
    obtain ⟨v, hv⟩ := m.right.exists_target hb
    obtain ⟨p, hc⟩ := m.right.cover hv
    obtain ⟨q, ha⟩ := m.cover hc
    have h : a.Pair c i q ⟨y, v⟩ := ⟨p, hc, ha⟩
    exact ⟨q.base, h.mem, m.image_base h⟩
  mem _ hx := (m.spec (m.choice hx)).2.2.1
  inv_left _ hx := m.inv_right (m.image hx.1 hx.2)
  ci _ hy := m.emb.cdAt_one hy
  cf _ hx hp := m.f_emb.cdAt_one (m.image hx hp)
  lim _ hx := (m.limits (m.choice hx)).2.1
  derivative _ hx hb := by
    obtain ⟨_, _, (⟨hp, rfl, _⟩|⟨_, _, h, rfl, _⟩)⟩ := hx
    · exact (hb.2 (m.emb.mapsTo hp)).elim
    · exact m.derivative h
  pos _ hx := (m.spec (m.choice hx)).2.2.2.1
  lim_ratio _ hx := (m.limits (m.choice hx)).2.2
  ratio _ hx := (m.spec (m.choice hx)).2.2.2.2
  iso _ hx hp := m.f_emb.mat (m.image hx hp)

end Setup
end

lemma match_of_blaze [Lor.GeoAPI] [ConnectAPI] [CurvatureAPI] [Nonempty X]
    (ha : a.Strong) (hc : c.Good)
    (hi : c.g.IsoEmb a.g 1 c.P a.P i)
    (h : ∀ ⦃p u⦄, c.Blaze p u → ∃ q, a.Blaze (tangentMap X N i p) q) :
    ∃ S f r, a.Match c i S f r := by
  have hlink : ∀ x ∈ a.domain c i, ∃ y s, a.Link c i x y s := fun _ h => h
  choose! f r hr using hlink
  exact ⟨_, f, r, Setup.build ⟨ha.toGood, hc, ha.uniqueness, hi, h, hr⟩⟩

/-! ## Round Bondi frames -/

private lemma immersive {k l n : ℕ} {M : Mfd k} {P : Mfd l} {Q : Mfd n}
    {u : M → P} {v : P → Q} {z : M}
    (hu : ContinuousAt u z) (hv : CdAt P Q 1 v (u z))
    (hinj : Function.Injective (jac P Q v (u z)).mulVec)
    (hc : CdAt M Q 1 (v ∘ u) z) :
    CdAt M P 1 u z := by
  let A := jac P Q v (u z)
  obtain ⟨B, hB⟩ := (matCL n l A).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hinj)
  let L := LinearMap.toContinuousLinearMap B
  let b := (matCL l n).symm L
  let w := v (u z)
  let g := L ∘ Q.chart w
  have hL : Cd (flat n) (flat l) 1 L := cd_flat_iff.mpr L.contDiff
  have hg : CdAt Q (flat l) 1 g w :=
    (hL _).comp _ ((Q.isChart w).cdAt (Q.mem w))
  have hL' (x) : HasJacAt (flat n) (flat l) L b x := by
    rw [hasJacAt_flat_iff, show matCL l n b = L from (matCL l n).apply_symm_apply _]
    exact L.hasFDerivAt
  have hd := (((hL' _).comp (M := Q) w hasJacAt_chart).comp (M := P) _ (hv.hasJacAt le_rfl))
  have eq : b * A = 1 := by
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [← Matrix.mulVec_mulVec, show b = _ from rfl, matCL_symm_mulVec, Matrix.one_mulVec]
    exact LinearMap.congr_fun hB _
  rw [Matrix.mul_one, eq] at hd
  have h1 : CdAt P (flat l) 1 (g ∘ v) (u z) := hg.comp _ hv
  have h2 := hg.comp (M := M) (f := v ∘ u) z hc
  refine h1.cdAt_of_comp_left le_rfl ?_ hu h2
  rw [hd.jac, Matrix.det_one]
  exact one_ne_zero

abbrev Cylinder := line ×ᵐ sph 2

variable {z : ℝ × sph 2} {U : Set (ℝ × sph 2)}

private lemma vp : vprod 1 2 (1, 0) = Pi.single 0 1 := by
  rw [vprod_eq_append]
  funext j
  fin_cases j <;> rfl

lemma velocity_column {n : ℕ} {M : Mfd n} {p : Cylinder → M}
    (hp : CdAt Cylinder M 1 p z) :
    HasVelAt M (fun t => p (t, z.2)) ((jac Cylinder M p z).col 0) z.1 := by
  rcases z with ⟨t, θ⟩
  have ht := (hp.hasJacAt le_rfl).partial_left.hasVelAt
  rw [← mulVec_ones_col, ← Matrix.mulVec_mulVec, vstack_mulVec, Matrix.one_mulVec,
    Matrix.zero_mulVec, vp, Matrix.mulVec_single_one] at ht
  exact ht

private lemma angle_const {p : Cylinder → sph 2} (ho : IsOpen U)
    (hc : ∀ z ∈ U, CdAt Cylinder (sph 2) 1 p z)
    (hz : ∀ z ∈ U, (jac Cylinder (sph 2) p z).col 0 = 0) (hb : z ∈ U) :
    ∀ᶠ t in 𝓝 z.1, p (t, z.2) = p z ∧
      jac Cylinder (sph 2) p (t, z.2) = jac Cylinder (sph 2) p z := by
  rcases z with ⟨t, θ⟩
  obtain ⟨I, W, hoI, hoW, ht, hθ, hs⟩ := isOpen_prod_iff.mp ho t θ hb
  obtain ⟨r, hr, hBI⟩ := Metric.mem_nhds_iff.mp (hoI.mem_nhds ht)
  let B := Metric.ball t r
  have htB : t ∈ B := Metric.mem_ball_self hr
  let R (z : Cylinder) : Cylinder := (t, z.2)
  have he : EqOn p (p ∘ R) (B ×ˢ W) := by
    rintro ⟨s, φ⟩ ⟨hB, hw⟩
    apply Subtype.ext
    funext j
    obtain ⟨_, _, eq⟩ := mvt (s := t) (t := s) (fun v => sph.incl (p (v, φ)) j) (fun _ => 0)
      (by
        intro v hv
        have hm : (v, φ) ∈ U := hs ⟨hBI ((convex_ball t r).ordConnected.uIcc_subset htB hB hv), hw⟩
        have der := ((sph.cd_incl 1 _).hasJacAt le_rfl).comp_hasVelAt _
          (velocity_column (hc _ hm))
        rw [hz _ hm, Matrix.mulVec_zero, hasVelAt_flat_iff] at der
        exact hasDerivAt_pi.mp der j)
    exact sub_eq_zero.mp (eq.trans (zero_mul _))
  have eqj {s} (hB : s ∈ B) :
      jac Cylinder (sph 2) p (s, θ) = jac Cylinder (sph 2) p (t, θ) *
        vstack 0 (sndMat 1 2) := by
    have hR : HasJacAt Cylinder Cylinder R (vstack 0 (sndMat 1 2)) (s, θ) :=
      hasJacAt_const.prodMk hasJacAt_snd
    refine (((hc _ hb).hasJacAt le_rfl).comp (M := Cylinder) (f := R) (s, θ) hR).congr_of_eventuallyEq ?_ |>.jac
    exact ((Metric.isOpen_ball.prod hoW).eventually_mem ⟨hB, hθ⟩).mono (fun _ h => he h)
  filter_upwards [Metric.ball_mem_nhds t hr] with s hs
  exact ⟨he ⟨hs, hθ⟩, (eqj hs).trans (eqj htB).symm⟩

lemma pull_ne {G : Cone 4} (hg : G.Good) {A : Mat 4 3}
    (hi : Function.Injective A.mulVec) : pull G.g A ≠ 0 := by
  intro he
  obtain ⟨v, hv⟩ := hg.exists_time
  let B := ((bil_linear2 (g := G.g) (u := v)).mk' _).comp (Matrix.toLin' A)
  have : ¬ Function.Injective B := by
    intro hi
    have h := LinearMap.finrank_le_finrank_of_injective hi
    rw [Module.finrank_pi, Fintype.card_fin, Module.finrank_self] at h
    contradiction
  obtain ⟨p, q, eq, hn⟩ := Function.not_injective_iff.mp this
  have eq' : B (p - q) = 0 := by rw [map_sub, eq, sub_self]
  have hp := hg.perp_pos (hg.neg hv) (w := A *ᵥ (p - q)) eq' (mulVec_ne_zero hi (sub_ne_zero.mpr hn))
  rw [← bil_pull, he, zero_bil] at hp
  exact lt_irrefl _ hp

/-- Common setting, including that all future-complete physical rays blaze. -/
structure Setting (a : Collar N) (M B : Set N) (F : Sky N) : Prop where
  collar : a.Strong
  ok : F.Ok a.g a.h a.P a.D
  omega : a.Ω = F.Ω
  ending : F.End a.g a.h M B a.P a.D
  nonempty : M.Nonempty
  isOpen : IsOpen M
  past : a.g.PastSet a.P M
  complete : ∀ ⦃p⦄, Light a.g p → Ici 0 ⊆ a.g.life M p → ∃ q, a.Blaze p q

variable {M B : Set N} {F : Sky N}

namespace Setting

variable (s : a.Setting M B F)
include s

lemma good : a.Good := s.collar.toGood

lemma frame : F.Frame a.g a.h a.P a.D := s.ok.toFrame

lemma subset : M ⊆ a.P := s.ending.eq ▸ inter_subset_right

lemma regular : a.g.Regular 2 M := s.good.regular.mono s.isOpen s.subset

lemma generator (hz : z ∈ F.dom) :
    F.generator z = F.lapse z • a.normal (F.e z) := by
  have hd : (a.h.mat (F.e z)).det ≠ 0 :=
    (s.good.continuous.good _ (s.frame.e_mem hz).1).det_ne
  apply mulVec_injective_iff_det_ne.mpr hd
  rw [s.frame.normalization _ hz, Matrix.mulVec_smul, normal, mulVec_inv_mulVec₀ hd, s.omega]
  rfl

lemma round (hz : z ∈ F.dom) :
    pull (a.h.mat (F.e z)) (jac Cylinder N F.e z) = pull (sph.round z.2) (sndMat 1 2) := by
  apply bil_ext
  intro v w
  rw [bil_pull, bil_pull, sndMat_mulVec, sndMat_mulVec]
  exact s.frame.round _ hz v w

lemma round_ne (hz : z ∈ F.dom) : pull (sph.round z.2) (sndMat 1 2) ≠ 0 := by
  rw [← s.round hz]
  exact pull_ne (s.good.continuous.good _ (s.frame.e_mem hz).1) (s.frame.inj_jac_e _ hz)

private lemma lift_face {p : Cylinder → N} (ho : IsOpen U) (hb : z ∈ U)
    (hm : MapsTo p U a.face) (hc : CdOn Cylinder N 1 p U) :
    ∃ q : Cylinder → Cylinder, MapsTo q U F.dom ∧ EqOn p (F.e ∘ q) U ∧
      ∀ z ∈ U, CdAt Cylinder Cylinder 1 q z := by
  have hex (z) (hz : z ∈ U) : ∃ u : F.dom, p z = F.e u := by
    obtain ⟨v, hv, he⟩ := (s.frame.image.symm ▸ hm hz : p z ∈ F.e '' F.dom)
    exact ⟨⟨v, hv⟩, he.symm⟩
  have : Nonempty F.dom := ⟨(hex z hb).choose⟩
  choose! q eq using hex
  refine ⟨fun z => q z, fun z _ => (q z).property, eq, ?_⟩
  intro z hz
  have he : CdAt Cylinder N 1 (fun z => F.e (q z)) z :=
    (hc.cdAt (ho.mem_nhds hz)).congr_of_eventuallyEq
      ((ho.eventually_mem hz).mono (fun _ h => (eq _ h).symm))
  have t : ContinuousAt q z := s.frame.emb.tendsto_nhds_iff.mpr he.continuousAt
  exact immersive (continuous_subtype_val.continuousAt.comp t) (s.frame.cd_e _ (q z).property)
    (s.frame.inj_jac_e _ (q z).property) he

omit s in
private lemma col_mul {m n k : ℕ} (A : Mat m n) (B : Mat n k) (j : Fin k) :
    (A * B).col j = A *ᵥ B.col j := rfl

omit s in
lemma tendsto_vertical (z : Cylinder) :
    Tendsto (fun t : ℝ => (t, z.2)) (𝓝 z.1) (𝓝 z) :=
  tendsto_id.prodMk_nhds tendsto_const_nhds

lemma transport : a.Transport := by
  intro U ho p J hm hc hgen z hz
  obtain ⟨q, mq, eq, cq⟩ := s.lift_face ho hz hm hc
  let K := jac Cylinder Cylinder q
  let A w := (q w).2
  let H := jac Cylinder (sph 2) A
  have deq (w) (hw : w ∈ U) : J w = jac Cylinder N F.e (q w) * K w := by
    exact ((((s.frame.cd_e _ (mq hw)).hasJacAt le_rfl).comp (M := Cylinder) w
      ((cq _ hw).hasJacAt le_rfl)).congr_of_eventuallyEq
        (eventually_of_mem (ho.mem_nhds hw) (fun _ h => eq h))).jac
  have dA (w) (hw : w ∈ U) : H w = sndMat 1 2 * K w :=
    ((cq _ hw).hasJacAt le_rfl).snd.jac
  have screen (w) (hw : w ∈ U) : pull (a.h.mat (p w)) (J w) = pull (sph.round (A w)) (H w) := by
    rw [deq _ hw, eq hw, pull_mul, Function.comp_apply, s.round (mq hw), dA _ hw, pull_mul]
  have zero (w) (hw : w ∈ U) : (H w).col 0 = 0 := by
    obtain ⟨b, hb⟩ := hgen w hw
    rw [deq _ hw, col_mul, eq hw, Function.comp_apply] at hb
    have hk : (K w).col 0 = (b / F.lapse (q w)) • Pi.single 0 1 := by
      apply s.frame.inj_jac_e _ (mq hw)
      rw [hb, Matrix.mulVec_smul, Matrix.mulVec_single_one, ← Sky.generator,
        s.generator (mq hw), smul_smul, div_mul_cancel₀ _ (s.frame.lapse_pos _ (mq hw)).ne']
    rw [dA _ hw, col_mul, hk, Matrix.mulVec_smul, ← vp, sndMat_mulVec_vprod, smul_zero]
  have tc : ∀ᶠ t in 𝓝 z.1, A (t, z.2) = A z ∧ H (t, z.2) = H z :=
    angle_const ho (fun _ h => (cq _ h).snd) zero hz
  filter_upwards [tc, (tendsto_vertical z).eventually (ho.eventually_mem hz)] with t ht hu
  change pull _ _ = pull _ _
  rw [screen _ hz, screen _ hu, ht.1, ht.2]

variable (m : a.Match c i S f r)
include m

lemma normal_match (hz : z ∈ F.dom) (hs : F.e z ∈ S) :
    jacWithin N X f S (F.e z) *ᵥ F.generator z =
      (F.lapse z * r (F.e z)) • c.normal (f (F.e z)) := by
  rw [s.generator hz, Matrix.mulVec_smul, m.normal hs (s.frame.e_mem hz), smul_smul]

lemma affine (ht : c.Transport) (hz : z ∈ F.dom) (hs : F.e z ∈ S) :
    ∀ᶠ t in 𝓝 z.1, r (F.e (t, z.2)) = r (F.e z) := by
  have te : Tendsto F.e (𝓝 z) (𝓝[a.D] (F.e z)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(s.frame.cd_e _ hz).continuousAt,
      (F.isOpen_dom.eventually_mem hz).mono (fun _ h => (s.frame.e_mem h).1)⟩
  obtain ⟨W, hw, ho, hwz⟩ := mem_nhds_iff.mp
    (inter_mem (F.isOpen_dom.mem_nhds hz)
      (show F.e ⁻¹' S ∈ 𝓝 z from te (m.nhds hs)))
  let p := f ∘ F.e
  have hm : MapsTo p W c.face := by
    intro w h
    obtain ⟨hz, hs⟩ := hw h
    exact ⟨m.maps hs, (m.mem hs).not.mpr (s.frame.e_mem hz).2⟩
  have ms : MapsTo F.e W S := fun _ h => (hw h).2
  have ce : CdOn Cylinder N 1 F.e W :=
    fun _ h => (s.frame.cd_e _ (hw h).1).cdWithinAt
  let J := jac Cylinder X p
  have hj {w} (h : w ∈ W) :
      J w = jacWithin N X f S (F.e w) * jac Cylinder N F.e w := by
    have d := ((m.cd _ (ms h)).hasJacWithinAt le_rfl).comp (M := Cylinder) w
      (((s.frame.cd_e _ (hw h).1).hasJacAt le_rfl).hasJacWithinAt) ms
    exact (d.hasJacAt (ho.mem_nhds h)).jac
  have col : ∀ w ∈ W, ∃ b : ℝ, (J w).col 0 = b • c.normal (p w) := by
    intro w h
    rw [hj h, col_mul]
    exact ⟨_, s.normal_match m (hw h).1 (ms h)⟩
  have eq := ht W ho p hm (m.cd.comp ce ms) col z hwz
  have screen {w} (h : w ∈ W) : pull (c.h.mat (p w)) (J w) =
      r (F.e w) ^ 2 • pull (sph.round w.2) (sndMat 1 2) := by
    rw [hj h, pull_mul, show p w = f (F.e w) from rfl, m.conformal (ms h),
      smul_pull, s.round (hw h).1]
  filter_upwards [eq, (tendsto_vertical z).eventually (ho.eventually_mem hwz)] with t eq h
  rw [← Real.sqrt_sq (m.pos hs).le, ← Real.sqrt_sq (m.pos (ms h)).le]
  apply congrArg Real.sqrt
  apply smul_left_injective ℝ (s.round_ne hz)
  exact (screen h).symm.trans (eq.trans (screen hwz))

omit m

/-! ## Ordinary sky and comparison -/

lemma ordinary_near (hx : x ∈ B) :
    ∀ᶠ z in 𝓝 x, (z ∈ B ↔ z ∈ a.D) ∧ (z ∈ M ↔ z ∈ a.P) := by
  filter_upwards [((s.ending.attaches _ (s.ending.sub hx)).mp hx).eventually_nhds] with z h
  exact ⟨⟨fun hz => s.ending.sub hz, fun hz => (s.ending.attaches _ hz).mpr h⟩,
    ⟨fun hz => s.subset hz, h.self_of_nhds⟩⟩

lemma ordinary_face : B \ M ⊆ a.face :=
  fun _ hx => ⟨s.ending.sub hx.1, (s.ordinary_near hx.1).self_of_nhds.2.not.mp hx.2⟩

lemma ordinary_good : Good { a with P := M, D := B } where
  atlas := s.good.atlas
  regular := s.regular
  regular_h := s.good.regular_h.mono s.isOpen s.subset
  continuous := s.good.continuous.mono s.ending.sub
  subset := show M ⊆ B from s.ending.eq ▸ inter_subset_left
  cd _ hx := s.good.cd _ (s.ending.sub hx)
  pos _ hx := s.good.Ω_pos (s.subset hx)
  conformal _ hx := s.good.conformal _ (s.subset hx)
  same := s.good.same
  future _ hx := s.good.future _ (s.ordinary_face hx)
  chart x hx := by
    obtain ⟨e, he⟩ := s.good.chart _ (s.ordinary_face hx)
    refine ⟨e, he.source, he.chart, ?_, he.ratio, he.trace, he.bound⟩
    filter_upwards [he.side, s.ordinary_near hx.1] with z h h' using
      ⟨h'.1.trans h.1, h'.2.trans h.2⟩

lemma ordinary_transport : Transport { a with P := M, D := B } :=
  fun U ho p hm => s.transport U ho p (fun _ h => s.ordinary_face (hm h))

lemma comparison [Lor.GeoAPI] [ConnectAPI] [CurvatureAPI]
    (hne : c.D.Nonempty) (hc : c.Good) (ht : c.Transport)
    (hi : c.g.IsoEmb a.g 1 c.P M i) :
    ∃ S f j r, Comparison a.h M B F c i S f j r := by
  have : Nonempty X := ⟨hne.some⟩
  have : Nonempty N := ⟨s.nonempty.some⟩
  obtain ⟨S, f, r, m⟩ := match_of_blaze s.collar hc
    (hi.maps (fun _ h => s.subset (hi.mapsTo h))) (fun _ _ hp =>
      s.complete (hp.ray.2.map hi.toLocalIso hp.ray.1) (fun _ h =>
        hi.lives hc.regular s.regular (hp.live h)))
  obtain ⟨j, mj, inv, cj, eq⟩ := m.inverse
  have phys {x} (hx : x ∈ S) (hp : x ∈ a.P) : x ∈ M :=
    m.inv_left ⟨hx, hp⟩ ▸ hi.mapsTo ((m.mem hx).mpr hp)
  refine ⟨S, f, j, r, {
    subset := ?_
    nhds := fun _ hx => nhdsWithin_mono _ s.ending.sub (m.nhds hx)
    mapsTo := m.maps
    mapsTo_inv := mj
    inv := inv
    cd := m.cd
    cd_inv := cj
    eq := eq
    mem := fun _ hx => (m.mem hx).trans ⟨phys hx, fun h => s.subset h⟩
    continuous := m.continuous
    pos := fun _ hx => m.pos hx
    conformal := fun _ hx => m.conformal hx
    normal := fun _ => s.normal_match m
    affine := fun _ => s.affine m ht
    ratio := fun _ hx => (m.ratio hx).trans (by rw [s.omega]) }⟩
  intro x hx
  apply (s.ending.attaches _ (m.subset hx)).mpr
  filter_upwards [mem_nhdsWithin_iff_eventually.mp (m.nhdsP hx)] with z hz hp
  exact phys (hz hp) hp

lemma canonical [Lor.GeoAPI] [ConnectAPI] [CurvatureAPI] :
    Canonical a.g a.h M B F where
  good := s.omega ▸ s.ordinary_good
  transport := s.omega ▸ s.ordinary_transport
  comparison _ _ hne hc ht hi := s.comparison hne hc ht (hi.of_le (by decide))

end Setting

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Plus.Collar
