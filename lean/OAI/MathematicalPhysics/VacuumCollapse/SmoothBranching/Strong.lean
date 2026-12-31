module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchStrong
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchWideAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WideNorm
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Launch.Lift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchSliceDataAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Strong launches

We prove `StrongLift`. Beyond the same strategy as in `Lift`, what's needed is

* Wide-smallness of the model change (at all orders) as parameters vary,
  obtained by smooth extension of the model on rescaled annuli including
  inverse scale zero;
* nonemptiness for small boosts near a static end: reslice the end graph, with
  boost turned on only sufficiently far out. The changes relative to model
  have compact support.

This is the initial-data topology part, not far propagation. We keep
rest mass and tilt as independent parameters, as in the discussion of
boosts and CK and Ia1.2; see also the module header of `Strong` on conventions.
`wide_small` is the compatible-neighborhood lemma, `Weight` handles direct
pointwise-decay input, and `End` the reboosting argument.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Strong

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix
noncomputable section

open SmoothBranching.Extensions
open scoped RealArith
open _root_.Filter Topology _root_.Set Real
open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed

variable {j k : ℕ} {m : ℝ} {b : V 3}

/-! ## Model geometry -/

def boostL (b : V 3) : V 4 →L[ℝ] V 4 :=
  LinearMap.toContinuousLinearMap
    { toFun := boost b
      map_add' u v := by
        simp only [boost, Pi.add_apply, sp_add, ← tx_add, dotProduct_add, mul_add, add_div]
        congr 1
        · exact add_add_add_comm ..
        · rw [add_add_add_comm (u 0), add_smul, add_add_add_comm (sp u)]
      map_smul' := boost_smul b }

lemma jac (b : V 3) (p : V 4) (v : V 4) :
    jacmat (boost b) p *ᵥ v = boost b v := by
  rw [jacmat_mulVec, show boost b = ⇑(boostL b) from rfl, (boostL b).hasFDerivAt.fderiv]

lemma preserve (b : V 3) (v w : V 4) :
    bil (eta 4) (boost b v) (boost b w) = bil (eta 4) v w := by
  rw [bil_eta, bil_eta]
  simp only [boost, tx_zero, sp_tx, dotProduct_add, add_dotProduct, dotProduct_smul,
    smul_dotProduct, smul_eq_mul]
  have h : b ⬝ᵥ b = gamma b ^ 2 - 1 := by rw [gamma, sq_sqrt (by positivity), rad_sq]; ring
  rw [h, dotProduct_comm (sp v) b]
  have := gamma_pos b
  field_simp
  ring

lemma pull_eta (b : V 3) (p : V 4) :
    pull (eta 4) (jacmat (boost b) p) = eta 4 := by
  refine bil_ext fun u v => ?_
  rw [bil_pull, jac, jac, preserve]

lemma boost_det (b : V 3) (p : V 4) : (jacmat (boost b) p).det ≠ 0 :=
  ((pull_det_ne_iff (g := eta 4)).mp (by rw [pull_eta]; exact (sliced_eta _).det_ne)).2

lemma rad_gain (b x : V 3) : rad x ≤ rad (sp (boost b (tx 0 x))) := by
  have h := preserve b (tx 0 x) (tx 0 x)
  rw [bil_eta_tx, bil_eta, ← rad_sq, ← rad_sq] at h
  exact le_of_sq_le_sq (by linarith [mul_self_nonneg (boost b (tx 0 x) 0)]) (rad_nonneg _)

lemma cone_cmp (hm : 0 ≤ m) (p v : V 4) :
    bil (eta 4) v v ≤ bil (Static.iso m p) v v := by
  let a := m / (2 * rad (sp p))
  have ha : 0 ≤ a := div_nonneg hm (mul_nonneg (by norm_num) (rad_nonneg _))
  rw [bil, bil, dotProduct, dotProduct]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [eta_mulVec_apply, Static.iso, Matrix.mulVec_diagonal]
  induction i using Fin.cases with
  | zero =>
    simp only [↓reduceIte, tx_zero]
    have : ((1 - a) / (1 + a)) ^ 2 ≤ 1 := by
      rw [div_pow, div_le_one (by positivity)]
      linarith
    nlinarith only [mul_le_mul_of_nonneg_right this (sq_nonneg (v 0))]
  | succ i =>
    rw [ite_eq_right i.succ_ne_zero, tx_succ]
    rw [mul_left_comm (v _), ← sq]
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (le_add_of_nonneg_right ha))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {z : E}

lemma cd_slice [SecondAPI] {g : E → V 4 → Mat 4 4} {x : E → V 3}
    (hx : ContDiffAt ℝ ∞ x z)
    (hg : ContDiffAt ℝ ∞ (Function.uncurry g) (z, tx 0 (x z)))
    (hs : Sliced (g z (tx 0 (x z)))) :
    ContDiffAt ℝ ∞ (fun y => Coord.sliceData (g y) 0 (x y)) z := by
  have ht := contDiffAt_const (c := 0) |>.tx hx
  have hg' := hg.comp z (contDiffAt_id.prodMk ht)
  have D (i a b) : ContDiffAt ℝ ∞ (fun y => pd i (g y) (tx 0 (x y)) a b) z :=
    ((hg.fderiv ht le_rfl).clm_apply contDiffAt_const).matrix_elem a b
  refine hg'.sliceMetric.prodMk ?_
  refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => ?_
  simp only [Coord.second, Matrix.of_apply, Coord.acc_tx]
  refine (hg'.bil (hg'.sliceNormal hs) (contDiffAt_pi.mpr fun a => ?_)).neg
  unfold Coord.christ
  refine contDiffAt_const.mul (ContDiffAt.sum fun l _ => ?_)
  exact ((hg'.matrix_inv hs.det_ne).matrix_elem a l).mul
    (((D _ _ _).add (D _ _ _)).sub (D _ _ _))

lemma cd_j {F : E → V 4 → V 4} {p : E → V 4}
    (hp : ContDiffAt ℝ ∞ p z)
    (hF : ContDiffAt ℝ ∞ (Function.uncurry F) (z, p z)) :
    ContDiffAt ℝ ∞ (fun y => jacmat (F y) (p y)) z := by
  refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => ?_
  exact (contDiffAt_pi.mp ((hF.fderiv hp le_rfl).clm_apply
    (contDiffAt_const (c := Pi.single j 1)))) i

def cut (m : ℝ) (F : V 4 → V 4) : Data :=
  Coord.sliceData (Coord.pullback F (Static.iso m)) 0

structure Good (m : ℝ) (F : V 4 → V 4) (x : V 3) : Prop where
  outside : |m| / 2 < rad (sp (F (tx 0 x)))
  sliced : Sliced (Coord.pullback F (Static.iso m) (tx 0 x))

lemma Good.det {F : V 4 → V 4} {x} (h : Good m F x) :
    (jacmat F (tx 0 x)).det ≠ 0 :=
  (pull_det_ne_iff.mp h.sliced.det_ne).2

section
variable [Static.API]

lemma Good.vac [SecondAPI] [CurvatureAPI] {F : V 4 → V 4} {x}
    (h : Good m F x) (hc : ContDiff ℝ ∞ F) :
    (cut m F).VacAt x := by
  have h₁ := Static.API.isoFacts h.outside
  have h₂ := h₁.metric.of_le (show (2 : ℕ∞ω) ≤ ∞ from by decide)
  have h₃ : ContDiffAt ℝ 3 F (tx 0 x) := hc.contDiffAt.of_le (by decide)
  apply Coord.vacAt_sliceData (h₂.pullback h₃ h.det) h.sliced
  rw [h₂.ricci_pullback h₃ h.det]
  simp [Coord.pullback, h₁.ricci, pull]

lemma boost_good (hm : 0 ≤ m) (b x) (hx : m / 2 < rad x) :
    Good m (boost b) x := by
  rw [← abs_of_nonneg hm] at hx
  have ho := hx.trans_le (rad_gain b x)
  have hs := (Static.API.isoFacts ho).sliced
  refine ⟨ho, sliced_iff_pos.mpr ⟨hs.toLorentz.pull (boost_det b _), fun v hv hn => ?_⟩⟩
  rw [Coord.pullback, bil_pull, jac]
  refine lt_of_lt_of_le ?_ (cone_cmp hm _ _)
  rw [preserve]
  exact (sliced_eta _).bil_pos hv hn

lemma cd_Good [SecondAPI] {m : E → ℝ} {F : E → V 4 → V 4} {x : E → V 3}
    (hm : ContDiffAt ℝ ∞ m z)
    (hF : ContDiffAt ℝ ∞ (Function.uncurry F) (z, tx 0 (x z)))
    (hx : ContDiffAt ℝ ∞ x z)
    (h : Good (m z) (F z) (x z)) :
    ContDiffAt ℝ ∞ (fun y => cut (m y) (F y) (x y)) z ∧
    ∀ᶠ y in 𝓝 z, Good (m y) (F y) (x y) := by
  let w := (z, tx 0 (x z))
  have hm' := hm.comp w contDiffAt_fst
  have hj : ContDiffAt ℝ ∞ (fun y : E × V 4 => jacmat (F y.1) y.2) w :=
    cd_j contDiffAt_snd (hF.comp (f := fun y => (y.1.1, y.2)) (w, w.2)
       (contDiffAt_fst.fst.prodMk contDiffAt_snd))
  have hp := ((Static.API.isoFacts h.outside).cd_joint.comp w (hm'.prodMk hF)).pull hj
  refine ⟨cd_slice hx hp h.sliced, ?_⟩
  have ht := (contDiffAt_id.prodMk ((contDiffAt_const (c := 0)).tx hx)).continuousAt.tendsto
  have ho := ((hm.continuousAt.tendsto.abs.div_const 2).eventually_lt
    ((continuous_rad.tendsto _).comp (hF.sp.continuousAt.tendsto.comp ht)) h.outside)
  have hs := (hp.continuousAt.tendsto.comp ht).eventually h.sliced.eventually_symm
  filter_upwards [ho, hs] with y ho hs
  exact ⟨ho, hs ((Static.API.isoFacts ho).sliced.isSymm.pull _)⟩

variable [SecondAPI]

lemma cd_far {m : E → ℝ} {b x : E → V 3}
    (hm : ContDiffAt ℝ ∞ m z) (hb : ContDiffAt ℝ ∞ b z) (hx : ContDiffAt ℝ ∞ x z)
    (hm' : 0 ≤ m z) (hx' : m z / 2 < rad (x z)) :
    ContDiffAt ℝ ∞ (fun y => far (m y) (b y) (x y)) z := by
  have hb' := hb.comp (f := Prod.fst) (z, tx 0 (x z)) contDiffAt_fst
  have h := contDiff_boost.comp_contDiffAt _ (hb'.prodMk contDiffAt_snd)
  exact (cd_Good hm (F := fun y => boost (b y)) h hx (boost_good hm' _ _ hx')).1

public lemma cd_model {m : E → ℝ} {b x : E → V 3}
    (hm : ContDiffAt ℝ ∞ m z) (hb : ContDiffAt ℝ ∞ b z) (hx : ContDiffAt ℝ ∞ x z)
    (hm' : 0 < m z) :
    ContDiffAt ℝ ∞ (fun y => model (m y) (b y) (x y)) z := by
  by_cases h : m z / 2 < rad (x z)
  · have hn := rad_pos_iff.mp ((half_pos hm').trans h)
    have hc := ((contDiffAt_rad hn).comp z hx).div hm hm'.ne'
    exact contDiffAt_const.add
      ((smoothTransition.contDiff.contDiffAt.comp z (hc.sub contDiffAt_const)).smul
        ((cd_far hm hb hx hm'.le h).sub contDiffAt_const))
  · apply (contDiffAt_const (c := Data.euclidean 0)).congr_of_eventuallyEq
    have ht := ((continuous_rad.tendsto _).comp hx.continuousAt.tendsto).div
      hm.continuousAt.tendsto hm'.ne'
    have hl : rad (x z) / m z < 2 := (div_lt_iff₀ hm').mpr (by linarith)
    filter_upwards [ht.eventually (gt_mem_nhds hl)] with y hy
    change rad (x y) / m y < 2 at hy
    simp only [model, smoothTransition.zero_of_nonpos (sub_nonpos.mpr hy.le),
      zero_smul, add_zero]
    rfl

lemma smooth (hm : 0 < m) (b) : ContDiff ℝ ∞ (model m b) :=
  contDiff_iff_contDiffAt.mpr fun _ => cd_model contDiffAt_const contDiffAt_const contDiffAt_id hm

omit [SecondAPI] in
lemma far_zero (b : V 3) : far 0 b = Coord.sliceData (Static.iso 0) 0 := by
  have h : Coord.pullback (boost b) (Static.iso 0) = Static.iso 0 := by
    funext y
    rw [Coord.pullback, Static.API.iso_flat, Static.API.iso_flat, pull_eta]
  rw [far, h]

lemma far_scale (m : ℝ) (b : V 3) {c : ℝ} (hc : 0 < c) :
    far m b = (far (c * m) b).zoom c := by
  let g := Coord.pullback (boost b) (Static.iso (c * m))
  have h : (fun y => g (c • y)) = Coord.pullback (boost b) (Static.iso m) := by
    funext y
    refine bil_ext fun u v => ?_
    simp only [g, Coord.pullback, bil_pull, jac, boost_smul, Static.API.iso_smul _ _ hc]
  have H := Coord.sliceData_comp_smul g c 0
  rw [mul_zero, h] at H
  exact H

lemma model_scale (m : ℝ) (b : V 3) {c : ℝ} (hc : 0 < c) :
    model m b = (model (c * m) b).zoom c := by
  funext x
  apply Prod.ext
  all_goals
    rw [Data.zoom]
    simp only [Data.h, Data.k, model, rad_smul, abs_of_pos hc, mul_div_mul_left _ _ hc.ne',
      Data.euclidean, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_sub, Prod.snd_sub, sub_zero, zero_add]
    rw [far_scale m _ hc]
  · rfl
  · exact smul_comm _ _ _

public lemma model_scale_apply (m : ℝ) (b : V 3) {c : ℝ} (hc : 0 < c) (x : V 3) :
    model m b x =
      ((model (c * m) b).h (c • x), c • (model (c * m) b).k (c • x)) :=
  congrFun (model_scale m b hc) x

end

/-! ## Uniform Wide decay for model changes

Use scale `t = 1 / (1 + rad x)` at each point and rescale the point
to `y = t • x`, so the compactified domain is `t + rad y = 1`.
In the rescaled picture the parameter difference of any spatial derivative
is jointly smooth and vanishes both at the base parameter
and on `t = 0`; hence it is uniformly little-oh of `t`.
-/

public abbrev P := ℝ × V 3

def profile (q : P × ℝ) : Data :=
  if q.2 ≤ 0 then far (q.2 * q.1.1) q.1.2 else model (q.2 * q.1.1) q.1.2

def K : Set (ℝ × V 3) := {a | 0 ≤ a.1 ∧ a.1 + rad a.2 = 1}

lemma compact : IsCompact K := by
  refine ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_rad_le 1)).of_isClosed_subset
    ((isClosed_le continuous_const continuous_fst).inter
      (isClosed_eq (continuous_fst.add (continuous_rad.comp continuous_snd)) continuous_const)) ?_
  rintro ⟨t, y⟩ ⟨(ht : 0 ≤ t), (hr : t + rad y = 1)⟩
  exact ⟨⟨ht, by rarith [hr, rad_nonneg y]⟩, show rad y ≤ 1 by rarith [hr, ht]⟩

lemma little {p : P} {g : P × (ℝ × V 3) → E}
    (hg : ∀ a ∈ K, ContDiffAt ℝ ∞ g (p, a))
    (hp : ∀ a, g (p, a) = 0)
    (hz : ∀ q y, g (q, 0, y) = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ q in 𝓝 p, ∀ a ∈ K, ‖g (q, a)‖ ≤ δ * |a.1| := by
  apply compact.eventually_forall_of_forall_eventually
  rintro ⟨t, y⟩ h
  by_cases ht : t = 0
  · subst t
    let l := 𝓝 (p, (0 : ℝ), y)
    have h₁ : Tendsto (fun z => (z.1, 0, z.2.2)) l l :=
      continuousAt_fst.prodMk_nhds (tendsto_const_nhds.prodMk_nhds continuousAt_snd.snd)
    have h₂ : Tendsto (fun z => (p, z.2)) l l :=
      tendsto_const_nhds.prodMk_nhds continuousAt_snd
    have H := ((hg _ h).hasStrictFDerivAt (by decide)).isLittleO.bound (half_pos hδ)
    filter_upwards [(tendsto_id.prodMk_nhds h₁).eventually H,
      (h₂.prodMk_nhds (h₁.comp h₂)).eventually H] with ⟨q, t, x⟩ h₃ h₄
    simp only [id_eq, Function.comp_apply, Prod.mk_sub_mk, sub_self, sub_zero,
      hp, hz, zero_sub, norm_neg, Prod.norm_mk, norm_zero, norm_eq_abs, max_eq_left,
      max_eq_right, abs_nonneg] at h₃ h₄
    exact (norm_le_norm_sub_add _ _).trans ((add_le_add h₃ h₄).trans (le_of_eq (by ring)))
  · have hg' := (hg _ h).continuousAt.norm.tendsto
    rw [hp, norm_zero] at hg'
    exact (hg'.eventually_lt
      (tendsto_const_nhds.mul continuousAt_snd.fst.abs) (mul_pos hδ (abs_pos.mpr ht))).mono
        fun _ h => h.le

lemma family {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : F → V 3 → E} {w : F × V 3}
    (h : ContDiffAt ℝ ∞ (Function.uncurry g) w) (i) :
    ContDiffAt ℝ ∞ (fun z : F × V 3 => iteratedFDeriv ℝ i (g z.1) z.2) w := by
  induction i with
  | zero =>
    exact h.continuousLinearMap_comp
      (continuousMultilinearCurryFin0 ℝ (V 3) E).symm.toLinearIsometry.toContinuousLinearMap
  | succ i ih =>
    let f (z : (F × V 3) × V 3) := (z.1.1, z.2)
    have h₂ := ih.comp (f := f) (w, w.2) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
    have h₃ := ContDiffAt.fderiv_succ (m := ∞)
      (f := fun z : F × V 3 => iteratedFDeriv ℝ i (g z.1)) h₂ contDiffAt_snd
    exact h₃.continuousLinearMap_comp
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i + 1) => V 3) E).symm.toLinearIsometry.toContinuousLinearMap

section
variable [Static.API] [SecondAPI] {p : P}

lemma profile_cd (hp : 0 < p.1) {t : ℝ} {y : V 3} (h : (t, y) ∈ K) :
    ContDiffAt ℝ ∞ (Function.uncurry profile) ((p, t), y) := by
  let z := ((p, t), y)
  have hf : ContDiffAt ℝ ∞ Prod.fst z := contDiffAt_fst
  have hm := hf.snd.mul hf.fst.fst
  rcases (show 0 ≤ t from h.1).eq_or_lt with ht | ht
  · have he : t + rad y = 1 := h.2
    have hm' : 0 ≤ z.1.2 * z.1.1.1 := mul_nonneg ht.le hp.le
    have hl : 3 * (z.1.2 * z.1.1.1) < rad y := by dsimp [z]; rw [← ht] at *; linarith
    have hy : z.1.2 * z.1.1.1 / 2 < rad z.2 := by change _ < rad y; linarith
    refine (cd_far hm hf.fst.snd contDiffAt_snd hm' hy).congr_of_eventuallyEq ?_
    have hg := (tendsto_const_nhds.mul hm.continuousAt.tendsto).eventually_lt
      ((continuous_rad.comp continuous_snd).tendsto z) hl
    filter_upwards [hg, hf.fst.fst.continuousAt.eventually (lt_mem_nhds hp)] with w hw hw'
    simp only [Function.uncurry, profile]
    split_ifs with h'
    · rfl
    exact model_far (mul_pos (lt_of_not_ge h') hw') _ hw.le
  · refine (cd_model hm hf.fst.snd contDiffAt_snd (mul_pos ht hp)).congr_of_eventuallyEq ?_
    filter_upwards [hf.snd.continuousAt.eventually (lt_mem_nhds ht)] with w hw
    simp [Function.uncurry, profile, not_le.mpr hw]

lemma profile_bound (hp : 0 < p.1) {δ : ℝ} (hδ : 0 < δ) (i : ℕ) :
    ∀ᶠ q in 𝓝 p, ∀ a ∈ K,
      ‖iteratedFDeriv ℝ i (profile (q, a.1) - profile (p, a.1)) a.2‖ ≤ δ * |a.1| := by
  let f (w : P × ℝ) : Data := profile w - profile (p, w.2)
  refine little (g := fun z => iteratedFDeriv ℝ i (f (z.1, z.2.1)) z.2.2) ?_ ?_ ?_ hδ
  · intro a h
    let z := ((p, a.1), a.2)
    have hp' := profile_cd hp h
    have hf : ContDiffAt ℝ ∞ (Function.uncurry f) z :=
      hp'.sub (hp'.comp (f := fun w => ((p, w.1.2), w.2)) z
        ((contDiffAt_const.prodMk contDiffAt_fst.snd).prodMk contDiffAt_snd))
    exact (family hf i).comp (f := fun w => ((w.1, w.2.1), w.2.2)) (p, a)
      ((contDiffAt_fst.prodMk contDiffAt_snd.fst).prodMk contDiffAt_snd.snd)
  · simp [f]
  · simp [f, profile, far_zero]

lemma profile_zoom (q : P) {s : ℝ} (hs : 0 < s) :
    profile (q, s⁻¹) = (model q.1 q.2).zoom s := by
  simp only [profile, ite_eq_right (not_le.mpr (inv_pos.mpr hs))]
  simpa [hs.ne'] using model_scale (s⁻¹ * q.1) q.2 hs

end

lemma split_prod {i : ℕ} {f g : (V 3) [×i]→L[ℝ] E} {B : ℝ} (h : ‖f.prod g‖ ≤ B) :
    ‖f‖ ≤ B ∧ ‖g‖ ≤ B := by
  have H (x) := (f.prod g).le_opNorm x
  simp only [ContinuousMultilinearMap.prod_apply, Prod.norm_mk, max_le_iff] at H
  exact ⟨(ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun x => (H x).1).trans h,
    (ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun x => (H x).2).trans h⟩

lemma decay_zoom {d : Data} {i : ℕ} (hd : ContDiff ℝ i d) {s B : ℝ} (hs : 0 < s) {y}
    (h : ‖iteratedFDeriv ℝ i (d.zoom s) y‖ ≤ B * s⁻¹) :
    s ^ (i + 1) * ‖iteratedFDeriv ℝ i d.h (s • y)‖ ≤ B ∧
    s ^ (i + 2) * ‖iteratedFDeriv ℝ i d.k (s • y)‖ ≤ B := by
  have hc : ContDiffAt ℝ i (fun x : V 3 => s • x) y := contDiffAt_id.const_smul s
  have hh : ContDiff ℝ i d.h := hd.fst
  have hk : ContDiff ℝ i d.k := hd.snd
  have h₁ : ContDiffAt ℝ i (fun x => d.h (s • x)) y := hh.contDiffAt.comp y hc
  have h₂ : ContDiffAt ℝ i (fun x => d.k (s • x)) y := hk.contDiffAt.comp y hc
  unfold Data.zoom at h
  rw [iteratedFDeriv_prodMk h₁ (h₂.const_smul s) le_rfl, iteratedFDeriv_const_smul_apply' h₂,
      iteratedFDeriv_comp_const_smul s hh, iteratedFDeriv_comp_const_smul s hk] at h
  have H := split_prod h
  simp only [norm_smul, norm_pow, norm_eq_abs, abs_of_pos hs,
    ← div_eq_mul_inv, le_div_iff₀ hs] at H
  constructor
  · exact (le_of_eq (by ring)).trans H.1
  · exact (le_of_eq (by ring)).trans H.2

lemma zoom_sub (d e : Data) (s : ℝ) : (d - e).zoom s = d.zoom s - e.zoom s := by
  funext x
  exact Prod.ext rfl (smul_sub ..)

lemma model_decay [Static.API] [SecondAPI] {p : P} (hp : 0 < p.1)
    {δ : ℝ} (hδ : 0 < δ) (j : ℕ) :
    ∀ᶠ q in 𝓝 p, (model q.1 q.2 - model p.1 p.2).Decays j δ := by
  have h := (finite_Iic j).eventually_all.mpr fun i _ => profile_bound hp hδ i
  filter_upwards [h, continuousAt_fst.eventually (lt_mem_nhds hp)] with q h hq
  let d := model q.1 q.2 - model p.1 p.2
  have hd : ContDiff ℝ ∞ d := (smooth hq _).sub (smooth hp _)
  have H (i : ℕ) (hi : i ≤ j) (x) :
      (1 + rad x) ^ (i + 1) * ‖iteratedFDeriv ℝ i d.h x‖ ≤ δ ∧
      (1 + rad x) ^ (i + 2) * ‖iteratedFDeriv ℝ i d.k x‖ ≤ δ := by
    let s := 1 + rad x
    have hs : 0 < s := add_pos_of_pos_of_nonneg one_pos (rad_nonneg _)
    have ht := inv_pos.mpr hs
    have ha : (s⁻¹, s⁻¹ • x) ∈ K := by
      refine ⟨ht.le, show s⁻¹ + rad (s⁻¹ • x) = 1 from ?_⟩
      rw [rad_smul, abs_of_pos ht]
      exact (mul_one_add s⁻¹ (rad x)).symm.trans (inv_mul_cancel₀ hs.ne')
    have hb := h i hi _ ha
    dsimp only at hb
    rw [profile_zoom _ hs, profile_zoom _ hs, ← zoom_sub, abs_of_pos ht] at hb
    have hz := decay_zoom (d := d) (hd.of_le (WithTop.coe_le_coe.mpr le_top)) hs hb
    rw [smul_inv_smul₀ hs.ne'] at hz
    exact hz
  exact ⟨fun i hi x => (H i hi x).1, fun i hi x => (H i hi x).2⟩

/-! ## Strong weight and opens -/

open WideNorm

variable {ε δ : ENNReal} {d e : Data}

lemma fin (i : ℕ) : (i : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

public lemma sq_zero : strongSq j 0 = 0 :=
  (congrArg₂ (· + ·) (wtSq_zero (F := Mat 3 3) ..) (wtSq_zero (F := Mat 3 3) ..)).trans (zero_add _)

public lemma sq_mono (h : j ≤ k) (d : Data) : strongSq j d ≤ strongSq k d :=
  add_le_add (wtSq_mono h _ d.h) (wtSq_mono (by omega) _ d.k)

public lemma mono (h : j ≤ k) (hd : Strong k m b d) : Strong j m b d :=
  ⟨hd.toSmoothVac, hd.pos, (sq_mono h _).trans_lt hd.finite⟩

public lemma sq_add (hd : ContDiff ℝ j d) (he : ContDiff ℝ j e) :
    strongSq j (d + e) ≤ 2 * (strongSq j d + strongSq j e) := by
  have h : (↑(j - 1) : ℕ∞ω) ≤ j := by exact_mod_cast Nat.sub_le j 1
  unfold strongSq
  rw [add_add_add_comm, mul_add]
  exact add_le_add (wtSq_add hd.fst he.fst 3)
    (wtSq_add (hd.snd.of_le h) (he.snd.of_le h) 5)

public lemma wide_le (d : Data) : wideSq j d ≤ strongSq j d := by
  apply add_le_add <;> refine ENNReal.tsum_le_tsum fun n => mul_le_mul_left ?_ _
  all_goals exact pow_le_pow_right' (ENNReal.one_le_ofReal.mpr (scale_one_le n)) (by decide)

lemma shrink (he : 0 < ε) : ∃ δ > 0, 2 * (δ + δ) < ε := by
  have h : Tendsto (fun x : ENNReal => x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h' := (h.add h).add (h.add h)
  simp only [add_zero] at h'
  simp_rw [two_mul]
  exact (((show ∀ᶠ δ : ENNReal in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin).and
    (h'.eventually (gt_mem_nhds he))).exists)

public abbrev X := ℝ × V 3 × Data
@[expose] public def prm (x : X) : P := (x.1, x.2.1)
@[expose] public def remn (x : X) := x.2.2 - model x.1 x.2.1
public abbrev OK (j : ℕ) (x : X) := Strong j x.1 x.2.1 x.2.2

@[expose] public def Near (j : ℕ) (x y : X) (δ : ENNReal) : Prop :=
  edist (prm y) (prm x) < δ ∧ strongSq j (remn y - remn x) < δ

variable {x y z : X}

lemma Near.refl (he : 0 < ε) : Near j x x ε := by simpa [Near, sq_zero]

lemma Near.mono (h : Near k x y δ) (hj : j ≤ k) (he : δ ≤ ε) : Near j x y ε :=
  ⟨h.1.trans_le he, (sq_mono hj _).trans_lt (h.2.trans_le he)⟩

section
variable [SecondAPI] [Static.API]

lemma cd_remn (h : OK j x) : ContDiff ℝ j (remn x) :=
  (h.contDiff j).sub ((smooth h.pos _).of_le (fin j))

lemma Near.trans (f : Near j x y δ) (g : Near j y z δ)
    (hx : OK j x) (hy : OK j y) (hz : OK j z) (he : 2 * (δ + δ) < ε) : Near j x z ε := by
  constructor
  · apply (edist_triangle _ (prm y) _).trans_lt
    exact (add_le_add g.1.le f.1.le).trans_lt ((le_self_add.trans_eq (two_mul _).symm).trans_lt he)
  · rw [← sub_add_sub_cancel _ (remn y)]
    apply (sq_add ((cd_remn hz).sub (cd_remn hy)) ((cd_remn hy).sub (cd_remn hx))).trans_lt
    exact (mul_le_mul_right (add_le_add g.2.le f.2.le) _).trans_lt he

lemma small_open (hx : OK j x) (he : 0 < ε) :
    ∃ v, StrongOpen j v ∧ x ∈ v ∧ ∀ y ∈ v, Near j x y ε := by
  refine ⟨{y | OK j y ∧ ∃ δ > 0, ∀ z, OK j z → Near j y z δ → Near j x z ε},
    ⟨fun _ _ _ hy => hy.1, ?_⟩, ⟨hx, ε, he, fun _ _ => id⟩, ?_⟩
  · rintro m b e ⟨hy, δ, hd, h⟩
    obtain ⟨a, ha, ha'⟩ := shrink hd
    exact ⟨a, ha, fun m' b' d' hz h₁ h₂ => ⟨hz, a, ha, fun w hw hn =>
      h _ hw (Near.trans (y := (m', b', d')) ⟨h₁, h₂⟩ hn hy hz hw ha')⟩⟩
  · rintro y ⟨hy, δ, hd, h⟩
    exact h y hy (Near.refl hd)

omit [SecondAPI] in
public lemma rest (hm : 0 < m) {y} (hy : 3 * m ≤ rad y) :
    model m 0 y = Data.schwarzschild m y := by
  rw [model_far hm _ hy, far, show boost 0 = id from funext boost_zero, Coord.pullback_id]
  have h : |m| / 2 < rad (sp (tx 0 y)) := by rw [sp_tx, abs_of_pos hm]; rarith [hm, hy]
  simpa using (Static.API.isoFacts h).sliceData

omit [SecondAPI] [Static.API] in
lemma decays_neg {t : ℝ} (hd : d.Decays j t) : (-d).Decays j t where
  h i hi x := by
    simpa only [show (-d).h = -d.h from rfl, iteratedFDeriv_neg, Pi.neg_apply, norm_neg]
      using hd.h i hi x
  k i hi x := by
    simpa only [show (-d).k = -d.k from rfl, iteratedFDeriv_neg, Pi.neg_apply, norm_neg]
      using hd.k i hi x

omit [SecondAPI] [Static.API] in
lemma wide_finite {f : Data} (hf : ContDiff ℝ j f) (he : ContDiff ℝ j e)
    (h : wideSq j (f - e) < ⊤) (k : wideSq j (e - Data.euclidean) < ⊤) :
    wideSq j (f - Data.euclidean) < ⊤ := by
  have heu : ContDiff ℝ j Data.euclidean := contDiff_const
  rw [← sub_add_sub_cancel f e]
  exact (wideSq_add (hf.sub he) (he.sub heu)).trans_lt
    (ENNReal.mul_lt_top (by norm_num) (ENNReal.add_lt_top.mpr ⟨h, k⟩))

/-- Strong implies Wide. For the subtracted models, start at rest;
finiteness persists as the boost varies by connectedness and `model_decay`. -/
public theorem wide [WideAPI] (hd : Strong j m b d) : Wide j d := by
  let P (b : V 3) := wideSq j (model m b - Data.euclidean) < ⊤
  have cd (b) := (smooth hd.pos b).of_le (fin j)
  have h : IsLocallyConstant P := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro v
    obtain ⟨t, ht, ht'⟩ := decays_small j ENNReal.zero_lt_top
    have htend : Tendsto (fun w => (m, w)) (𝓝 v) (𝓝 (m, v)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [htend.eventually (model_decay hd.pos ht j)] with w hw
    have hw' : (model m v - model m w).Decays j t := by simpa using decays_neg hw
    exact propext
      ⟨wide_finite (cd v) (cd w) (ht' _ ((cd v).sub (cd w)) hw'),
       wide_finite (cd w) (cd v) (ht' _ ((cd w).sub (cd v)) hw)⟩
  have h₀ : P 0 := WideAPI.static_finite (cd 0) (fun _ => rest hd.pos)
  exact ⟨hd.toSmoothVac, wide_finite (hd.contDiff _) (cd b) ((wide_le _).trans_lt hd.finite)
    ((h.apply_eq_of_preconnectedSpace 0 b).mp h₀)⟩

public lemma wide_small (hx : OK j x) (he : 0 < ε) :
    ∃ v, StrongOpen j v ∧ x ∈ v ∧ ∀ y ∈ v,
      Near j x y ε ∧ wideSq j (y.2.2 - x.2.2) < ε := by
  obtain ⟨δ, hd, hd'⟩ := shrink he
  obtain ⟨t, ht, hs⟩ := decays_small j hd
  obtain ⟨r, hr, hb⟩ := EMetric.mem_nhds_iff.mp (model_decay (p := prm x) hx.pos ht j)
  obtain ⟨v, hv, hxv, h⟩ := small_open hx (lt_min (lt_min hd hr) he)
  refine ⟨v, hv, hxv, fun y hyv => ?_⟩
  have hy : OK j y := hv.strong _ _ _ hyv
  have hn := h _ hyv
  have add : y.2.2 - x.2.2 = remn y - remn x + (model y.1 y.2.1 - model x.1 x.2.1) := by
    unfold remn; abel
  have cd := ((smooth hy.pos y.2.1).sub (smooth hx.pos x.2.1)).of_le (fin j)
  refine ⟨hn.mono le_rfl (min_le_right ..), ?_⟩
  rw [add]
  apply (wideSq_add ((cd_remn hy).sub (cd_remn hx)) cd).trans_lt
  apply lt_of_le_of_lt (mul_le_mul_right (add_le_add _ _) _) hd'
  · exact (wide_le _).trans (lt_min_iff.mp (lt_min_iff.mp hn.2).1).1.le
  · exact (hs _ cd (hb (a := prm y) (lt_min_iff.mp (lt_min_iff.mp hn.1).1).2)).le

end

/-! ## Decay criteria, compact tails -/

section
variable {ι : Type} {l : Filter ι} {f : V 3 → E}

/-- Weight-q decay. -/
def Weight (q j : ℕ) (f : V 3 → E) (t : ℝ) : Prop :=
  ∀ i ≤ j, ∀ x, (1 + rad x) ^ (i + q) * ‖iteratedFDeriv ℝ i f x‖ ≤ t

lemma Weight.tail {R : ℝ} (h : ∀ x, R ≤ rad x → f x = 0)
    {q i : ℕ} {x} (hx : R < rad x) :
    (1 + rad x) ^ (i + q) * ‖iteratedFDeriv ℝ i f x‖ = 0 := by
  have he : f =ᶠ[𝓝 x] 0 := by
    filter_upwards [(continuous_rad.tendsto x).eventually (lt_mem_nhds hx)] with y hy
    exact h y hy.le
  rw [(he.iteratedFDeriv ℝ i).eq_of_nhds]
  simp

lemma Weight.bounded (q : ℕ) {R : ℝ} (hc : ContDiff ℝ j f)
    (h : ∀ i ≤ j, ∀ x, R < rad x →
      (1 + rad x) ^ (i + q) * ‖iteratedFDeriv ℝ i f x‖ ≤ 1) :
    ∃ t, 0 ≤ t ∧ Weight q j f t := by
  let F (i : ℕ) (x) := (1 + rad x) ^ (i + q) * ‖iteratedFDeriv ℝ i f x‖
  have hb (i : ℕ) (hi : i ≤ j) : Continuous (F i) :=
    ((continuous_const.add continuous_rad).pow _).mul
      (hc.continuous_iteratedFDeriv (by exact_mod_cast hi)).norm
  have hb' : BddAbove (⋃ i ∈ Iic j, F i '' {x | rad x ≤ R}) :=
    (finite_Iic _).bddAbove_biUnion.mpr fun i hi =>
      (isCompact_rad_le R).bddAbove_image (hb i hi).continuousOn
  obtain ⟨t, ht⟩ := hb'
  refine ⟨max 1 t, le_trans zero_le_one (le_max_left ..), fun i hi x => ?_⟩
  rcases le_or_gt (rad x) R with hx | hx
  · exact (ht (mem_biUnion hi (show F i x ∈ _ from ⟨x, hx, rfl⟩))).trans (le_max_right ..)
  exact (h i hi x hx).trans (le_max_left ..)

lemma Weight.eventually_tends (q : ℕ) {R t : ℝ} (ht : 0 < t)
    {f : ι → V 3 → E} (hc : ∀ x, TendsCAt j l f 0 x)
    (h : ∀ᶠ i in l, ∀ x, R ≤ rad x → f i x = 0) :
    ∀ᶠ i in l, Weight q j (f i) t := by
  apply (finite_Iic j).eventually_all.mpr
  intro a ha
  have hb : ∀ᶠ i in l, ∀ x ∈ {x | rad x ≤ R},
      (1 + rad x) ^ (a + q) * ‖iteratedFDeriv ℝ a (f i) x‖ ≤ t := by
    apply (isCompact_rad_le R).eventually_all
    intro x _
    have u := ((((continuous_rad.tendsto x).comp tendsto_snd).const_add 1).pow
      (a + q)).mul ((hc x).tendsto_jet a (by exact_mod_cast (show a ≤ j from ha))).norm
    rw [iteratedFDeriv_zero, Pi.zero_apply, norm_zero, mul_zero] at u
    exact u.eventually (ge_mem_nhds ht)
  filter_upwards [h, hb] with i hi hb x
  rcases le_or_gt (rad x) R with hx | hx
  · exact hb x hx
  rw [Weight.tail hi hx]
  exact ht.le

lemma weight_control {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hd : ContDiff ℝ j d) (hh : Weight 2 j d.h s) (hk : Weight 3 j d.k t) :
    strongSq j d ≤ decayBound j 3 s + decayBound j 5 t :=
  add_le_add (wtSq_decay hs hd.fst hh rfl)
    ((wtSq_mono (Nat.sub_le j _) _ _).trans (wtSq_decay ht hd.snd hk rfl))

lemma weight_small (j : ℕ) (hδ : 0 < δ) :
    ∃ t > 0, ∀ d : Data, ContDiff ℝ j d →
      Weight 2 j d.h t → Weight 3 j d.k t → strongSq j d < δ := by
  have h := (tendsto_bound j 3).add (tendsto_bound j 5)
  rw [zero_add] at h
  obtain ⟨t, ht, hb⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    (h.eventually (gt_mem_nhds hδ))).exists
  exact ⟨t, ht, fun _ hd hh hk => (weight_control ht.le ht.le hd hh hk).trans_lt hb⟩

private lemma exp_dom (k : ℕ) (c : ℝ) :
    ∀ᶠ r : ℝ in atTop, (1+r)^k * c ≤ Real.exp (r^2/2) := by
  have u : Tendsto (fun r : ℝ => 1+r) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one) tendsto_id
  filter_upwards [eventually_ge_atTop 4,
    u.eventually ((Real.tendsto_exp_div_pow_atTop k).eventually (eventually_ge_atTop c))]
    with r hr h
  have hp : 0 < (1+r)^k := pow_pos (by linarith) _
  exact le_trans ((le_div_iff₀' hp).mp h) (Real.exp_le_exp.mpr (by nlinarith))

public lemma rapid {R : ℝ} {d : Data} (c : ℕ → ℝ)
    (h : ∀ (i : ℕ) (x), R < rad x →
      Real.exp (rad x ^ 2 / 2) * ‖iteratedFDeriv ℝ i d x‖ ≤ c i)
    (j : ℕ) :
    ∃ r, ∀ i ≤ j, ∀ x, r < rad x →
      (1 + rad x) ^ (i+3) * ‖iteratedFDeriv ℝ i d x‖ ≤ 1 := by
  obtain ⟨t, ht⟩ := eventually_atTop.mp
    ((finite_Iic j).eventually_all.mpr (fun i _ => exp_dom (i+3) (c i)))
  refine ⟨max R t, fun i hi x hx => ?_⟩
  obtain ⟨hR, htx⟩ := max_lt_iff.mp hx
  apply (mul_le_mul_iff_right₀ (Real.exp_pos (rad x ^ 2 / 2))).mp
  rw [mul_left_comm, mul_one]
  exact (mul_le_mul_of_nonneg_left (h i x hR)
    (pow_nonneg (add_nonneg zero_le_one (rad_nonneg x)) _)).trans (ht _ htx.le i hi)

public lemma rapid_finite {R : ℝ} (hd : ContDiff ℝ j d)
    (h : ∀ i ≤ j, ∀ x, R < rad x →
      (1 + rad x) ^ (i + 3) * ‖iteratedFDeriv ℝ i d x‖ ≤ 1) :
    strongSq j d < ⊤ := by
  obtain ⟨s, hs, w⟩ := Weight.bounded 3 hd h
  have split (i : ℕ) (hi : i ≤ j) (x) :
      ‖iteratedFDeriv ℝ i d.h x‖ ≤ ‖iteratedFDeriv ℝ i d x‖ ∧
      ‖iteratedFDeriv ℝ i d.k x‖ ≤ ‖iteratedFDeriv ℝ i d x‖ := by
    apply split_prod
    rw [← iteratedFDeriv_prodMk hd.fst.contDiffAt hd.snd.contDiffAt (by exact_mod_cast hi)]
  refine (weight_control hs hs hd ?_ ?_).trans_lt
    (ENNReal.add_lt_top.mpr ⟨bound_finite .., bound_finite ..⟩)
  · intro i hi x
    have hx := rad_nonneg x
    refine le_trans ?_ (w i hi x)
    exact mul_le_mul (pow_le_pow_right₀ (le_add_of_nonneg_right hx) (by omega))
      (split i hi x).1 (norm_nonneg _) (by positivity)
  · intro i hi x
    have hx := rad_nonneg x
    refine le_trans ?_ (w i hi x)
    exact mul_le_mul_of_nonneg_left (split i hi x).2 (by positivity)

public lemma compact_finite {R : ℝ} (hd : ContDiff ℝ j d)
    (h : ∀ x, R ≤ rad x → d x = 0) :
    strongSq j d < ⊤ := by
  exact rapid_finite (R := R) hd (fun i _ x hx => by rw [Weight.tail h hx]; exact zero_le_one)

public lemma tends_compact {R : ℝ} {d : ι → Data} (hc : ∀ x, TendsCAt j l d 0 x)
    (hd : ∀ᶠ i in l, ContDiff ℝ j (d i))
    (h : ∀ᶠ i in l, ∀ x, R ≤ rad x → d i x = 0) :
    Tendsto (fun i => strongSq j (d i)) l (𝓝 0) := by
  refine tendsto_order.2 ⟨fun _ ht => (not_lt_of_ge zero_le ht).elim, fun t ht => ?_⟩
  obtain ⟨s, hs, small⟩ := weight_small j ht
  have hh := Weight.eventually_tends 2 hs (fun x => (hc x).fst)
    (h.mono fun _ hi x hx => congrArg Prod.fst (hi x hx))
  have hk := Weight.eventually_tends 3 hs (fun x => (hc x).snd)
    (h.mono fun _ hi x hx => congrArg Prod.snd (hi x hx))
  filter_upwards [hd, hh, hk] with i hd hh hk
  exact small _ hd hh hk

end

lemma of_sub (hd : Strong j m b d) (he : e.SmoothVac)
    (sm : ContDiff ℝ ∞ (model m b)) (h : strongSq j (e - d) < ⊤) :
    Strong j m b e := by
  refine ⟨he, hd.pos, ?_⟩
  rw [← sub_add_sub_cancel e d]
  exact (sq_add ((he.contDiff j).sub (hd.contDiff j))
      ((hd.contDiff j).sub (sm.of_le (fin j)))).trans_lt
    (ENNReal.mul_lt_top (by norm_num) (ENNReal.add_lt_top.mpr ⟨h, hd.finite⟩))

/-- Both data topologies are stable under sufficiently fast decaying changes. -/
public theorem both_of_rapid [WideAPI] {R : ℝ} (hd : Strong j m b d) (hw : Wide j d)
    (he : e.SmoothVac) (sm : ContDiff ℝ ∞ (model m b))
    (h : ∀ i ≤ j, ∀ x, R < rad x →
      (1 + rad x) ^ (i + 3) * ‖iteratedFDeriv ℝ i (e - d) x‖ ≤ 1) :
    Strong j m b e ∧ Wide j e := by
  have hh := rapid_finite ((he.contDiff j).sub (hd.contDiff j)) h
  exact ⟨of_sub hd he sm hh, Wide.of_sub he hw ((wide_le _).trans_lt hh)⟩

variable [Static.API] [SecondAPI] {v : Set X}

/-- Open membership via decay of a difference. -/
lemma via_decay (hv : StrongOpen j v) (hx : x ∈ v) :
    ∃ t > 0, ∀ e : Data, e.SmoothVac →
      Weight 2 j (e - x.2.2).h t → Weight 3 j (e - x.2.2).k t →
      (x.1, x.2.1, e) ∈ v := by
  have h := hv.strong _ _ _ hx
  obtain ⟨δ, hd, hb⟩ := hv.isOpen _ _ _ hx
  obtain ⟨t, ht, hs⟩ := weight_small j hd
  refine ⟨t, ht, fun e he hh hk => ?_⟩
  have cd := (he.contDiff j).sub (h.contDiff j)
  have small := hs _ cd hh hk
  apply hb
  · exact of_sub h he (smooth h.pos _) (small.trans_le le_top)
  · simpa using hd
  · rwa [sub_sub_sub_cancel_right]

def Tail (R : ℝ) (x : X) : Prop :=
  ∀ y, R ≤ rad y → remn x y = 0

variable {R : ℝ}

lemma Tail.ok (ht : Tail R x) (hm : 0 < x.1) (hd : x.2.2.SmoothVac) :
    OK j x :=
  ⟨hd, hm, compact_finite ((hd.contDiff j).sub ((smooth hm _).of_le (fin j))) ht⟩

omit [SecondAPI] in
lemma static_tail (hs : d.StaticEnd m R) (hm : 0 < m) :
    Tail (max R (3 * m)) (m, 0, d) := by
  intro y hy
  obtain ⟨hr, hm'⟩ := max_le_iff.mp hy
  change d y - model m 0 y = 0
  rw [hs y hr, rest hm hm', sub_self]

lemma static (hd : d.SmoothVac) (hm : 0 < m) (hs : d.StaticEnd m R) (j) :
    Strong j m 0 d :=
  (static_tail hs hm).ok hm hd

lemma family_open {z : E} (X' : E → X) (hp : ContDiffAt ℝ ∞ (prm ∘ X') z)
    (hd : ∀ y, ContDiffAt ℝ ∞ (fun t : E × V 3 => (X' t.1).2.2 t.2) (z, y))
    (ht : ∀ᶠ t in 𝓝 z, (X' t).2.2.SmoothVac ∧ Tail R (X' t))
    (hv : StrongOpen j v) (hx : X' z ∈ v) :
    ∀ᶠ t in 𝓝 z, X' t ∈ v := by
  have h0 : OK j (X' z) := hv.strong _ _ _ hx
  have h : ∀ᶠ t in 𝓝 z, OK j (X' t) := by
    filter_upwards [ht, hp.continuousAt.fst.eventually (lt_mem_nhds h0.pos)] with t h hm
    exact h.2.ok hm h.1
  have u (y) : TendsCAt j (𝓝 z) (fun t => remn (X' t)) (remn (X' z)) y := by
    have hp' := hp.comp (z, y) contDiffAt_fst
    have hm := cd_model hp'.fst hp'.snd contDiffAt_snd h0.pos
    exact ((tendsCAt_const tendsto_id).prodMk tendsCAt_id).post (((hd y).sub hm).of_le (fin j))
  have htend : Tendsto (fun t => strongSq j (remn (X' t) - remn (X' z))) (𝓝 z) (𝓝 0) := by
    apply tends_compact (R := R)
    · intro y
      simpa only [sub_self] using! (u y).sub (u y).contDiffAt.tendsCAt
    · exact h.mono fun _ hh => (cd_remn hh).sub (cd_remn h0)
    · filter_upwards [ht] with t hh y hy
      rw [Pi.sub_apply, hh.2 y hy, ht.self_of_nhds.2 y hy, sub_self]
  obtain ⟨δ, hδ, hb⟩ := hv.isOpen _ _ _ hx
  filter_upwards [h, htend.eventually (gt_mem_nhds hδ),
    hp.continuousAt.eventually (Metric.eball_mem_nhds _ hδ)] with t hh hu hp
  exact hb _ _ _ hh hp hu

lemma zoom_open (hs : d.StaticEnd m R) (hv : StrongOpen j v) (hd : (m, 0, d) ∈ v) :
    ∀ᶠ c in 𝓝 (1 : ℝ), (m / c, 0, d.zoom c) ∈ v := by
  have h := hv.strong _ _ _ hd
  apply family_open (R := 2 * max R (3 * m))
  · exact (contDiffAt_const.div contDiffAt_id one_ne_zero).prodMk contDiffAt_const
  · intro y
    have hz := h.cd.comp_contDiffAt ((1 : ℝ), y) (contDiffAt_fst.smul contDiffAt_snd)
    exact hz.fst.prodMk (contDiffAt_fst.smul hz.snd)
  · filter_upwards [lt_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1)] with c hc
    refine ⟨h.toSmoothVac.zoom c, fun y hy => ?_⟩
    have hp : 0 < c := (half_pos one_pos).trans hc
    change (d.zoom c - model (m / c) 0) y = 0
    rw [model_scale _ _ hp, mul_div_cancel₀ _ hp.ne', ← zoom_sub, Data.zoom]
    have hy' : max R (3 * m) ≤ rad (c • y) := by
      rw [rad_smul, abs_of_pos hp]
      exact (by rarith [hy] : max R (3 * m) ≤ 1 / 2 * rad y).trans
        (mul_le_mul_of_nonneg_right hc.le (rad_nonneg _))
    have eq : (d - model m 0) (c • y) = 0 := static_tail hs h.pos _ hy'
    simp [Data.h, Data.k, eq]
  · exact hv
  · have : d.zoom 1 = d := by funext y; simp [Data.zoom, Data.h, Data.k]
    rwa [this, div_one]

/-! ## Reboosting a static end -/

structure End where
  d : Data
  m : ℝ
  S : ℝ
  pos : 0 < m
  valid : d.SmoothVac
  bound : 3 * m ≤ S
  static : d.StaticEnd m S

namespace End
variable (a : End)

/-- Boost far out; stationary through radius S+1. -/
def chart (b : V 3) (p : V 4) :=
  boost (smoothTransition (rad (sp p) ^ 2 - (a.S + 1) ^ 2) • b) p

def data (b : V 3) : Data := fun y =>
  if a.S < rad y then cut a.m (a.chart b) y else a.d y

section
omit [Static.API] [SecondAPI]

lemma cd : ContDiff ℝ ∞ (Function.uncurry a.chart) := by
  have h : ContDiff ℝ ∞ (fun x : V 3 × V 4 => rad (sp x.2) ^ 2 - (a.S + 1) ^ 2) := by
    simp_rw [rad_sq]
    exact (contDiff_snd.sp.dotProduct contDiff_snd.sp).sub contDiff_const
  unfold Function.uncurry chart
  have q := contDiff_boost.comp
    (((smoothTransition.contDiff.comp h).smul contDiff_fst).prodMk contDiff_snd)
  simpa only [Function.comp_def, Function.uncurry, Pi.smul_apply] using! q

lemma stationary : a.chart 0 = boost 0 := by funext y; simp [chart]

end

variable {y : V 3}

lemma agrees (hy : a.S ≤ rad y)
    (h : a.chart b =ᶠ[𝓝 (tx 0 y)] boost 0) :
    a.data b y = a.d y := by
  unfold data
  split
  · rw [a.static y hy, ← rest a.pos (a.bound.trans hy), model_far a.pos _ (a.bound.trans hy)]
    exact Coord.sliceData_congr (Coord.pullback_congr h _)
  · rfl

lemma inner (hy : rad y < a.S + 1) : a.data b y = a.d y := by
  by_cases hl : a.S < rad y
  · apply a.agrees hl.le
    filter_upwards [((continuous_rad.comp continuous_sp).tendsto (tx 0 y)).eventually
      (gt_mem_nhds (a := a.S + 1) (by simpa using hy))] with p hp
    rw [chart, smoothTransition.zero_of_nonpos, zero_smul]
    exact sub_nonpos.mpr (pow_le_pow_left₀ (rad_nonneg _) hp.le 2)
  exact ite_eq_right hl

lemma zero : a.data 0 = a.d := by
  funext y
  rcases le_or_gt a.S (rad y) with hy | hy
  · exact a.agrees hy (by rw [a.stationary])
  · exact ite_eq_right hy.not_gt

omit [SecondAPI] in
lemma good (hy : a.S ≤ rad y) (b : V 3) : Good a.m (boost b) y :=
  boost_good a.pos.le b y ((by rarith [a.bound, a.pos] : a.m / 2 < a.S).trans_le hy)

omit [Static.API] [SecondAPI] in
lemma far_eq (hy : a.S + 2 < rad y) (b : V 3) :
    a.chart b =ᶠ[𝓝 (tx 0 y)] boost b := by
  filter_upwards [((continuous_rad.comp continuous_sp).tendsto (tx 0 y)).eventually
    (lt_mem_nhds (a := a.S + 2) (by simpa using hy))] with p hp
  rw [chart, smoothTransition.one_of_one_le, one_smul]
  have hs : 0 < a.S := by rarith [a.bound, a.pos]
  linarith only [hs, pow_le_pow_left₀ (show 0 ≤ a.S + 2 by positivity)
    (show a.S + 2 < rad (sp p) from hp).le 2]

omit [Static.API] in
lemma tail' (b : V 3) : Tail (a.S + 3) (a.m, b, a.data b) := by
  intro y hy
  change a.data b y - model a.m b y = 0
  have hl : a.S < rad y := by rarith [hy]
  rw [model_far a.pos _ (a.bound.trans hl.le), data, ite_eq_left hl]
  exact sub_eq_zero.mpr (Coord.sliceData_congr
    (Coord.pullback_congr (a.far_eq (by rarith [hy]) _) _))

lemma cd_good (h : Good a.m (a.chart b) y) :
    ContDiffAt ℝ ∞ (fun z : V 3 × V 3 => cut a.m (a.chart z.1) z.2) (b, y) ∧
    ∀ᶠ z in 𝓝 (b, y), Good a.m (a.chart z.1) z.2 := by
  apply cd_Good contDiffAt_const _ contDiffAt_snd h
  have k := a.cd.comp_contDiffAt ((b, y), tx 0 y) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  simpa only [Function.comp_def, Function.uncurry] using! k

lemma fits : ∀ᶠ b in 𝓝 (0 : V 3), ∀ y, a.S ≤ rad y → Good a.m (a.chart b) y := by
  have K := (isCompact_rad_le (n := 3) (a.S + 2)).inter_right (isClosed_le
    (continuous_const (y := a.S)) continuous_rad)
  have h : ∀ᶠ b in 𝓝 (0 : V 3), ∀ y ∈ ({y | rad y ≤ a.S + 2} ∩ {y | a.S ≤ rad y}),
      Good a.m (a.chart b) y := by
    refine K.eventually_forall_of_forall_eventually fun y hy =>
      (a.cd_good (by rw [a.stationary]; exact a.good hy.2 _)).2
  filter_upwards [h] with b hb y hy
  rcases le_or_gt (rad y) (a.S + 2) with hlo | hhi
  · exact hb y ⟨hlo, hy⟩
  · have h := a.good hy b
    have he := a.far_eq hhi b
    constructor
    · rw [he.eq_of_nhds]
      exact h.outside
    · rw [(Coord.pullback_congr he _).eq_of_nhds]
      exact h.sliced

lemma cd_data (h : ∀ y, a.S ≤ rad y → Good a.m (a.chart b) y) (y) :
    ContDiffAt ℝ ∞ (Function.uncurry a.data) (b, y) := by
  rcases le_or_gt (rad y) a.S with hy | hy
  · apply (a.valid.cd.comp_contDiffAt (b, y) contDiffAt_snd).congr_of_eventuallyEq
    have hl : rad y < a.S + 1 := by rarith [hy]
    filter_upwards [((continuous_rad.comp continuous_snd).tendsto (b, y)).eventually
      (gt_mem_nhds hl)] with z hz
    exact a.inner hz
  apply (a.cd_good (h y hy.le)).1.congr_of_eventuallyEq
  filter_upwards [((continuous_rad.comp continuous_snd).tendsto (b, y)).eventually
    (lt_mem_nhds hy)] with z hz
  exact ite_eq_left hz

lemma boosts [CurvatureAPI] (hv : StrongOpen j v) (hd : (a.m, 0, a.d) ∈ v) :
    ∀ᶠ b in 𝓝 0, (a.m, b, a.data b) ∈ v := by
  apply family_open (R := a.S + 3)
  · exact contDiffAt_const.prodMk contDiffAt_id
  · exact a.cd_data a.fits.self_of_nhds
  · filter_upwards [a.fits] with b h
    refine ⟨⟨contDiff_iff_contDiffAt.mpr (fun y => ?_), fun y => ?_⟩, a.tail' b⟩
    · have u := (a.cd_data h y).comp y
        ((contDiffAt_const (c := b)).prodMk contDiffAt_id)
      simpa only [Function.comp_def, Function.uncurry, id_eq] using! u
    · rcases le_or_gt (rad y) a.S with hy | hy
      · apply (a.valid.vac y).congr
        have hl : rad y < a.S + 1 := by rarith [hy]
        filter_upwards [(continuous_rad.tendsto y).eventually (gt_mem_nhds hl)] with y hy
        exact a.inner hy
      · have u := a.cd.comp ((contDiff_const (c := b)).prodMk contDiff_id)
        have cd : ContDiff ℝ ∞ (a.chart b) := by
          simpa only [Function.comp_def, Function.uncurry, id_eq] using! u
        apply ((h y hy.le).vac cd).congr
        filter_upwards [(continuous_rad.tendsto y).eventually (lt_mem_nhds hy)] with y hy
        exact ite_eq_left hy
  · exact hv
  · rwa [a.zero]

end End

variable [WideAPI]

/-- All-orders examples in any strong-open neighborhood of an exact-static datum:
not only at rest but with all sufficiently small boosts at the same mass. -/
public theorem boosts_all [CurvatureAPI] {v : Set (ℝ × V 3 × Data)}
    (hs : d.StaticEnd m R) (hv : StrongOpen j v)
    (hd : (m, 0, d) ∈ v) :
    ∀ᶠ b in 𝓝 0, ∃ e, (m, b, e) ∈ v ∧ ∀ k, Strong k m b e ∧ Wide k e := by
  have h := hv.strong _ _ _ hd
  let a : End := ⟨d, m, max R (3 * m), h.pos, h.toSmoothVac, le_max_right ..,
    fun y hy => hs y ((le_max_left ..).trans hy)⟩
  filter_upwards [a.boosts hv hd] with b hu
  refine ⟨_, hu, fun k => ?_⟩
  have w : Strong k m b (a.data b) :=
    (a.tail' b).ok h.pos (hv.strong _ _ _ hu).toSmoothVac
  exact ⟨w, w.wide⟩

lemma restrict [CurvatureAPI] (hj : j ≤ k) (hs : d.StaticEnd m R)
    {u : Set Data} (hu : WideOpen k u) (hcu : d ∈ u)
    (hv : StrongOpen j v) (hcv : (m, 0, d) ∈ v) :
    ∃ w, StrongOpen k w ∧ (m, 0, d) ∈ w ∧ w ⊆ v ∧
      (∀ m' b e, (m', b, e) ∈ w → e ∈ u) ∧
      (∀ᶠ b in 𝓝 0, ∃ e, (m, b, e) ∈ w) := by
  have h₀ := hv.strong _ _ _ hcv
  have h : OK k (m, 0, d) := static h₀.toSmoothVac h₀.pos hs k
  obtain ⟨δ, hδ, hv⟩ := hv.isOpen _ _ _ hcv
  obtain ⟨ε, hε, hu⟩ := hu.isOpen _ hcu
  obtain ⟨w, ho, hx, hs'⟩ := wide_small h (lt_min hδ hε)
  refine ⟨w, ho, hx, ?_, ?_, ?_⟩
  · intro y hy
    have hn := (hs' _ hy).1.mono hj (min_le_left ..)
    exact hv _ _ _ (mono hj (ho.strong _ _ _ hy)) hn.1 hn.2
  · intro _ _ _ hy
    exact hu _ (ho.strong _ _ _ hy).wide ((hs' _ hy).2.trans_le (min_le_right ..))
  · filter_upwards [boosts_all hs ho hx] with b ⟨e, he, _⟩
    exact ⟨_, he⟩

/-! ## Neighborhoods at a sequence of centers -/

open Launch RestMass

structure Close [RestMass] (j : ℕ) (c : Data) (t : ENNReal) (x : X) : Prop where
  ok : OK j x
  near : Near j (μ, 0, c) x t
  small : wideSq j (x.2.2 - c) < t

section
variable [Target] [LaunchBase] [RestMass]
variable {c : ℕ → Data} {t : ℕ → ENNReal}

omit [WideAPI] in
lemma convergence (hc : Centers c) (hμ : 0 < μ)
    (hj : order Target.r ≤ j) (ht : Tendsto t atTop (𝓝 0)) (x : ℕ → X)
    (h : ∀ᶠ n in atTop, Close j (c n) (t n) (x n)) :
    @StrongConvergence (Target.run (fun n => (x n).2.2)) _
      ⟨true, (fun n => (x n).1), (fun n => (x n).2.1)⟩ _ := by
  have hp : Tendsto (fun n => prm (x n)) atTop (𝓝 (μ, 0)) :=
    tendsto_iff_edist_tendsto_0.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
        (.of_forall fun _ => zero_le) (h.mono fun _ hn => hn.near.1.le))
  let : Run := Target.run fun n => (x n).2.2
  let : LaunchMode := ⟨true, (fun n => (x n).1), (fun n => (x n).2.1)⟩
  refine ⟨fun _ => hp.fst_nhds, fun _ => hp.snd_nhds, fun _ => ?_⟩
  let k := order Target.r
  let d n := c n - LaunchBase.ref
  have cd : ContDiff ℝ k LaunchBase.ref :=
    contDiff_iff_contDiffAt.mpr fun y => (hc.tends y).contDiffAt

  have hd : ∀ᶠ n in atTop, ContDiff ℝ k (d n) :=
    hc.tail.mono fun _ hn => (hn.1.contDiff k).sub cd
  have u : Tendsto (fun n => strongSq k (d n)) atTop (𝓝 0) := by
    apply tends_compact (R := 1) _ hd
    · exact hc.tail.mono fun _ hn y hy => sub_eq_zero.mpr (hn.2 y hy)
    · intro y
      simpa only [sub_self] using! (hc.tends y).sub (hc.tends y).contDiffAt.tendsCAt
  have u2 : Tendsto (fun n => 2 * (t n + strongSq k (d n))) atTop (𝓝 0) := by
    simpa only [add_zero, two_mul] using (ht.add u).add (ht.add u)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u2
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [h, hd, hc.tail] with n hn hd hc
  have hz : ContDiff ℝ k (remn (μ, 0, c n)) :=
    (hc.1.contDiff k).sub ((smooth hμ _).of_le (fin k))
  change strongSq k (remn (x n) - _) ≤ _
  have eq : remn (x n) - (LaunchBase.ref - model μ 0) =
      (remn (x n) - remn (μ, 0, c n)) + d n := by simp only [remn, d]; abel
  rw [eq]
  have hx : OK k (x n) := mono hj hn.ok
  apply (sq_add ((cd_remn hx).sub hz) hd).trans
  exact mul_le_mul_right (add_le_add ((sq_mono hj _).trans hn.near.2.le) le_rfl) _

end

public theorem lifts [CurvatureAPI] : StrongLift where
  contDiff_model := smooth
  restrict := by intro _ _ h _ _ _ hs _ hu hc _ hv hc'; exact restrict h hs hu hc hv hc'
  of_static := static
  zoom_open := by intro _ _ _ hs _ _ hv hd; exact zoom_open hs hv hd
  of_decay := by intro _ _ hv m b d hd; exact via_decay (x := (m, b, d)) hv hd
  eventually_strong_ok := by
    intro _ _ _ P c hc hμ hs ε he q ok
    let j := max (order Target.r + 4) (q + 4)
    obtain ⟨hj, hq⟩ := max_le_iff.mp (le_refl j)
    obtain ⟨t, _, ht, h0⟩ :=
      exists_seq_strictAnti_tendsto' (show (0 : ENNReal) < 1 from zero_lt_one)
    let v (n) := {x : X | Close j (c n) (t n) x ∧
      ∀ i ≤ q, ∀ y, ‖iteratedFDeriv ℝ i (x.2.2 - c n) y‖ < ε n}
    have hv : ∀ᶠ n in atTop, ∃ u, StrongOpen j u ∧ (μ, 0, c n) ∈ u ∧ u ⊆ v n := by
      obtain ⟨R, hs⟩ := hs
      filter_upwards [he, hc.tail] with n he hc
      have st : (c n).StaticEnd μ (max 1 R) := by
        intro y hy
        obtain ⟨h₁, h₂⟩ := max_le_iff.mp hy
        exact (hc.2 y h₁).trans (hs y h₂)
      have h : OK j (μ, 0, c n) := static hc.1 hμ st j
      obtain ⟨δ, hd, small⟩ := WideAPI.close q he
      obtain ⟨u, ho, hx, hu⟩ := wide_small h (lt_min hd (ht n).1)
      refine ⟨u, ho, hx, fun x hx => ?_⟩
      have hw := ho.strong _ _ _ hx
      obtain ⟨hn, hs⟩ := hu _ hx
      obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hs
      refine ⟨⟨hw, hn.mono le_rfl (min_le_right ..), h₂⟩, ?_⟩
      exact small _ ((hw.contDiff _).sub (hc.1.contDiff _))
        ((wideSq_mono hq _).trans_lt h₁)
    have good : ∀ᶠ n in atTop, ∀ x ∈ v n, P x.2.2 := by
      refine all_eventually_mem v _ ?_ ?_
      · filter_upwards [hv] with n h
        obtain ⟨_, _, hmem, sub⟩ := h
        exact ⟨_, sub hmem⟩
      intro x hx
      have hz := convergence hc hμ ((Nat.le_add_right _ _).trans hj) h0 x
        (hx.mono fun _ h => h.1)
      refine ok _ _ rfl ?_ hz (hx.mono fun _ h => h.2)
      refine hc.convergence hj (hx.mono fun _ h => wide h.1.ok) ?_
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
        (.of_forall fun _ => zero_le) (hx.mono fun _ h => h.1.small.le)
    use j
    filter_upwards [hv, good] with n hv good
    obtain ⟨u, ho, hx, sub⟩ := hv
    exact ⟨u, ho, hx, fun m b d h => good (m, b, d) (sub h)⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Strong.lifts

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Strong
