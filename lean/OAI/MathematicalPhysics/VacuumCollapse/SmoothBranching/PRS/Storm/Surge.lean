module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm.Gale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm.FloorAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm.RoofAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Sensor
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# Comparing cyclic wave solvers (PRS III.G1)

After chamber stabilization by a smoothing FIR term, we compare two
waves with shared divergence lower terms, using duality and weighted
local energy bounds to exploit divergence form.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm

set_option autoImplicit false

noncomputable section

section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix FilterAll

open _root_.Set Ultra WJ Ha Micro MeasureTheory
open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

variable {I : Type} [Fintype I]

/-!
## Testing X by D

On one spacetime cell we want to test a field against an opposite
twist of the same regularity to norm its X norm (dual of D). We
smooth the reciprocal weight and cut off at the temporal seam; no
control of derivatives needed. All quantitative claims for tests
are only over one cell.
-/

theorem cd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Ground E} {k : ℕ} (h : u.Class k univ) : ContDiff ℝ k u.uncurry :=
  contDiff_iff_contDiffAt.mpr fun x => (tx_sp x) ▸ h _ (mem_univ _) _

namespace Test

open Topology _root_.Filter
open scoped _root_.ContDiff

section

open scoped Convolution

def moll (φ : ContDiffBump (0 : V 4)) (f : V 4 → ℝ) : V 4 → ℝ :=
  (φ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f

theorem moll_cd {f : V 4 → ℝ} (c : Continuous f) (φ : ContDiffBump (0 : V 4)) :
    ContDiff ℝ ∞ (moll φ f) :=
  φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed c.locallyIntegrable

theorem moll_per {f : V 4 → ℝ} {y : V 4} (h : Function.Periodic f y)
    (φ : ContDiffBump (0 : V 4)) : Function.Periodic (moll φ f) y := by
  intro x
  unfold moll
  rw [convolution_def, convolution_def]
  exact integral_congr_ae (.of_forall fun t => by beta_reduce; rw [add_sub_right_comm, h])

theorem moll_close {P : ℝ} {f : V 4 → ℝ} (hf : Continuous f) (hp : ∀ x, 0 < f x) :
    ∃ φ : ContDiffBump (0 : V 4), ∀ x ∈ cell P, moll φ f x ∈ Icc (f x / 2) (2 * f x) := by
  by_contra! h
  let φ (n : ℕ) : ContDiffBump (0 : V 4) :=
    ⟨1/(n+1)/2, 1/(n+1), by positivity, half_lt_self (by positivity)⟩
  choose x hx hn using fun n => h (φ n)
  obtain ⟨y, -, m, hm, e⟩ := (compact_cell P).tendsto_subseq hx
  have a := (hf.tendsto y).comp e
  have b : Tendsto (fun n => moll (φ (m n)) f (x (m n))) atTop (𝓝 (f y)) :=
    ContDiffBump.convolution_tendsto_right (φ := φ ∘ m) (g := fun _ => f)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hm.tendsto_atTop)
      (.of_forall fun _ => hf.aestronglyMeasurable) ((hf.tendsto y).comp tendsto_snd) e
  obtain ⟨n, u, v⟩ := (((a.div_const 2).eventually_lt b (half_lt_self (hp y))).and
    (b.eventually_lt (a.const_mul 2)
      (by rw [two_mul]; exact lt_add_of_pos_right _ (hp y)))).exists
  exact hn (m n) ⟨u.le, v.le⟩

end

def raw (P : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  n * (Real.sin (t / P * Real.pi)) ^ 2 - 1

/-- Cut off at the temporal seam. At the same time change twist
by a factor `g`. -/
def cut (P g : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (raw P n t).smoothTransition * g ^ slabNo P t

section

variable {P g : ℝ} {n : ℕ}

theorem cut_time (hp : 0 < P) (hg : g ≠ 0) (t : ℝ) :
    cut P g n (t+P) = cut P g n t * g := by
  unfold cut
  have e : slabNo P (t+P) = slabNo P t + 1 := by simpa using slabNo_add hp t 1
  rw [e, zpow_add₀ hg, zpow_one, ← mul_assoc]
  rw [raw, add_div, div_self hp.ne', add_mul, one_mul, Real.sin_add_pi, neg_sq]
  rfl

theorem cut_cd (hp : 0 < P) : ContDiff ℝ ∞ (cut P g n) := by
  have r : ContDiff ℝ ∞ (raw P n) := by unfold raw; fun_prop
  refine contDiff_iff_contDiffAt.mpr fun t => ?_
  rcases (slabNo_le hp t).lt_or_eq with lt|e
  · refine ((Real.smoothTransition.contDiff.comp r).mul
      (contDiff_const (c := g ^ slabNo P t))).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [eventually_slabNo hp lt] with x hx
    rw [cut, hx]
    rfl
  · have a : raw P n t < 0 := by
      rw [← e, raw, mul_div_cancel_right₀ _ hp.ne', Real.sin_int_mul_pi]
      simp
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(r.continuous.tendsto t).eventually (eventually_lt_nhds a)] with x hx
    rw [cut, Real.smoothTransition.zero_of_nonpos hx.le, zero_mul]

theorem cut_eq {t : ℝ} (hp : 0 < P) (ht : t ∈ Icc 0 P) :
    cut P g n t = (raw P n t).smoothTransition := by
  rcases ht.2.lt_or_eq with lt|rfl
  · rw [cut, (show slabNo P t = 0 from (slabNo_eq_iff hp).mpr
      (by simpa using (show t ∈ Ico 0 P from ⟨ht.1, lt⟩))), zpow_zero, mul_one]
  · rw [cut, Real.smoothTransition.zero_of_nonpos, zero_mul]
    simp [raw, hp.ne']

theorem cut_bound {t : ℝ} (hp : 0 < P) (ht : t ∈ Icc 0 P) :
    cut P g n t ∈ Icc 0 1 := by
  rw [cut_eq hp ht]
  exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem cut_limit {t : ℝ} (hp : 0 < P) (ht : t ∈ Ioo 0 P) :
    ∀ᶠ n in atTop, cut P g n t = 1 := by
  have h := Real.sin_pos_of_pos_of_lt_pi
    (mul_pos (div_pos ht.1 hp) Real.pi_pos)
    (mul_lt_of_lt_one_left Real.pi_pos ((div_lt_one hp).mpr ht.2))
  filter_upwards [((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const (sq_pos_of_pos h)).eventually
    (eventually_ge_atTop (1+1))] with n hn
  rw [cut_eq hp (Ioo_subset_Icc_self ht)]
  exact Real.smoothTransition.one_of_one_le (le_sub_iff_add_le.mpr hn)

end

theorem cut_mass {P : ℝ} (hp : 0 < P) (g : ℝ) {F : V 4 → ℝ}
    (hf : Continuous F) (hn : ∀ x, 0 ≤ F x) :
    ∃ n, (∫ x in cell P, F x) ≤ 2 * ∫ x in cell P, cut P g n (x 0) * F x := by
  have edge (a : ℝ) : ∀ᵐ (x : V 4) ∂(volume.restrict (cell P)), x 0 ≠ a := by
    refine ae_restrict_of_ae ?_
    simp only [ae_iff, ne_eq, not_not]
    rw [volume_pi]
    exact Measure.pi_eval_preimage_null (fun _ : Fin 4 => (volume : Measure ℝ)) (i := 0)
      (measure_singleton a)
  let m (n : ℕ) := ∫ x in cell P, cut P g n (x 0) * F x
  have ms := (compact_cell P).measurableSet
  have t : Tendsto m atTop (𝓝 (∫ x in cell P, F x)) := by
    refine tendsto_integral_of_dominated_convergence F (fun n =>
      (((cut_cd hp).continuous.comp (continuous_apply 0)).mul hf).aestronglyMeasurable)
      (hf.continuousOn.integrableOn_compact (compact_cell P)) (fun n => ?_) ?_
    · filter_upwards [ae_restrict_mem ms] with x hx
      rw [Real.norm_of_nonneg (mul_nonneg (cut_bound hp hx.1).1 (hn x))]
      exact mul_le_of_le_one_left (hn x) (cut_bound hp hx.1).2
    · filter_upwards [ae_restrict_mem ms, edge 0, edge P] with x hx a b
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [cut_limit (g := g) hp ⟨hx.1.1.lt_of_ne (Ne.symm a), hx.1.2.lt_of_ne b⟩]
        with n h
      rw [h, one_mul]
  rcases lt_or_ge 0 (∫ x in cell P, F x) with h|h
  · obtain ⟨n, h⟩ := (t.eventually (eventually_gt_nhds (half_lt_self h))).exists
    exact ⟨n, (div_le_iff₀' zero_lt_two).mp h.le⟩
  · exact ⟨0, h.trans (mul_nonneg zero_le_two (setIntegral_nonneg ms fun x hx =>
      mul_nonneg (cut_bound hp hx.1).1 (hn x)))⟩

theorem dual (u : I → ℂ) : ‖u‖ ^ 2 ≤ (star u ⬝ᵥ u).re := by
  rw [dotProduct_comm, dotProduct, Complex.re_sum]
  simp only [Pi.star_apply, ← starRingEnd_apply, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]
  rw [← Real.le_sqrt (norm_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i =>
    Real.le_sqrt_of_sq_le ?_
  exact Finset.single_le_sum (f := fun i => ‖u i‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem star_cd : ContDiff ℝ ∞ (star : (I → ℂ) → (I → ℂ)) :=
  (starL' ℝ).contDiff

variable {P : ℝ} {R : V 4 → ℝ}

theorem density (hw : Weight P R) :
    ∃ Q : V 4 → ℝ, ContDiff ℝ ∞ Q ∧
      (∀ t x, Q (tx (t+P) x) = Q (tx t x)) ∧
      (∀ t x k, Q (tx t (x + grid k)) = Q (tx t x)) ∧
      ∀ x ∈ cell P, Q x ∈ Icc ((R x)⁻¹ / 2) (2 * (R x)⁻¹) := by
  have c := hw.cont.inv₀ (fun x => (hw.pos x).ne')
  obtain ⟨φ, hm⟩ := moll_close (P := P) c (fun x => inv_pos.mpr (hw.pos x))
  refine ⟨_, moll_cd c φ, fun t x => ?_, fun t x k => ?_, hm⟩
  · rw [show tx (t+P) x = tx t x + tx P 0 by rw [← tx_add, add_zero]]
    refine moll_per ?_ φ _
    intro y
    rw [← tx_sp y, ← tx_add, add_zero]
    exact congrArg Inv.inv (congrFun (hw.time _) _)
  · rw [show tx t (x + grid k) = tx t x + tx 0 (grid k) by rw [← tx_add, add_zero]]
    refine moll_per ?_ φ _
    intro y
    rw [← tx_sp y, ← tx_add, add_zero]
    exact congrArg Inv.inv (hw.per _ (mem_univ _) _ _)

theorem point (u : I → ℂ) {a c q : ℝ}
    (ha : 0 < a) (hc : c ∈ Icc 0 1) (hq : q ∈ Icc (a⁻¹ / 2) (2 * a⁻¹)) :
    c * (a⁻¹ * ‖u‖^2) ≤ 2 * ((c*q) • star u ⬝ᵥ u).re ∧
      a * ‖(c*q) • star u‖^2 ≤ 2^2 * (a⁻¹ * ‖u‖^2) := by
  have hq0 : 0 ≤ q := le_trans (by positivity) hq.1
  have hc0 := hc.1
  constructor
  · rw [smul_dotProduct, Complex.real_smul, Complex.re_ofReal_mul]
    calc
      _ = 2 * (c * (a⁻¹/2) * ‖u‖^2) := by ring
      _ ≤ 2 * (c*q * (star u ⬝ᵥ u).re) := by gcongr; exact hq.1; exact dual u
  · rw [norm_smul, norm_star, Real.norm_of_nonneg (mul_nonneg hc0 hq0)]
    calc
      _ ≤ a * (1 * (2 * a⁻¹) * ‖u‖)^2 := by gcongr; exact hc.2; exact hq.2
      _ = _ := by field_simp

/-- Test the field with a multiple of its conjugate; the multiple
should approximate 1/R in the cell. -/
theorem norming {u : Ground (I → ℂ)} {k : ℕ} {z : ℂ}
    (hp : 0 < P) (hw : Weight P R) (hz : z ≠ 0)
    (hu : u.Class k univ) (per : u.Per univ) (ht : Twist P z u) :
    ∃ s : Ground (I → ℂ), s.Class k univ ∧ s.Per univ ∧ Twist P z⁻¹ s ∧
      dn (cell P) R s.uncurry ≤ 2 * xn (cell P) R u.uncurry ∧
      xn (cell P) R u.uncurry ^ 2 ≤
        4 * ‖∫ x in cell P, s.uncurry x ⬝ᵥ u.uncurry x‖ := by
  let g := (Complex.normSq z)⁻¹
  have hg : g ≠ 0 := by simpa [g] using hz
  have cu := (cd hu).continuous
  let F (x : V 4) := (R x)⁻¹ * ‖u.uncurry x‖^2
  have ci := hw.cont.inv₀ (fun x => (hw.pos x).ne')
  have cF : Continuous F := ci.mul (cu.norm.pow 2)
  have nn (x) : 0 ≤ F x := mul_nonneg (inv_pos.mpr (hw.pos x)).le (sq_nonneg _)
  obtain ⟨n, hm⟩ := cut_mass hp g cF nn
  obtain ⟨Q, hQ, qt, qp, qb⟩ := density hw
  let s : Ground (I → ℂ) := fun t x => (cut P g n t * Q (tx t x)) • star (u t x)
  have e : s.uncurry = fun x => (cut P g n (x 0) * Q x) • star (u.uncurry x) := by
    funext x
    rw [Ground.uncurry_apply]
    simp only [s, tx_sp]; rfl
  have cc : ContDiff ℝ ∞ (fun x : V 4 => cut P g n (x 0)) :=
    (cut_cd hp).comp (contDiff_apply _ _ _)
  have ds : ContDiff ℝ k s.uncurry := by
    rw [e]
    have le : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    exact ((cc.mul hQ).of_le le).smul ((star_cd.of_le le).comp (cd hu))
  refine ⟨s, fun _ _ _ => ds.contDiffAt, ?_, ?_, ?_, ?_⟩
  · intro t h x k
    unfold s
    rw [qp, per t h]
  · intro t
    funext x i
    rw [Pi.smul_apply, Pi.smul_apply]
    unfold s
    rw [qt, cut_time hp hg, ht, Complex.inv_def z]
    simp only [Pi.smul_apply, Pi.star_apply, Complex.real_smul, Complex.ofReal_mul,
      smul_eq_mul, star_mul, starRingEnd_apply, g]
    ring
  · refine dn_le_mul (compact_cell _) hw.cont.continuousOn ci.continuousOn
      ds.continuous.continuousOn cu.continuousOn zero_le_two fun x hx => ?_
    rw [e]
    exact (point _ (hw.pos x) (cut_bound hp hx.1) (qb x hx)).2
  · rw [xn, dn, Real.sq_sqrt (integral_nonneg nn)]
    let Z (x : V 4) := s.uncurry x ⬝ᵥ u.uncurry x
    have iZ := (ds.continuous.dotProduct cu).continuousOn.integrableOn_compact
      (μ := volume) (compact_cell P)
    apply hm.trans
    calc
      _ ≤ 2 * ∫ x in cell P, 2 * RCLike.re (Z x) := by
        refine mul_le_mul_of_nonneg_left (setIntegral_mono_on
          ((cc.continuous.mul cF).continuousOn.integrableOn_compact (compact_cell P))
          (iZ.re.const_mul _) (compact_cell P).measurableSet fun x hx => ?_) zero_le_two
        unfold Z
        rw [e]
        exact (point _ (hw.pos x) (cut_bound hp hx.1) (qb x hx)).1
      _ = 4 * RCLike.re (∫ x in cell P, Z x) := by
        rw [integral_const_mul, integral_re iZ, ← mul_assoc]; norm_num [Z]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by norm_num)

end Test

/-! ## Turning a period around -/

namespace Turn

variable {P : ℝ}

theorem twice (x : V 4) : revT P (revT P x) = x := by simp [revT]

theorem integral (F : V 4 → ℝ) :
    ∫ x in cell P, F (revT P x) = ∫ x in cell P, F x := by
  let p (i : Fin 4) : ℝ → ℝ := if i = 0 then (P - ·) else id
  have h : MeasurePreserving (revT P) volume volume := by
    rw [show revT P = fun x i => p i (x i) by
      funext x i
      cases i using Fin.cases <;> simp [p, revT, sp]]
    refine volume_preserving_pi (f := p) (fun i => ?_)
    unfold p
    split
    · exact Measure.measurePreserving_sub_left ..
    · exact MeasurePreserving.id _
  let e : V 4 ≃ᵐ V 4 :=
    { toEquiv := Function.Involutive.toPerm (revT P) twice
      measurable_toFun := h.measurable
      measurable_invFun := h.measurable }
  have s := h.restrict_preimage (compact_cell P).measurableSet
  rw [show revT P ⁻¹' cell P = cell P by ext; simp [cell, strip, revT]; tauto] at s
  exact s.integral_comp e.measurableEmbedding F

variable {R : V 4 → ℝ}

theorem weight (hw : Weight P R) (x : V 4) :
    (R ∘ revT 0) x = R (revT P x) := by
  unfold revT
  rw [show P - x 0 = 0 - x 0 + P by abel]
  exact (congrFun (hw.time _) _).symm

variable {f : Ground (I → ℂ)}

theorem D (hw : Weight P R) (f : Ground (I → ℂ)) :
    dn (cell P) (R ∘ revT 0) (revertTime P f).uncurry =
      dn (cell P) R f.uncurry := by
  unfold dn
  rw [uncurry_revertTime]
  conv_rhs => rw [← integral]
  simp only [weight hw, Function.comp_apply]

theorem norm_grad (h : f.Class 1 univ) (x : V 4) :
    ‖grad (revertTime P f).uncurry x‖ = ‖grad f.uncurry (revT P x)‖ := by
  rw [uncurry_revertTime]
  have e (i : Fin 4) :
      ‖grad (f.uncurry ∘ revT P) x i‖ = ‖grad f.uncurry (revT P x) i‖ := by
    change ‖pd i _ _‖ = ‖pd i _ _‖
    rw [pd_revT i ((cd h).differentiable (by decide) _), norm_smul]
    unfold revSign
    split <;> simp
  exact le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => (e i).le.trans (norm_le_pi_norm _ i))
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => (e i).ge.trans (norm_le_pi_norm _ i))

theorem Z (hw : Weight P R) (h : f.Class 1 univ) :
    zn (cell P) R (revertTime P f).uncurry = zn (cell P) (R ∘ revT 0) f.uncurry := by
  unfold zn xn dn
  congr 1
  · rw [← integral]
    simp only [norm_grad h, twice, weight hw]
  · rw [← integral, uncurry_revertTime]
    simp only [weight hw, Function.comp_apply, twice]

theorem smooth {k : ℕ} (P : ℝ) (h : f.Class k univ) : (revertTime P f).Class k univ := by
  intro t _ x
  rw [uncurry_revertTime]
  exact ((cd h).comp (contDiff_revT P)).contDiffAt

omit [Fintype I] in
theorem per (P : ℝ) (h : f.Per univ) : (revertTime P f).Per univ := fun _ _ => h _ (mem_univ _)

omit [Fintype I] in
theorem twist {z : ℂ} (hz : z ≠ 0) (h : Twist P z f) : Twist P z⁻¹ (revertTime P f) := by
  intro t
  unfold revertTime
  rw [show P - (t+P) = P - t - P by abel, h.sub_period hz]

end Turn

/-! ## Weak pairing estimate -/

namespace Weak

variable {P : ℝ} {R : V 4 → ℝ}

theorem mem {a : V 4 → ℝ} (ha : Continuous a) :
    MemLp a (ENNReal.ofReal 2) (volume.restrict (cell P)) := by
  rw [ENNReal.ofReal_ofNat, ← integrable_norm_rpow_iff ha.aestronglyMeasurable
    (by simp) (by simp)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  exact (ha.norm.pow _).continuousOn.integrableOn_compact (compact_cell P)

theorem cs {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {u : V 4 → E} {v : V 4 → F} {g : V 4 → ℂ} {C : ℝ}
    (hw : Weight P R) (hu : Continuous u) (hv : Continuous v) (hc : 0 ≤ C)
    (h : ∀ x, ‖g x‖ ≤ C * (‖u x‖ * ‖v x‖)) :
    ‖∫ x in cell P, g x‖ ≤ C * (xn (cell P) R u * dn (cell P) R v) := by
  let a x := √((R x)⁻¹) * ‖u x‖
  let b x := √(R x) * ‖v x‖
  have ca : Continuous a := (hw.cont.inv₀ (fun x => (hw.pos x).ne')).sqrt.mul hu.norm
  have cb : Continuous b := hw.cont.sqrt.mul hv.norm
  have eq x : a x * b x = ‖u x‖ * ‖v x‖ := by
    unfold a b
    rw [Real.sqrt_inv, mul_mul_mul_comm,
      inv_mul_cancel₀ (Real.sqrt_pos.mpr (hw.pos x)).ne', one_mul]
  have cs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (.of_forall fun _ => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    (.of_forall fun _ => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    (mem (P := P) ca) (mem cb)
  calc
    _ ≤ ∫ x in cell P, C * (a x * b x) := norm_integral_le_of_norm_le
      (((ca.mul cb).const_mul _).continuousOn.integrableOn_compact (compact_cell P))
      (.of_forall fun x => by simpa only [eq] using h x)
    _ ≤ _ := by
      rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ hc
      simpa only [xn, dn, ← Real.sqrt_eq_rpow, a, b, Real.rpow_two,
        mul_pow, Real.sq_sqrt (hw.pos _).le, Real.sq_sqrt (inv_pos.mpr (hw.pos _)).le] using cs

theorem dot (u v : I → ℂ) : ‖u ⬝ᵥ v‖ ≤ Fintype.card I * (‖u‖ * ‖v‖) := by
  calc
    _ ≤ ∑ _i : I, ‖u‖ * ‖v‖ := norm_sum_le_of_le _ fun i _ =>
      (norm_mul_le ..).trans (mul_le_mul (norm_le_pi_norm u i) (norm_le_pi_norm v i)
        (norm_nonneg _) (norm_nonneg _))
    _ = _ := by simp

theorem source {u v : V 4 → I → ℂ}
    (hw : Weight P R) (hu : Continuous u) (hv : Continuous v) :
    ‖∫ x in cell P, u x ⬝ᵥ v x‖ ≤
      Fintype.card I * (xn (cell P) R (fun x => (R x)⁻¹ • u x) * dn (cell P) R (R • v)) := by
  refine cs hw ((hw.cont.inv₀ (fun x => (hw.pos x).ne')).smul hu)
    (hw.cont.smul hv) (by positivity) fun x => ?_
  have q := dot ((R x)⁻¹ • u x) (R x • v x)
  rw [smul_dotProduct, dotProduct_smul, smul_smul,
    inv_mul_cancel₀ (hw.pos x).ne', one_smul] at q
  exact q

variable {v f : V 4 → I → ℂ} {g : V 4 → Fin 4 → I → ℂ}

theorem cont_term (hg : ContDiff ℝ 1 g) (i : Fin 4) :
    Continuous (fun x => pd i g x i) :=
  (continuous_apply _).comp (hg.pd i (m := 0) (by decide)).continuous

theorem pairing (hw : Weight P R) (hv : ContDiff ℝ 1 v) (hf : Continuous f)
    (hg : ContDiff ℝ 1 g)
    (ibp : ∀ i : Fin 4,
      (∫ x in cell P, v x ⬝ᵥ pd i g x i) = -∫ x in cell P, pd i v x ⬝ᵥ g x i) :
    ‖∫ x in cell P, v x ⬝ᵥ f x‖ ≤
      4 * Fintype.card I * zn (cell P) R v *
        (dn (cell P) R (R • (f - divg g)) + dn (cell P) R g) := by
  have cg : Continuous (divg g) := continuous_finsetSum _ fun i _ => cont_term hg i
  have cv : Continuous (grad v) :=
    continuous_pi fun i => (hv.pd i (m := 0) (by decide)).continuous
  let D (y : V 4 → I → ℂ) := ∫ x in cell P, v x ⬝ᵥ y x
  have sub : D (f - divg g) = D f - D (divg g) := by
    unfold D
    simp only [Pi.sub_apply, dotProduct_sub]
    exact integral_sub
      ((hv.continuous.dotProduct hf).continuousOn.integrableOn_compact (compact_cell P))
      ((hv.continuous.dotProduct cg).continuousOn.integrableOn_compact (compact_cell P))
  change ‖D f‖ ≤ _
  rw [← eq_sub_iff_add_eq.mp sub, mul_add]
  refine (norm_add_le ..).trans (add_le_add ?_ ?_)
  · refine (source hw hv.continuous (hf.sub cg)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (le_mul_of_one_le_left (by positivity) (by norm_num))
        (le_add_of_nonneg_left (xn_nonneg ..)) (xn_nonneg ..) (by positivity)) (dn_nonneg ..)
  · unfold D
    simp only [divg, dotProduct_sum]
    rw [integral_finsetSum _ fun i _ =>
      (hv.continuous.dotProduct (cont_term hg i)).continuousOn.integrableOn_compact (compact_cell P)]
    calc
      _ ≤ ∑ _i : Fin 4, Fintype.card I * (xn (cell P) R (grad v) * dn (cell P) R g) := by
        refine norm_sum_le_of_le _ fun i _ => ?_
        rw [ibp, norm_neg]
        refine cs hw cv hg.continuous (by positivity) fun x =>
          (dot _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        exact mul_le_mul (norm_le_pi_norm (grad v x) i) (norm_le_pi_norm (g x) i)
          (norm_nonneg _) (norm_nonneg _)
      _ ≤ _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_ofNat, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (xn_nonneg ..)) (by positivity)) (dn_nonneg ..)

end Weak

/-! ## Variation of the principal part -/

namespace Variation

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem bilin_cd (B : E →L[ℝ] F →L[ℝ] F) {a : V 4 → E} {v : V 4 → F}
    (ha : ContDiff ℝ 1 a) (hv : ContDiff ℝ 1 v) : ContDiff ℝ 1 (fun x => B (a x) (v x)) :=
  (B.contDiff.comp ha).clm_apply hv

theorem bilin_weight (B : E →L[ℝ] F →L[ℝ] F) {a b : E} {v : F} {w δ : ℝ}
    (hw : 0 < w) (h : v = 0 ∨ w * ‖a - b‖ ≤ δ) :
    w * ‖B a v - B b v‖ ^ 2 ≤ (‖B‖ * δ) ^ 2 * (w⁻¹ * ‖v‖^2) := by
  rcases h with rfl|h
  · simp
  have le := (le_div_iff₀' hw).mpr h
  rw [← sub_apply, ← map_sub]
  calc
    _ ≤ w * (‖B‖ * (δ/w) * ‖v‖)^2 := by
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        ((B.le_opNorm₂ ..).trans ?_) _) hw.le
      gcongr
    _ = _ := by field_simp

end

def flux : Mat 4 4 →L[ℝ] (Fin 4 → I → ℂ) →L[ℝ] (Fin 4 → I → ℂ) :=
  bundle₂ (fun a v i => ∑ j, a i j • v j)
    (fun _ _ _ => by funext i; simp [add_smul, Finset.sum_add_distrib])
    (fun _ _ _ => by funext i; simp [mul_smul, Finset.smul_sum])
    (fun _ _ _ => by funext i; simp [smul_add, Finset.sum_add_distrib])
    (fun _ _ _ => by
      funext i
      simp only [Pi.smul_apply, Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ => smul_comm ..)

theorem flux_eq (a : Mat 4 4) (v : Fin 4 → I → ℂ) (i : Fin 4) :
    flux a v i = ∑ j, a i j • v j := rfl

def current (q : DivLC I) (u : Ground (I → ℂ)) : Ground (Fin 4 → I → ℂ) :=
  fun t x => flux (q.a t x) (u.j1 t x).2

variable {u : Ground (I → ℂ)} {P : ℝ} {q : DivLC I}

theorem current_eq :
    (current q u).uncurry = fun x => flux (q.a.uncurry x) (grad u.uncurry x) := by
  funext x
  rw [Ground.uncurry_apply, current, Ground.j1, tx_sp]
  rfl

theorem grad_cd (hu : u.Class 2 univ) : ContDiff ℝ 1 (grad u.uncurry) :=
  contDiff_pi.mpr fun i => (cd hu).pd i (by decide)

theorem smooth (hq : q.Nice P 2) (hu : u.Class 2 univ) : (current q u).Class 1 univ := by
  have h : ContDiff ℝ 1 (current q u).uncurry := by
    rw [current_eq]
    exact bilin_cd (flux (I := I)) (a := q.a.uncurry) (v := grad u.uncurry)
      (hq.profileA.cd.of_le (by decide)) (grad_cd hu)
  exact fun _ _ _ => h.contDiffAt

theorem per (hq : q.Nice P 2) (hu : u.Per univ) : (current q u).Per univ := by
  intro t ht x k
  rw [current, current, per_j1 hu t ht, hq.profileA.per t]

theorem twist (hq : q.Nice P 2) {z : ℂ} (hu : Twist P z u) : Twist P z (current q u) := by
  intro t
  funext x i
  rw [Pi.smul_apply, Pi.smul_apply, current, current, hu.j1, hq.periodicA]
  simp only [flux_eq, Pi.smul_apply, Prod.smul_snd, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm ..

theorem div_current (hq : q.Nice P 2) (hu : u.Class 2 univ) (t : ℝ) (x : V 3) :
    divg (current q u).uncurry (tx t x) =
      (∑ j, divA q.a t x j • (u.j1 t x).2 j) + boxJet (q.a t x) (u.j2 t x).2 := by
  rw [current_eq, divg]
  have a := hq.profileA.cd.differentiable (by decide) (tx t x)
  have v := (grad_cd hu).differentiable one_ne_zero (tx t x)
  have d (i : Fin 4) :
      pd i (grad u.uncurry) (tx t x) = (u.j2 t x).2 i :=
    funext fun j => (pd_apply v j).symm
  simp_rw [pd_bilinear flux a v, d, Ground.uncurry_tx, Pi.add_apply, flux_eq]
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  simp only [divA, Finset.sum_smul]
  rfl

variable [DecidableEq I]

def lower_part (q : DivLC I) (u : Ground (I → ℂ)) (t : ℝ) (x : V 3) : I → ℂ :=
  (∑ j, ((q.b t x j).map Complex.ofReal).mulVec ((u.j1 t x).2 j)) +
    ((q.c t x).map Complex.ofReal).mulVec (u t x)

omit [Fintype I] in
theorem to_complex (B : Matrix I I ℝ) (a : ℝ) :
    (B + a • 1).map Complex.ofReal = (B.map Complex.ofReal + a • 1) := by
  ext i j
  simp [Matrix.one_apply, apply_ite Complex.ofReal]

theorem wave (hq : q.Nice P 2) (hu : u.Class 2 univ) (t : ℝ) (x : V 3) :
    wcC q.lc u t x = -(divg (current q u).uncurry (tx t x) + lower_part q u t x) := by
  rw [div_current hq hu, wcC, LC.resid, LC.lower]
  simp only [DivLC.lc, LC.toComplex, LC.a, LC.b, LC.c, to_complex, Matrix.add_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, Finset.sum_add_distrib]
  simp only [lower_part, Ground.j2, Ground.j1]
  abel

variable {q₀ : DivLC I} {u₀ : Ground (I → ℂ)} {d : Delay I}

theorem op_var (hq : q.Nice P 2) (hp : q₀.Nice P 2)
    (eb : q.b = q₀.b) (ec : q.c = q₀.c)
    (h : u₀.Class 2 univ) (e : op q.lc d u = op q₀.lc d u₀) :
    (op q.lc d (u - u₀)).uncurry = divg (current q u₀ - current q₀ u₀).uncurry := by
  rw [map_sub, e, op_delay q₀.lc d, op_delay q.lc d, LinearMap.add_apply, LinearMap.add_apply,
    add_sub_add_right_eq_sub, op_off _ h, op_off _ h]
  have a := (cd (smooth hq h)).differentiable (by decide)
  have b := (cd (smooth hp h)).differentiable (by decide)
  funext x
  rw [Ground.uncurry_apply, Pi.sub_apply, Pi.sub_apply, wave hq h, wave hp h, tx_sp]
  have l : lower_part q u₀ = lower_part q₀ u₀ := by
    funext t y
    rw [lower_part, eb, ec]
    rfl
  rw [neg_sub_neg, l, add_sub_add_right_eq_sub]
  change _ = divg ((current q u₀).uncurry - (current q₀ u₀).uncurry) x
  simp only [divg, pd_sub (a x) (b x), Pi.sub_apply, Finset.sum_sub_distrib]

theorem dn_var {R : V 4 → ℝ} {r δ : ℝ}
    (hw : Weight P R) (hq : q.Nice P 2) (hp : q₀.Nice P 2)
    (hu : u.Class 2 univ) (hb : InBall r u) (hd : 0 ≤ δ)
    (h : ∀ x, x ∈ cell P ∧ sp x ∉ outer r →
      R x * ‖(q.lc.uncurry x).a - (q₀.lc.uncurry x).a‖ ≤ δ) :
    dn (cell P) R (current q u - current q₀ u).uncurry ≤
      ‖flux (I := I)‖ * δ * zn (cell P) R u.uncurry := by
  have nn : 0 ≤ ‖flux (I := I)‖ * δ := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (show xn (cell P) R (grad u.uncurry) ≤ zn (cell P) R u.uncurry from
      le_add_of_nonneg_right (xn_nonneg ..)) nn)
  refine dn_le_mul (compact_cell _) hw.cont.continuousOn
    (hw.cont.inv₀ (fun x => (hw.pos x).ne')).continuousOn
    (cd ((smooth hq hu).sub (smooth hp hu))).continuous.continuousOn
    (grad_cd hu).continuous.continuousOn nn fun x hx => ?_
  change R x * ‖(current q u).uncurry x - (current q₀ u).uncurry x‖ ^ 2 ≤ _
  rw [current_eq, current_eq]
  refine bilin_weight (flux (I := I)) (a := q.a.uncurry x) (b := q₀.a.uncurry x)
    (v := grad u.uncurry x) (δ := δ) (hw.pos x) ?_
  by_cases g : sp x ∈ outer r
  · left
    have v := hb.j1 (x 0) _ g
    rw [Ground.j1, tx_sp] at v
    exact congrArg Prod.snd v
  · exact Or.inr (h x ⟨hx, g⟩)

end Variation

/-!
## A short estimate implies a Lipschitz estimate

`Estimate`: negative-order estimate for a wave operator (with delay).
On solution side control X; on source side allow an ordinary
function plus a divergence current. Stated on classical twisted
fields.

Thus we can compare solutions in X by forming the variation wave.
The flux difference is our current; its D norm is paid from Z of
one of the waves.
-/

namespace Short

structure Field (P : ℝ) (z : ℂ) (k : ℕ)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module ℂ E]
    (u : Ground E) : Prop where
  smooth : u.Class k univ
  per : u.Per univ
  twist : Twist P z u

theorem Field.sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module ℂ E]
    {P : ℝ} {z : ℂ} {k : ℕ} {u v : Ground E}
    (hu : Field P z k u) (hv : Field P z k v) : Field P z k (u-v) :=
  ⟨hu.smooth.sub hv.smooth, fun t ht x i => congrArg₂ (· - ·) (hu.per t ht x i) (hv.per t ht x i),
   hu.twist.sub hv.twist⟩

def price (P : ℝ) (R : V 4 → ℝ) (f : V 4 → I → ℂ) (g : Ground (Fin 4 → I → ℂ)) : ℝ :=
  dn (cell P) R (R • (f - divg g.uncurry)) + dn (cell P) R g.uncurry

theorem price_divg (P : ℝ) (R : V 4 → ℝ) (g : Ground (Fin 4 → I → ℂ)) :
    price P R (divg g.uncurry) g = dn (cell P) R g.uncurry := by simp [price, dn]

variable {K r P : Hy ℝ} {z : Hy ℂ} {R : Hy (V 4 → ℝ)} {u : Hy (Ground (I → ℂ))}

theorem field (h : Player r P z u) (k : ℕ) : Ev (Field P z k u) := by
  filter_upwards [h.cd k, h.per, h.twist] with _ a b c using ⟨a, b, c⟩

def Estimate (K r P : Hy ℝ) (z : Hy ℂ) (R : Hy (V 4 → ℝ))
    (L : Hy (Ground (LC I ℝ))) (d : Hy (Delay I)) : Prop :=
  ∀ {u : Hy (Ground (I → ℂ))} {f : Hy (V 4 → I → ℂ)} {g : Hy (Ground (Fin 4 → I → ℂ))},
    Ev (Field P z 32 u) → Ev (InBall r u) → Ev (Continuous f) → Ev (Field P z 1 g) →
    Ev ((op L d u).uncurry = f) →
    xn (cell P) R u.uncurry ≲[Budget.subpow 0 K] price P R f g

open Variation

theorem current_field {P : ℝ} {q : DivLC I} {u : Ground (I → ℂ)} {z : ℂ}
    (hq : q.Nice P 2) (hu : Field P z 2 u) : Field P z 1 (current q u) :=
  ⟨smooth hq hu.smooth, per hq hu.per, twist hq hu.twist⟩

variable [DecidableEq I] {q q₀ : Hy (DivLC I)} {d : Hy (Delay I)}
    {f u₀ : Hy (Ground (I → ℂ))} {δ : Hy ℝ}

theorem variation (hw : Ev (Weight P R)) (hq : Ev (q.Nice P 2)) (hq₀ : Ev (q₀.Nice P 2))
    (eb : Ev (q.b = q₀.b)) (ec : Ev (q.c = q₀.c)) (hs : Estimate K r P z R q.lc d)
    (hu : Player r P z u) (hu₀ : Wake K r P z R q₀.lc f u₀)
    (e : Ev (op q.lc d u = f)) (e₀ : Ev (op q₀.lc d u₀ = f))
    (hd : ∀ x : Hy (V 4), Ev (x ∈ cell P ∧ sp x ∉ outer r) →
      R x * ‖(q.lc.uncurry x).a - (q₀.lc.uncurry x).a‖ ≲[Budget.subpow 0 K] δ) :
    xn (cell P) R (u - u₀).uncurry ≲[Budget.subpow 0 K] δ * dn (cell P) R f.uncurry := by
  let g : Hy (Ground (Fin 4 → I → ℂ)) := current q u₀ - current q₀ u₀
  have hg : Ev (Field P z 1 g) := by
    filter_upwards [hq, hq₀, field hu₀.toPlayer 2] with _ a b c
    exact (current_field a c).sub (current_field b c)
  have cont : Ev (Continuous (divg g.uncurry)) :=
    hg.mono fun h => continuous_finsetSum _ fun i _ => Weak.cont_term (cd h.smooth) i
  have a := hs (filter_all _ => (¡(field hu 32)).sub ¡(field hu₀.toPlayer 32))
    (filter_all _ => (¡hu.ball).sub ¡hu₀.ball) cont hg
    (filter_all _ => op_var ¡hq ¡hq₀ ¡eb ¡ec ¡(hu₀.cd 2) ((¡e).trans (¡e₀).symm))
  simp only [price_divg] at a
  refine a.trans (Budget.Bound.trans ?_ ((Budget.Bound.refl δ).mul hu₀.zn_le))
  obtain ⟨C, hc, cp, h⟩ := (Budget.subpow 0 K).uniform
    (fun x => x ∈ cell P ∧ sp x ∉ outer r)
    (fun x => R x * ‖(q.lc.uncurry x).a - (q₀.lc.uncurry x).a‖) (fun _ => δ) hd
  let b := Budget.subpow 0 K
  refine b.of_at (b.mul (b.const ‖flux (I := I)‖) hc) ?_
  filter_upwards [hw, hq, hq₀, hu₀.cd 2, hu₀.ball, cp, h] with _ w a b c ball p h
  rw [abs_of_nonneg (dn_nonneg ..), abs_mul, abs_of_nonneg (zn_nonneg ..), ← mul_assoc, mul_assoc _ C]
  exact dn_var w a b c ball (mul_nonneg p.le (abs_nonneg _)) fun x hx =>
    (le_abs_self _).trans (h x hx)

end Short

/-! ## The short estimate by duality -/

namespace Short

variable {r P : ℝ} {R : V 4 → ℝ} {z : ℂ} {u s : Ground (I → ℂ)}
    {g : Ground (Fin 4 → I → ℂ)}

structure Probe (P : ℝ) (R : V 4 → ℝ) (z : ℂ) (u s : Ground (I → ℂ)) : Prop where
  field : Field P z 32 s
  small : dn (cell P) (R ∘ revT 0) s.uncurry ≤ 2 * xn (cell P) R u.uncurry
  detects : xn (cell P) R u.uncurry ^ 2 ≤
    4 * ‖∫ x in cell P, s.uncurry (revT P x) ⬝ᵥ u.uncurry x‖

theorem probe (hp : 0 < P) (hw : Weight P R) (hz : z ≠ 0) (hu : Field P z 32 u) :
    ∃ s, Probe P R z u s := by
  obtain ⟨s, a, b, c, d, e⟩ := Test.norming hp hw hz hu.smooth hu.per hu.twist
  refine ⟨revertTime P s, ⟨Turn.smooth _ a, Turn.per _ b, ?_⟩, ?_, ?_⟩
  · simpa only [inv_inv] using Turn.twist (inv_ne_zero hz) c
  · rwa [Turn.D hw]
  · simpa only [uncurry_revertTime, Function.comp_apply, Turn.twice] using e

omit [Fintype I] in
theorem shell (hr : r ∈ Icc 0.11 0.14) (hu : Continuous u.uncurry)
    (hb : InBall r u) (x : V 4) (hx : sp x ∉ ball r) : u.uncurry x = 0 := by
  have h := (mem_closure_outer (radius_pos hr) (radius_small hr)).mpr
    (not_lt.mp (mt mem_ball.mpr hx))
  have ct : Continuous (tx (x 0)) := (txCLE 3).continuous.comp (continuous_const.prodMk continuous_id)
  rw [← tx_sp x]
  exact EqOn.closure (fun y hy => (Ground.uncurry_tx _ _ _).trans (hb _ y hy))
    (hu.comp ct) continuous_const h

theorem switch (hr : r ∈ Icc 0.11 0.14) (hu : Continuous u.uncurry)
    (hb : InBall r u) {op : Ground (I → ℂ)} (e : ∀ t, EqOn (op t) (s t) (ball r)) (x : V 4) :
    s.uncurry (revT P x) ⬝ᵥ u.uncurry x = u.uncurry x ⬝ᵥ op.uncurry (revT P x) := by
  by_cases hx : sp x ∈ ball r
  · rw [dotProduct_comm, revT, Ground.uncurry_tx, Ground.uncurry_tx, e _ hx]
  · rw [shell hr hu hb x hx, zero_dotProduct, dotProduct_zero]

theorem proj (hg : Field P z 1 g) (i : Fin 4) : Field P z 1 (fun t x => g t x i) where
  smooth _ _ _ := (contDiff_pi.mp (cd hg.smooth) i).contDiffAt
  per t h x k := congrFun (hg.per t h x k) i
  twist t := funext fun x => congrFun (congrFun (hg.twist t) x) i

theorem cancel {x y z p a c : ℝ}
    (hp : 0 ≤ p) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hy : y ≤ 2*x) (hz : z ≤ c*y)
    (h : x^2 ≤ 4 * (a*z*p)) : x ≤ (8*a*c)*p := by
  rcases le_or_gt x 0 with h|hx
  · exact h.trans (by positivity)
  apply le_of_mul_le_mul_left _ hx
  calc
    _ ≤ 4 * (a*z*p) := by simpa only [sq] using h
    _ ≤ 4 * (a*(c*(2*x))*p) := by
      gcongr
      exact hz.trans (mul_le_mul_of_nonneg_left hy hc)
    _ = _ := by ring

variable [FloorAPI] {f : V 4 → I → ℂ}

theorem weak (hp : 0 < P) (hz : z ≠ 0) (hw : Weight P R)
    {v : Ground (I → ℂ)} (hv : Field P z⁻¹ 1 v) (hf : Continuous f) (hg : Field P z 1 g) :
    ‖∫ x in cell P, v.uncurry x ⬝ᵥ f x‖ ≤
      4 * Fintype.card I * zn (cell P) R v.uncurry * price P R f g := by
  refine Weak.pairing hw (cd hv.smooth) hf (cd hg.smooth) (fun i => ?_)
  simp_rw [← pd_apply ((cd hg.smooth).differentiable (by decide) _)]
  exact FloorAPI.slab_ibp hp (inv_ne_zero hz) hv.smooth hv.per hv.twist
    (proj hg i).smooth (proj hg i).per (by rw [inv_inv]; exact (proj hg i).twist) i

variable [DecidableEq I] {q : DivLC I} {d : FIR I} {v : Ground (I → ℂ)}

/-- Single pair estimate. `u` the field, `v` the backward response
to its probe (both `v` and probe `s` given on reversed cylinder).
By Green transposition and support the probe pairing amounts to
testing the source against `v`; integrate by parts again for the
current. Only needs Z control of the backward response. -/
theorem point (hr : r ∈ Icc 0.11 0.14) (hz : z ≠ 0) (hw : Weight P R)
    (hq : q.Nice P 2) (hl : Sea P q.lc) (hd : d.Firm r P)
    (hu : Field P z 32 u) (hb : InBall r u) (hf : Continuous f) (hg : Field P z 1 g)
    (e : (op q.lc (d.toDelay P) u).uncurry = f)
    (hs : Probe P R z u s) (hv : Field P z 2 v)
    (eq : ∀ t, EqOn (op q.back.lc (d.back.toDelay P) v t) (s t) (ball r))
    {C : ℝ} (hc : 0 ≤ C)
    (bound : |zn (cell P) (R ∘ revT 0) v.uncurry| ≤
      C * |dn (cell P) (R ∘ revT 0) s.uncurry|) :
    |xn (cell P) R u.uncurry| ≤ (8*(4*Fintype.card I)*C) * |price P R f g| := by
  have nn : 0 ≤ price P R f g := add_nonneg (dn_nonneg ..) (dn_nonneg ..)
  rw [abs_of_nonneg (zn_nonneg ..), abs_of_nonneg (dn_nonneg ..)] at bound
  rw [abs_of_nonneg (xn_nonneg ..), abs_of_nonneg nn]
  refine cancel nn (by positivity) hc hs.small bound (hs.detects.trans ?_)
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hp := one_pos.trans_le hl.period
  have green := FloorAPI.slab_green hq (fun t x => (hl.good t x).1.isSymm) hd.nice_one hp
    (hu.smooth.of_le (by decide)) hu.per hu.twist hv.smooth hv.per hv.twist
  simp_rw [switch hr (cd hu.smooth).continuous hb eq]
  have ha : v.Class 1 univ := hv.smooth.of_le (by decide)
  rw [← green, e, ← Turn.Z hw ha]
  simpa only [uncurry_revertTime, Function.comp_apply] using weak hp hz hw
    ⟨Turn.smooth P ha, Turn.per P hv.per, Turn.twist hz hv.twist⟩ hf hg

end Short

/-!
## Stabilize and apply duality

We cross two choices of principal coefficient, but use the same
stabilizing delay (it is chosen at the reference medium). Thus
there is no change-of-feedback term in `variation`. The delay
is standard — at the level of the reference — so its error in
each of the original wave equations is very tame.
-/

variable [DecidableEq I]

structure Helm (n : ℕ) (r P : Hy ℝ) (ref : Hy (DivLC I))
    (d : Hy (FIR I)) : Prop where
  std : Std n d
  firm : Ev (d.Firm r P)
  smooth : Ev (d.Nice P ⊤)
  zero : Ev (freeze false r P ref.lc d 0)

structure Fleet (n : ℕ) (K r P : Hy ℝ) (z : Hy ℂ) (R : Hy (V 4 → ℝ))
    (ref q : Hy (DivLC I)) (d : Hy (FIR I)) : Prop where
  active : Active r P ref
  helm : Helm n r P ref d
  upright : Upright n K r P R ref q
  low : ∀ x : Hy (V 4), Ev (sp x ∉ ball r) → 1 ≲[Budget.subpow n K] R x
  nz : Ev (1 ≤ ‖z‖)
  poly : ‖z‖ ≲[Budget.poly 0 K] 1

variable {n : ℕ} {K r P : Hy ℝ} {z : Hy ℂ} {R : Hy (V 4 → ℝ)}
    {ref q : Hy (DivLC I)} {d : Hy (FIR I)}

theorem stabilize [FloorAPI] (ha : Active r P ref) (h : Upright n K r P R ref q) :
    ∃ d : Hy (FIR I), Helm n r P ref d := by
  have a : Ev (∃ d : FIR I, d.Firm r P ∧ d.Nice P ⊤ ∧ freeze false r P ref.lc d 0) := by
    filter_upwards [h.forward.raw, ha.ice 1 le_rfl, ha.ice 32 (by decide), ha.ice 40 (by decide)]
      with _ c l m j
    norm_num at l m j
    exact FloorAPI.tune c l m j
  obtain ⟨d, s, e⟩ := (Std.ev_exists (k := n)
    (by ustd [h.forward.std_r, h.forward.std_P, h.forward.std_L])).mp a
  exact ⟨d, s, e.left, e.right.left, e.right.right⟩

theorem Active.high_back (ha : Active r P ref) :
    Ev (Icicle true r P ref.back.lc 32 0) := by
  simpa using ha.back 32 (by decide) (by decide)

namespace Fleet

variable (h : Fleet n K r P z R ref q d)
include h

theorem weight : Ev (Weight P R) := h.upright.forward.weight

theorem one : Ev (1 ≤ P) := h.upright.forward.raw.mono (·.period)
theorem pos : Ev (0 < P) := h.one.mono one_pos.trans_le

theorem zne : Ev (z ≠ 0) :=
  h.nz.mono fun a => norm_pos_iff.mp (one_pos.trans_le a)

theorem rate : Ev (Real.exp (0*P) ≤ ‖z‖) := by simpa using h.nz

theorem fort : Fort n K r P ref.lc q.lc R d d 0 :=
  Fort.of h.upright.forward (.refl h.helm.std h.helm.firm)
    (.const 0) (.of_forall le_rfl) h.helm.zero h.active.ice h.upright.ice
    (fun _ => h.helm.smooth.mono (·.of_le le_top))

theorem anti : Budget.subpow n K ≤ Budget.subpow 0 K :=
  h.upright.forward.huge.subpow_anti (Nat.zero_le _)

theorem back [FloorAPI] :
    Rig n K true r P ref.back.lc q.back.lc (R ∘ revT 0) d.back d.back 0 := by
  refine ⟨h.upright.backward, .refl (h.helm.std.map FIR.back)
    (filter_all _ => (¡h.helm.firm).back ¡h.pos),
    .const 0, .of_forall le_rfl, ?_, ?_, h.active.high_back⟩
  · filter_upwards [h.active.nice, h.upright.forward.raw, h.upright.backward.raw,
      h.helm.firm, h.active.ice 32 (by decide), h.helm.zero]
      with _ nice c cb f ice z
    exact FloorAPI.back_zero nice c cb f (by simpa using ice) z
  · simpa using h.active.back 1 le_rfl (by decide)

theorem estimate [FloorAPI] [RoofAPI] : Short.Estimate K r P z R q.lc (d.toDelay P) := by
  intro u f g hu hb hf hg e
  obtain ⟨s, hs⟩ := ev_exists.mp (filter_all _ => Short.probe ¡h.pos ¡h.weight ¡h.zne ¡hu)
  obtain ⟨v, a, b, t, eq, C, hc, pos, bound⟩ := h.back.backSolve h.rate (fun x hx =>
    h.low (revT 0 x) (by simpa only [revT, sp_tx] using hx)) h.upright.high_back
    (hs.mono (·.field.smooth)) (hs.mono (·.field.per)) (hs.mono (·.field.twist))
  let B := Budget.subpow 0 K
  exact B.of_at (B.mul (B.const (8*(4*Fintype.card I))) (h.anti hc))
    (filter_all _ => Short.point (¡h.upright.forward.raw).radius ¡h.zne ¡h.weight
      ¡h.upright.nice ¡h.upright.forward.sea ¡h.helm.firm
      ¡hu ¡hb ¡hf ¡hg ¡e ¡hs ⟨¡a, ¡b, ¡t⟩ ¡eq (¡pos).le ¡bound)

/-! ### Feedback error and conclusion -/

theorem level : Budget.level n ≤ Budget.subpow 0 K := by
  intro x hx
  obtain ⟨C, s, a⟩ := Budget.ok_level_iff.mp hx
  exact h.anti ((Budget.subpow n K).down (a.mono fun e => e.trans (le_abs_self _))
    (s.subpow_ok K))

theorem sends [RoofAPI] {b : Budget} (hb : Budget.subpow 0 K ≤ b) :
    ∀ j, Sends b P d j :=
  RoofAPI.sendStd h.upright.forward.std_P h.one h.helm.std h.fort.nice (h.level.trans hb)

theorem ok {x : Hy ℝ} (hx : Std n x) : (Budget.subpow 0 K).ok x :=
  h.anti (hx.subpow_ok K)

variable {u f : Hy (Ground (I → ℂ))}

theorem cheap (hu : Player r P z u) :
    dn (cell P) 1 u.uncurry ≲[Budget.subpow 0 K] xn (cell P) R u.uncurry := by
  obtain ⟨_, B, _, s, -, a, -⟩ := h.upright.forward.across.a.frames
  refine Budget.of_at _ (h.ok (s.map Real.sqrt)) ?_
  filter_upwards [a.left, h.weight, hu.cd 0] with _ g w c
  have hc := (cd c).continuous
  rw [abs_of_nonneg (dn_nonneg ..), abs_of_nonneg (xn_nonneg ..)]
  refine dn_le_mul (compact_cell _) continuousOn_const
    (w.cont.inv₀ (fun x => (w.pos x).ne')).continuousOn
    hc.continuousOn hc.continuousOn (Real.sqrt_nonneg _) fun x _ => ?_
  rw [Real.sq_sqrt (zero_le_one.trans g.one), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [← div_eq_mul_inv]
  exact (one_le_div (w.pos x)).mpr (g.bound x)

open Ground

variable [FloorAPI] [RoofAPI]

theorem wake (hu : Player r P z u) (hf : Player r P z f)
    (e : Ev (op q.lc (d.toDelay P) u = f)) :
    Wake K r P z R q.lc f u := by
  have dc := h.helm.smooth
  obtain ⟨C, s, c⟩ := (Std.ev_exists (k := n) (by ustd [h.helm.std])).mp
    (filter_all _ => (¡dc).bounded ¡h.pos)
  have err : Ev ((wcC q.lc u - f : Ground (I → ℂ)) = -d.act P u) := by
    filter_upwards [h.helm.firm, h.pos, hu.cd 2, e] with _ a p b eq
    rw [← eq, FloorAPI.op_eq _ a.nice_one p b]
    abel
  have cu : Ev (u.Class 0 (Icc 0 P)) := (hu.cd 0).mono (·.mono (subset_univ _))
  have sp := h.upright.forward.std_P
  refine ⟨hu, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a j
    have g := Budget.subpow_le_poly 0 K
    exact h.fort.price h.rate (h.anti.trans g) h.poly h.upright.smooth h.upright.poly
      (h.sends g) hu hf e j (a _)
  · exact (h.fort.toRig.mor h.rate (hu.cd _) hu.per hu.twist hu.ball (hf.cd _) e).mono h.anti
  · intro g a b t
    exact h.estimate (Short.field hu 32) hu.ball
      ((hf.cd 0).mono (fun s => (cd s).continuous))
      (filter_all _ => ⟨¡a, ¡b, ¡t⟩) (e.mono (congrArg Ground.uncurry))
  · filter_upwards [dc, h.pos, err] with _ a p eq
    rw [eq]
    exact (FloorAPI.profile a p _).cd.neg
  · intro x hx
    refine Budget.Bound.trans (Budget.of_at _
      (C := Fintype.card I * √P * C^3) (h.ok (by ustd [sp, s])) ?_) (h.cheap hu)
    filter_upwards [dc, h.pos, err, c, cu, hx] with _ a p eq b t hx
    rw [eq, Ground.uncurry_apply, Pi.neg_apply, Pi.neg_apply,
      abs_of_nonneg (norm_nonneg _), norm_neg, abs_of_nonneg (dn_nonneg ..)]
    exact FloorAPI.price a p b t _ hx.1 _
  · intro j
    have v : EvValid (Iso (E := I → ℝ) j (Icc 0 P)) := Ev.of_forall Iso_valid
    obtain ⟨D, hd, -, g⟩ := v.uniform_const (fun _ => True) d.sender 1
      (fun i _ => h.sends le_rfl j i)
    let A : Hy ℝ := Fintype.card I * √P * C^2
    have a : A ≲[Budget.subpow 0 K] 1 := (Budget.bound_one _).mpr
      (h.ok (by unfold A; ustd [sp, s]))
    refine ⟨A * D * dn (cell P) 1 u.uncurry, ?_, ?_⟩
    · filter_upwards [dc, h.pos, err, c, cu, g] with _ a p eq b t g
      rw [eq]
      exact Iso_valid.neg (FloorAPI.iso a p b (fun i => g i trivial) t)
    · simpa only [one_mul] using (a.mul hd).mul (h.cheap hu)

theorem solve (hf : Player r P z f) :
    ∃ u : Hy (Ground (I → ℂ)),
      Wake K r P z R q.lc f u ∧ Ev (op q.lc (d.toDelay P) u = f) := by
  obtain ⟨u, hu, e⟩ := h.fort.solve h.rate h.upright.smooth hf
  exact ⟨u, h.wake hu hf e, e⟩

end Fleet

public theorem galeAPI [FloorAPI] [RoofAPI] : GaleAPI where
  gale := by
    intro I _ _ n K r P z R ref q q₀ active a b low eb ec nz poly f hf
    obtain ⟨d, hd⟩ := stabilize active a
    have h : Fleet n K r P z R ref q d := ⟨active, hd, a, low, nz, poly⟩
    have h₀ : Fleet n K r P z R ref q₀ d := ⟨active, hd, b, low, nz, poly⟩
    obtain ⟨u, hu, e⟩ := h.solve hf
    obtain ⟨u₀, hu₀, e₀⟩ := h₀.solve hf
    exact ⟨u, u₀, hu, hu₀, fun _ =>
      Short.variation h.weight a.nice b.nice eb ec h.estimate hu.toPlayer hu₀ e e₀⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Storm.galeAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm
