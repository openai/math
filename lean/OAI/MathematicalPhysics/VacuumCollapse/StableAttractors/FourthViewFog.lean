module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewSmooth
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CBd
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewSmooth -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPartialScale -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDSupport -- internal
import Mathlib.Analysis.Calculus.BumpFunction.Normed -- internal
import Mathlib.Analysis.Calculus.ContDiff.Convolution

-- internal

/-!
# Smooth cutoffs to any set

`fog s r` (positive radius) equals 1 within `r` and 0 outside `2*r`; smooth with derivative
costs one factor `r⁻¹` per order. Translation-local; the definition does
not require regularity of `s`.

## Scaled convolution

Implementation for the smoothing operators. We use a single
mollifier notation `moll k h f x = ∫ k(y) f(x+h y) dy`, for a signed
compactly supported smooth kernel `k`. First prove differentiation on
both sides under global hypotheses, directly from convolution. Also
basic estimates with the positive kernel `dye` for `fog` and `blend`.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open scoped Accelerate FastAdditive

-- begin internal

namespace Paint

open Filter Topology MeasureTheory Set
open scoped ContDiff Convolution

variable {d : ℕ} {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

def moll (k : X d → ℝ) (h : ℝ) (f : X d → F) (x : X d) : F :=
  ∫ y, k y • f (x + h • y)

structure Kernel (k : X d → ℝ) : Prop where
  compact : HasCompactSupport k
  smooth : ContDiff ℝ ∞ k

section

variable {f : X d → F} {x : X d}

lemma jet_compact (hf : HasCompactSupport f) (w : List (Fin d)) :
    HasCompactSupport (pds w f) :=
  hf.of_isClosed_subset (isClosed_tsupport _) (tsupport_pds_subset ..)

lemma jet_smooth {n m : ℕ∞} (hf : ContDiff ℝ n f) (w : List (Fin d))
    (hm : m + w.length ≤ n) :
    ContDiff ℝ m (pds w f) :=
  contDiff_iff_contDiffAt.mpr fun _ => CAt.pds hf.contDiffAt w hm

lemma jet_conv {g : X d → E} (L : E →L[ℝ] F →L[ℝ] G) (hg : LocallyIntegrable g)
    (hc : HasCompactSupport f) (w : List (Fin d)) (hf : ContDiff ℝ w.length f) :
    pds w (g ⋆[L] f) = g ⋆[L] (pds w f) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    have hc' := jet_compact hc w
    have hd : ContDiff ℝ 1 (pds w f) :=
      jet_smooth (n := (i :: w).length) hf w (m := 1) (by simp [add_comm])
    funext x
    rw [pds_cons, ih (hf.of_le (by simp)), pd,
      (hc'.hasFDerivAt_convolution_right L hg hd x).fderiv]
    exact convolution_precompR_apply L hg (hc'.fderiv ℝ)
      (hd.continuous_fderiv one_ne_zero) x _

end

variable {k : X d → ℝ} {h : ℝ} {f : X d → F}

local notation "L" => (ContinuousLinearMap.lsmul ℝ ℝ (E := F))

private lemma conv_moll (hh : 0 < h) (k : X d → ℝ) (f : X d → F) (x : X d) :
    moll k h f x = (k ⋆[L] (fun y => f (-h • y))) (-h⁻¹ • x) := by
  rw [moll, convolution_def]
  have he (y : X d) : -h • (-h⁻¹ • x - y) = x + h • y := by
    rw [smul_sub, smul_smul, neg_mul_neg, mul_inv_cancel₀ hh.ne', one_smul, neg_smul]
    abel
  simp_rw [he]
  rfl

lemma Kernel.moll_smooth (hk : Kernel k) (hh : 0 < h)
    (hf : LocallyIntegrable (fun y => f (-h • y))) :
    ContDiff ℝ ∞ (moll k h f) := by
  rw [funext (conv_moll hh k f)]
  exact (hk.compact.contDiff_convolution_left L hk.smooth hf).comp
    (by change ContDiff ℝ ∞ (fun y => -h⁻¹ • y); fun_prop)

lemma Kernel.jet_moll (hk : Kernel k) (hh : 0 < h)
    (hf : LocallyIntegrable (fun y => f (-h • y)))
    (w : List (Fin d)) (x : X d) :
    pds w (moll k h f) x = (-h⁻¹)^w.length • moll (pds w k) h f x := by
  rw [funext (conv_moll hh k f), conv_moll hh]
  have hs := hk.smooth.of_le (m := w.length) (by exact_mod_cast (le_top : (w.length : ℕ∞) ≤ ⊤))
  rw [pds_comp_smul]
  simp_rw [← convolution_flip L, jet_conv (L).flip hf hk.compact w hs]

lemma Kernel.jet_moll' (hk : Kernel k) (hh : 0 < h) (w : List (Fin d))
    (hf : ContDiff ℝ w.length f) (hc : HasCompactSupport f) :
    pds w (moll k h f) = moll k h (pds w f) := by
  have hc' : HasCompactSupport (fun y => f (-h • y)) :=
    hc.comp_homeomorph (Homeomorph.smulOfNeZero (-h) (neg_ne_zero.mpr hh.ne'))
  have hf' : ContDiff ℝ w.length (fun y => f (-h • y)) := by fun_prop
  have hk' : LocallyIntegrable k := hk.smooth.continuous.locallyIntegrable
  funext x
  rw [funext (conv_moll hh k f), conv_moll hh, pds_comp_smul,
    jet_conv L hk' hc' w hf', pds_comp_smul]
  simp only [convolution_def, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [map_smul, smul_smul, ← mul_pow, neg_mul_neg,
    inv_mul_cancel₀ hh.ne', one_pow, one_smul]

lemma Kernel.jet (hk : Kernel k) (w : List (Fin d)) : Kernel (pds w k) :=
  ⟨jet_compact hk.compact _, jet_smooth hk.smooth _ le_top⟩

lemma Kernel.integrable (hk : Kernel k) : Integrable k :=
  hk.smooth.continuous.integrable_of_hasCompactSupport hk.compact

lemma Kernel.norm_moll_le (hk : Kernel k) (x : X d) {b : ℝ}
    (hb : ∀ y ∈ tsupport k, ‖f (x+h • y)‖ ≤ b) :
    ‖moll k h f x‖ ≤ (∫ y, |k y|) * b := by
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (hk.integrable.norm.mul_const b)
    (Eventually.of_forall fun y => ?_)
  rw [norm_smul]
  by_cases hy : k y = 0
  · simp [hy]
  exact mul_le_mul_of_nonneg_left (hb y (subset_closure hy)) (norm_nonneg _)

/-! ## The positive kernel -/

lemma dye_nonneg (y : X d) : 0 ≤ dye d y :=
  (spot d).nonneg_normed y

lemma dye_mass (d : ℕ) : ∫ y, dye d y = 1 :=
  (spot d).integral_normed

lemma dye_support (d : ℕ) : tsupport (dye d) ⊆ Metric.closedBall 0 (1/4) :=
  (spot d).tsupport_normed_eq.subset

lemma dye_kernel (d : ℕ) : Kernel (dye d) :=
  ⟨(isCompact_closedBall ..).of_isClosed_subset (isClosed_tsupport _) (dye_support d),
    (spot d).contDiff_normed⟩

lemma norm_moll_dye_le (x : X d) {b : ℝ}
    (hb : ∀ y ∈ tsupport (dye d), ‖f (x+h • y)‖ ≤ b) :
    ‖moll (dye d) h f x‖ ≤ b := by
  refine ((dye_kernel d).norm_moll_le x hb).trans ?_
  simp_rw [abs_of_nonneg (dye_nonneg _), dye_mass, one_mul]
  exact le_rfl

/-! ## Positive smoothing of bounded data -/

structure Wash (f : X d → F) (b : ℝ) : Prop where
  meas : StronglyMeasurable f
  bound (x : X d) : ‖f x‖ ≤ b

variable {b : ℝ}

omit [NormedSpace ℝ F] in
lemma Wash.loc (hf : Wash f b) (h : ℝ) :
    LocallyIntegrable (fun y => f (-h • y)) := by
  have hm : StronglyMeasurable (fun y => f (-h • y)) :=
    hf.meas.comp_measurable (by fun_prop)
  intro x
  exact ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x one_pos,
    Integrable.mono' (integrableOn_const (C := b)
      ((isCompact_closedBall ..).measure_lt_top.ne))
      hm.aestronglyMeasurable (Eventually.of_forall fun _ => hf.bound _)⟩

lemma Wash.integrable (hf : Wash f b) (x : X d) (h : ℝ) :
    Integrable (fun y => dye d y • f (x + h • y)) := by
  have hd := dye_kernel d
  refine (hd.integrable.norm.mul_const b).mono'
    (hd.smooth.continuous.aestronglyMeasurable.smul
      (hf.meas.comp_measurable (by fun_prop)).aestronglyMeasurable)
    (Eventually.of_forall fun y => ?_)
  dsimp
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hf.bound _) (norm_nonneg _)

lemma wash_bound (d k : ℕ) :
    ∃ C > 0, ∀ (h b : ℝ), 0 < h → ∀ f : X d → F, Wash f b →
      ∀ (x : X d) (w : List (Fin d)), w.length ≤ k →
        ‖pds w (moll (dye d) h f) x‖ ≤ C * b * h⁻¹ ^ w.length := by
  let cost (w : List (Fin d)) := ∫ y, |pds w (dye d) y|
  let vec := (i : Fin (k+1)) × List.Vector (Fin d) i.val
  obtain ⟨C, hC⟩ := (finite_range (fun w : vec => cost w.2.val)).bddAbove
  refine ⟨max 1 C, zero_lt_one.trans_le (le_max_left ..), fun h b hh f hf x w hw => ?_⟩
  have hd := dye_kernel d
  have hb : 0 ≤ b := (norm_nonneg _).trans (hf.bound x)
  rw [hd.jet_moll hh (hf.loc h), norm_smul, norm_pow, norm_neg,
    Real.norm_of_nonneg (show 0 ≤ h⁻¹ by positivity), mul_comm _ ‖_‖]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine ((hd.jet w).norm_moll_le x (fun _ _ => hf.bound _)).trans ?_
  refine mul_le_mul_of_nonneg_right ((hC ?_).trans (le_max_right ..)) hb
  exact ⟨⟨⟨_, Nat.lt_succ_of_le hw⟩, w, rfl⟩, rfl⟩

lemma wash_sym (G : Gauge) {δ a : ℋ ℝ} (hr : Ev (0 < δ))
    {g : ℋ (X d → F)} (hg : Ev (Wash g a)) (x : ℋ (X d)) :
    G.Sym ⊤ (moll (dye d) δ g) x (fun _ => δ⁻¹) a := by
  refine ⟨fun n hn => ?_, fun w _ _ => ?_⟩
  · evt [hr, hg]
    exact CAt.lower ((dye_kernel d).moll_smooth hr (hg.loc δ)).contDiffAt hn
  · obtain ⟨C, hC, h⟩ := wash_bound (F := F) d w.length
    refine Gauge.Dom.of_const (C := C) ?_
    evt [hr, hg]
    simpa only [List.map_const', List.prod_replicate, ← mul_assoc] using
      (h δ a hr g hg x w le_rfl).trans
        (show C * a * δ⁻¹ ^ w.length ≤ C * |a * δ⁻¹ ^ w.length| by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (le_abs_self _) hC.le)

/-! ## Positive smoothing of an indicator -/

variable {s : Set (X d)} {r : ℝ} {x : X d}

lemma mark_range : mark s r x ∈ Icc (0:ℝ) 1 := by
  unfold mark
  by_cases h : x ∈ Metric.thickening (3*r/2) s <;> simp [h]

lemma mark_wash : Wash (mark s r) 1 :=
  ⟨stronglyMeasurable_const.indicator Metric.isOpen_thickening.measurableSet,
    fun _ => le_trans (Real.norm_of_nonneg mark_range.1).le mark_range.2⟩

lemma fog_moll : fog s r = moll (dye d) r (mark s r) := rfl

lemma small (hr : 0 < r) {u : X d} (hu : dye d u ≠ 0) (x : X d) :
    dist (x + r • u) x ≤ r/4 := by
  have hu' : ‖u‖ ≤ 1/4 := by
    simpa using dye_support d (subset_closure hu)
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
  linarith [mul_le_mul_of_nonneg_left hu' hr.le]

lemma fog_env (hr : 0 < r) {a : ℝ}
    (ha : ∀ z, dist z x < r/2 → mark s r z = a) :
    fog s r =ᶠ[𝓝 x] fun _ => a := by
  filter_upwards [Metric.ball_mem_nhds x (show 0 < r/4 by positivity)] with y hy
  rw [fog_moll, moll]
  have he : ∫ u, dye d u * a = a := by rw [integral_mul_const, dye_mass, one_mul]
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun u => ?_)) he
  by_cases hu : dye d u = 0
  · simp [hu]
  rw [Metric.mem_ball] at hy
  have hdist : dist (y + r • u) x < r/2 := by
    linarith [small hr hu y, dist_triangle (y + r • u) y x]
  simpa using congrArg (fun c => dye d u * c) (ha _ hdist)

end Paint

open MeasureTheory Paint

-- end internal

/-! ## Public cutoff API -/

public section

open Filter Topology
open scoped ContDiff

variable {d : ℕ} {r : ℝ} {s t : Set (X d)} {x y : X d}

-- For uniformity with remaining fog API; no positivity needed for these two

set_option linter.unusedVariables false in
lemma fog_nonneg (hr : 0 < r) (s : Set (X d)) (x : X d) : 0 ≤ fog s r x := /-impl-/ by
  rw [fog_moll, moll]
  exact integral_nonneg fun u => mul_nonneg (dye_nonneg u) mark_range.1

set_option linter.unusedVariables false in
lemma fog_le_one (hr : 0 < r) (s : Set (X d)) (x : X d) : fog s r x ≤ 1 := /-impl-/ by
  rw [fog_moll]
  exact (le_abs_self _).trans (norm_moll_dye_le x fun _ _ => mark_wash.bound _)

lemma fog_contDiff (hr : 0 < r) (s : Set (X d)) : ContDiff ℝ ∞ (fog s r) := /-impl-/
  (dye_kernel d).moll_smooth hr (mark_wash.loc r)

lemma fog_cAt (hr : 0 < r) (s : Set (X d)) (x : X d) : CAt ⊤ (fog s r) x := /-impl-/
  (fog_contDiff hr s).contDiffAt

lemma fog_eventually_one (hr : 0 < r) (hy : y ∈ s) (hxy : dist x y ≤ r) :
    fog s r =ᶠ[𝓝 x] fun _ => 1 := /-impl-/ by
  refine fog_env hr (fun z hz => Set.indicator_of_mem
    (Metric.mem_thickening_iff.mpr ⟨y, hy, ?_⟩) _)
  linarith [dist_triangle z x y]

lemma fog_eventually_zero (hr : 0 < r) (hx : ∀ y ∈ s, 2 * r ≤ dist x y) :
    fog s r =ᶠ[𝓝 x] fun _ => 0 := /-impl-/ by
  refine fog_env hr (fun z hz => Set.indicator_of_notMem (fun h => ?_) _)
  obtain ⟨y, hy, hlt⟩ := Metric.mem_thickening_iff.mp h
  linarith [dist_triangle x z y, dist_comm x z, hx y hy]

lemma fog_eq_one (hr : 0 < r) (hy : y ∈ s) (hxy : dist x y ≤ r) : fog s r x = 1 := /-impl-/
  (fog_eventually_one hr hy hxy).self_of_nhds

lemma fog_of_mem (hr : 0 < r) (hx : x ∈ s) : fog s r x = 1 := /-impl-/
  fog_eq_one hr hx (by simpa using hr.le)

lemma fog_eq_zero (hr : 0 < r) (hx : ∀ y ∈ s, 2 * r ≤ dist x y) : fog s r x = 0 := /-impl-/
  (fog_eventually_zero hr hx).self_of_nhds

lemma near_of_mem_tsupport_fog (hr : 0 < r) (hx : x ∈ tsupport (fog s r)) :
    ∃ y ∈ s, dist x y < 2 * r := /-impl-/ by
  by_contra! h
  exact notMem_tsupport_iff_eventuallyEq.mpr (fog_eventually_zero hr h) hx

lemma near_of_fog_ne (hr : 0 < r) (hx : fog s r x ≠ 0) :
    ∃ y ∈ s, dist x y < 2 * r := /-impl-/
  near_of_mem_tsupport_fog hr (subset_closure hx)

lemma fog_tsupport (hr : 0 < r) (s : Set (X d)) :
    tsupport (fog s r) ⊆ Metric.thickening (2 * r) s := /-impl-/
  fun _ h => Metric.mem_thickening_iff.mpr (near_of_mem_tsupport_fog hr h)

lemma fog_shift_le (hr : 0 < r)
    (h : ∀ z, ‖z‖ < 2 * r → x + z ∈ s → y + z ∈ t) :
    fog s r x ≤ fog t r y := /-impl-/ by
  rw [fog_moll, fog_moll]
  refine integral_mono (mark_wash.integrable ..) (mark_wash.integrable ..) fun u => ?_
  by_cases hu : dye d u = 0
  · simp [hu]
  refine mul_le_mul_of_nonneg_left ?_ (dye_nonneg u)
  by_cases hx : x + r • u ∈ Metric.thickening (3*r/2) s
  · obtain ⟨z, hz, hxz⟩ := Metric.mem_thickening_iff.mp hx
    have hl : ‖z - x‖ < 2*r := by
      rw [← dist_eq_norm]
      linarith [dist_triangle_left z x (x + r • u), small hr hu x]
    have hy : y + r • u ∈ Metric.thickening (3*r/2) t := by
      refine Metric.mem_thickening_iff.mpr
        ⟨_, h (z-x) hl (by simpa using hz), ?_⟩
      rw [dist_eq_norm, show y + r • u - (y + (z - x)) = x + r • u - z by abel]
      exact hxz
    simp [mark, hx, hy]
  · refine le_trans ?_ mark_range.1
    simp [mark, hx]

lemma fog_shift_eq (hr : 0 < r)
    (h : ∀ z, ‖z‖ < 2 * r → (x + z ∈ s ↔ y + z ∈ t)) :
    fog s r x = fog t r y := /-impl-/
  le_antisymm (fog_shift_le hr fun z hz => (h z hz).mp)
    (fog_shift_le hr fun z hz => (h z hz).mpr)

lemma fog_mono (hr : 0 < r) (h : s ⊆ t) (x : X d) :
    fog s r x ≤ fog t r x := /-impl-/
  fog_shift_le hr (fun _ _ hx => h hx)

lemma fog_periodic (hr : 0 < r) (h : ∀ x, x + y ∈ s ↔ x ∈ s) :
    Function.Periodic (fog s r) y := /-impl-/ by
  refine fun x => fog_shift_eq hr (fun z _ => ?_)
  rw [add_right_comm]
  exact h _

lemma fog_bound (d k : ℕ) :
    ∃ C > 0, ∀ r : ℝ, 0 < r → ∀ (s : Set (X d)) (x : X d) (w : List (Fin d)),
      w.length ≤ k → ‖pds w (fog s r) x‖ ≤ C * r⁻¹ ^ w.length := /-impl-/ by
  obtain ⟨C, hC, h⟩ := wash_bound (F := ℝ) d k
  refine ⟨C, hC, fun r hr s x w hw => ?_⟩
  rw [fog_moll]
  simpa using h r 1 hr (mark s r) mark_wash x w hw

lemma fog_cBd (d k : ℕ) :
    ∃ C > 0, ∀ r : ℝ, 0 < r → ∀ s : Set (X d),
      CBd k (fog s r) (C * max r⁻¹ 1 ^ k) := /-impl-/ by
  obtain ⟨C, hC, h⟩ := fog_bound d k
  refine ⟨C, hC, fun r hr s => ⟨(fog_contDiff hr s).of_le ?_, fun w hw x =>
    (h r hr s x w hw).trans (mul_le_mul_of_nonneg_left ?_ hC.le)⟩⟩
  · exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤)
  · exact (pow_le_pow_left₀ (by positivity) (le_max_left ..) _).trans
      (pow_le_pow_right₀ (le_max_right ..) hw)

lemma fog_sym (G : Gauge) {δ : ℋ ℝ} (hr : Ev (0 < δ))
    (S : ℋ (Set (X d))) (p : ℋ (X d)) :
    G.Sym ⊤ (fog S δ) p (fun _ => δ⁻¹) 1 := /-impl-/
  wash_sym G hr (Ev.all mark_wash) p

lemma fog_band {K : Scale} {δ : ℋ ℝ} {a : ℝ} (hr : Ev (0 < δ)) (ha : K.Lo (-a) δ)
    (S : ℋ (Set (X d))) :
    (View.all K (X d)).Band 0 a 0 (fog S δ) := /-impl-/ by
  have hd : K.Bd a δ⁻¹ := by simpa using ha.inv
  refine View.Band.of_sym fun y _ => ?_
  simp only [View.all, Real.rpow_zero, one_mul]
  exact (fog_sym K.g hr S y).cost (fun _ => hd.dom)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
