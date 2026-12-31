module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.Short.Cycle.Cycle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.WaveAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Stress
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSymm
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.Short.CycleBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.WaveSmall

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AnalysisCompactIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.SobolevFourierModes

/-!
# Uniform energy bounds on a cycle

Basic energy estimate by integration of the stress current. Higher
levels by commuting with spatial derivatives. In high levels the norms
of high derivatives of coefficients may be large; we track polynomial
losses in these norms. Crucially, for propagation of state energy level
to the *same* level, the loss on the diagonal is bounded in terms of
low norms only.

* `Test.energy`: local equation. `Pay` tracks polynomial loss,
  `Safe` a diagonal estimate.
* `solve`: method of steps, scaling wave small-data existence.
* `Case`: universal family to extract uniform constants.
  `low` uses the method of steps with the local estimates; then `high`
  controls the signal directly by the low bound.
* `localize`: interior propagation by domain of dependence and masking.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.Short.Cycle.WP

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open Filter Set MeasureTheory
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealArith

open PDE WJ Prolong

sb_fix_matrix

local notation "X" => V 4
local notation "Y" => V 3
local notation "M" => Mat 4 4

section Local

section Gronwall

open Real (exp)

private lemma gron_forward {u g f : ℝ → ℝ} {t C : ℝ}
    (ht : 0 ≤ t) (hC : 0 ≤ C)
    (hu : ∀ x ∈ Icc 0 t, HasDerivAt u (g x) x)
    (hg : ContinuousOn g (Icc 0 t)) (hf : ContinuousOn f (Icc 0 t))
    (hn : ∀ x, 0 ≤ f x) (hle : ∀ x ∈ Icc 0 t, g x ≤ C * u x + f x) :
    exp (-C*t) * u t ≤ u 0 + ∫ x in 0..t, f x := by
  let w (x : ℝ) := exp (-C*x) * -C * u x + exp (-C*x) * g x
  have hc : ContinuousOn u (Icc 0 t) :=
    fun x hx => (hu x hx).continuousAt.continuousWithinAt
  have cw : ContinuousOn w (Icc 0 t) := by unfold w; fun_prop
  have d : ∀ x ∈ uIcc 0 t, HasDerivAt (fun y => exp (-C*y) * u y) (w x) x := by
    rw [uIcc_of_le ht]
    intro x hx
    have a : HasDerivAt (fun y : ℝ => -C*y) (-C) x := by
      simpa using (hasDerivAt_id' x).const_mul (-C)
    exact a.exp.fun_mul (hu x hx)
  have l : ∀ x ∈ Icc 0 t, w x ≤ f x := by
    intro x hx
    have e : exp (-C*x) ≤ 1 := Real.exp_le_one_iff.mpr (by rarith [hC*hx.1])
    unfold w
    rarith [(Real.exp_pos (-C*x))*(hle x hx), e*(hn x)]
  have eqn := intervalIntegral.integral_eq_sub_of_hasDerivAt d (cw.intervalIntegrable_of_Icc ht)
  rw [mul_zero, Real.exp_zero, one_mul] at eqn
  apply le_add_of_sub_left_le
  rw [← eqn]
  exact intervalIntegral.integral_mono_on ht (cw.intervalIntegrable_of_Icc ht)
    (hf.intervalIntegrable_of_Icc ht) l

private lemma gron {u g f : ℝ → ℝ} {a b t C : ℝ}
    (h0 : 0 ∈ Icc a b) (ht : t ∈ Icc a b) (hC : 0 ≤ C)
    (hu : ∀ x ∈ Icc a b, HasDerivAt u (g x) x)
    (hg : ContinuousOn g (Icc a b)) (hf : ContinuousOn f (Icc a b))
    (hn : ∀ x, 0 ≤ f x) (htn : 0 ≤ u t)
    (hle : ∀ x ∈ Icc a b, |g x| ≤ C * u x + f x) :
    u t ≤ (exp (-C*(b-a)))⁻¹ * (u 0 + ∫ x in Icc a b, f x) := by
  have hab := h0.1.trans h0.2
  rw [le_inv_mul_iff₀ (Real.exp_pos _), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab]
  have subint {r s : ℝ} (x : a ≤ r) (y : r ≤ s) (z : s ≤ b) :
      u 0 + (∫ x in r..s, f x) ≤ u 0 + (∫ x in a..b, f x) :=
    add_le_add le_rfl (intervalIntegral.integral_mono_interval x y z
      (Eventually.of_forall hn) (hf.intervalIntegrable_of_Icc hab))
  rcases le_total 0 t with pos | neg
  · have sub := Icc_subset_Icc h0.1 ht.2
    refine' le_trans ?_ (le_trans ?_ (subint h0.1 pos ht.2))
    · exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (show _ ≤ -C*t by rarith [hC*h0.1, hC*ht.2])) htn
    · exact gron_forward pos hC (fun x hx => hu x (sub hx)) (hg.mono sub)
        (hf.mono sub) hn (fun x hx => (le_abs_self _).trans (hle x (sub hx)))
  · refine' le_trans ?_ (le_trans ?_ (subint ht.1 neg h0.2))
    · exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (show _ ≤ -C*(-t) by rarith [hC*h0.2, hC*ht.1])) htn
    · have sub : MapsTo Neg.neg (Icc 0 (-t)) (Icc a b) := fun x hx =>
        ⟨by rarith [hx.2, ht.1], by rarith [hx.1, h0.2]⟩
      have d (x) (hx : x ∈ Icc 0 (-t)) :
          HasDerivAt (fun x => u (-x)) (-g (-x)) x := by
        simpa using! (hu _ (sub hx)).comp x (hasDerivAt_id' x).neg
      simpa only [Function.comp_apply, intervalIntegral.integral_comp_neg, neg_zero, neg_neg] using
        gron_forward (neg_nonneg.mpr neg) hC d (hg.comp continuousOn_neg sub).neg
          (hf.comp continuousOn_neg sub) (fun x => hn _) (fun x hx =>
            (neg_le_abs _).trans (hle _ (sub hx)))

end Gronwall

section Compare

private lemma compare {P E : Type} [TopologicalSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set P} (hK : IsCompact K) (f g : P × E → ℝ)
    (hf : Continuous f) (hg : Continuous g)
    (hp : ∀ a ∈ K, ∀ x ≠ (0 : E), 0 < g (a, x))
    (sf : ∀ a (c : ℝ) x, f (a, c • x) = c^2 * f (a, x))
    (sg : ∀ a (c : ℝ) x, g (a, c • x) = c^2 * g (a, x)) :
    ∃ C > 0, ∀ a ∈ K, ∀ x, f (a, x) ≤ C * g (a, x) := by
  have nn (x) (hx : x ∈ K ×ˢ Metric.sphere (0 : E) 1) : 0 < g x :=
    hp x.1 hx.1 x.2 (by
      have := hx.2; intro h; simp [h] at this)
  obtain ⟨C, hC⟩ := (hK.prod (isCompact_sphere (0 : E) 1)).bddAbove_image
    (hf.continuousOn.div hg.continuousOn fun x hx => (nn x hx).ne')
  refine ⟨max 1 C, zero_lt_one.trans_le (le_max_left ..), fun a ha x => ?_⟩
  by_cases z : x = 0
  · rw [z, show (0:E) = (0:ℝ) • x from (zero_smul ..).symm, sf, sg]
    simp
  let y := ‖x‖⁻¹ • x
  have hy : (a, y) ∈ K ×ˢ Metric.sphere (0 : E) 1 :=
    ⟨ha, by rw [Metric.mem_sphere, dist_zero_right]; exact norm_smul_inv_norm (𝕜 := ℝ) z⟩
  have h := (div_le_iff₀ (nn _ hy)).mp ((hC (mem_image_of_mem _ hy)).trans (le_max_right 1 C))
  rw [show x = ‖x‖ • y from (smul_inv_smul₀ (norm_ne_zero_iff.mpr z) _).symm, sf, sg]
  rw [mul_left_comm (max 1 C)]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

end Compare

section Stress

open Gate hiding Jet1

variable [StressAPI] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {K : Set M} {B : Fiber E}

private lemma stress_bounds (hK : IsCompact K) (hk : ∀ a ∈ K, GoodWave a)
    (hB : PosFiber B) :
    ∃ C > 0, ∃ D > 0, ∀ a ∈ K, ∀ j,
      ‖j‖^2 ≤ C * stress a B j 0 ∧ stress a B j 0 ≤ D * ‖j‖^2 := by
  let f (x : M × Jet1 E) := ‖x.2‖^2
  let g (x : M × Jet1 E) := stress x.1 B x.2 0
  have hf : Continuous f := continuous_snd.norm.pow 2
  have hg : Continuous g := (continuous_apply 0).comp
    (continuous_stress continuous_fst continuous_const continuous_snd)
  have sf : ∀ a (c : ℝ) j, f (a, c • j) = c^2 * f (a, j) := by
    intros; simp [f, norm_smul, mul_pow]
  have sg : ∀ a (c : ℝ) j, g (a, c • j) = c^2 * g (a, j) := by
    intros; simp [g, stress_smul]
  obtain ⟨C, C0, hc⟩ := compare hK f g hf hg
    (fun a ha _ => StressAPI.positive (hk a ha) hB) sf sg
  obtain ⟨D, D0, hd⟩ := compare hK g f hg hf
    (fun _ _ _ hj => pow_pos (norm_pos_iff.mpr hj) 2) sg sf
  exact ⟨C, C0, D, D0, fun a ha j => ⟨hc a ha j, hd a ha j⟩⟩

private lemma div_bound (hK : IsCompact K) (hk : ∀ a ∈ K, GoodWave a)
    (hB : PosFiber B) (R S : ℝ) :
    ∃ C > 0, ∀ a ∈ K, ∀ da : Fin 4 → M, ‖da‖ ≤ R → ∀ b : Drift E, ‖b‖ ≤ S →
      ∀ j e, |rawbulk a da B 0 j (b j + e)| ≤ C * (stress a B j 0 + ‖e‖^2) := by
  have hc := (hK.prod (isCompact_closedBall (0 : Fin 4 → M) R)).prod
    (isCompact_closedBall (0 : Drift E) S)
  let P := (((M × (Fin 4 → M)) × Drift E) × Jet1 E × E)
  let f (x : P) := |rawbulk x.1.1.1 x.1.1.2 B 0 x.2.1 (x.1.2 x.2.1 + x.2.2)|
  let g (x : P) := stress x.1.1.1 B x.2.1 0 + ‖x.2.2‖^2
  have hf : Continuous f := by
    unfold f
    apply Continuous.abs
    apply continuous_rawbulk <;> fun_prop
  have hg : Continuous g := by
    have hs : Continuous (fun x : P => stress x.1.1.1 B x.2.1) :=
      continuous_stress continuous_fst.fst.fst continuous_const continuous_snd.fst
    unfold g
    fun_prop
  refine Exists.imp ?_ (compare hc f g hf hg ?_ ?_ ?_)
  · rintro C ⟨C0, h⟩
    refine ⟨C0, fun a ha da hd b hb j e => h ((a, da), b) ?_ (j, e)⟩
    exact ⟨⟨ha, mem_closedBall_zero_iff.mpr hd⟩, mem_closedBall_zero_iff.mpr hb⟩
  · rintro ⟨⟨a, da⟩, b⟩ ha ⟨j, e⟩ he
    change 0 < stress a B j 0 + ‖e‖^2
    by_cases z : j = 0
    · have hne : e ≠ 0 := fun w => he (Prod.ext z w)
      have h0 : stress a B 0 = 0 := by simpa using stress_smul a B 0 j
      rw [z, h0, Pi.zero_apply, zero_add]
      exact pow_pos (norm_pos_iff.mpr hne) 2
    · exact add_pos_of_pos_of_nonneg (StressAPI.positive (hk a ha.1.1) hB z)
        (sq_nonneg _)
  · intros
    simp [f, ← smul_add, rawbulk_smul, abs_mul]
  · intros
    simp [g, stress_smul, norm_smul, mul_pow, mul_add]

end Stress

section Basic

open Gate hiding Jet1

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Set ℝ} {t : ℝ} {u : X → E}

private lemma balance {j : X → X} (hI : IsOpen I)
    (hj : Regular I j) (ht : t ∈ I) :
    ContDiffAt ℝ 1 (fun s => ∫ y, j (tx s y) 0 ∂vol) t ∧
    HasDerivAt (fun s => ∫ y, j (tx s y) 0 ∂vol)
      (∫ y, currentDiv j (tx t y) ∂vol) t ∧
    Continuous (fun y => j (tx t y) 0) ∧
    Continuous (fun y => currentDiv j (tx t y)) := by
  let f (i : Fin 4) (x : X) := j x i
  have hf (i) : Regular I (f i) := hj.clm (ContinuousLinearMap.proj _)
  have m (y : Y) : tx t y ∈ slab I := (tx_mem_slab ..).mpr ht
  have d : ∀ y ∈ cube, ContDiffAt ℝ 1
      (fun p : ℝ × Y => f 0 (tx p.1 p.2)) (t, y) := by
    intro y _
    exact (((hf 0).cdAt hI (m y)).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).comp (t, y)
      (contDiffAt_fst.tx contDiffAt_snd)
  refine ⟨contDiffAt_setIntegral_compact isCompact_cube d (by simp), ?_⟩
  have c (i) : Continuous (fun y => pd i (f i) (tx t y)) :=
    (((hf i).pd hI i).slice ht).smooth.continuous
  refine ⟨?_, ((hf 0).slice ht).smooth.continuous, continuous_finsetSum _ fun i _ => c i⟩
  have hz (i : Fin 3) : (∫ y, pd i.succ (f i.succ) (tx t y) ∂vol) = 0 := by
    have eqn (y) : pd i.succ (f i.succ) (tx t y) = pd i (slice (f i.succ) t) y :=
      (pd_tx_right ((hf i.succ).diff hI (m y)) i).symm
    simp_rw [eqn]
    have r := (hf i.succ).slice ht
    exact integral_fderiv r.per (r.smooth.of_le (by simp)) _
  have eqt (y) : pd 0 (f 0) (tx t y) = deriv (fun s => f 0 (tx s y)) t :=
    (hasDerivAt_tx_left ((hf 0).diff hI (m y))).deriv.symm
  change HasDerivAt _ (∫ y, ∑ i, pd i (f i) (tx t y) ∂vol) _
  rw [integral_finsetSum _ (fun i _ => integrable_vol (c i)), Fin.sum_univ_succ]
  simp only [hz, Finset.sum_const_zero, add_zero, eqt]
  exact hasDerivAt_setIntegral_compact isCompact_cube d

private lemma grad_small {n : ℕ} {w : V n → E} {x}
    (hw : ContDiffAt ℝ ((0:ℕ) + 1) w x) :
    ‖grad w x‖ ≤ jnorm 1 w x := by
  rw [← jnorm_zero]
  exact jnorm_grad hw

private lemma jet_small {x : X} (hu : ContDiffAt ℝ ((0:ℕ) + 1) u x) :
    ‖j1 u x‖ ≤ jnorm 1 u x :=
  max_le (norm_le_jnorm 1 u x) (grad_small hu)

private lemma jet_large {x : X} (hu : ContDiffAt ℝ ((0:ℕ) + 1) u x) :
    jnorm 1 u x ≤ 5 * ‖j1 u x‖ := by
  refine (jnorm_succ_grad hu).trans ?_
  rw [jnorm_zero, jnorm_zero]
  push_cast
  have a : ‖u x‖ ≤ ‖j1 u x‖ := le_max_left ..
  have b : ‖grad u x‖ ≤ ‖j1 u x‖ := le_max_right ..
  rarith [a, b]

private lemma at_energy (hI : IsOpen I) (hu : Regular I u) (ht : t ∈ I) :
    atNorm 1 u t ≤ 5 * energy 1 (state u t) := by
  have a := (hu.state hI ht).fst
  have b := (hu.state hI ht).snd
  apply atNorm_le_of (((a.spNorm_ball 1).ladd (b.spNorm_ball 0)).lcmul
    (by norm_num : (0:ℝ) ≤ 5))
  intro y
  have m : tx t y ∈ slab I := (tx_mem_slab ..).mpr ht
  refine (jet_large (hu.cd_succ hI m)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply max_le
  · exact le_add_of_le_of_nonneg (norm_le_jnorm 1 (state u t).1 y) (jnorm_nonneg ..)
  · apply (pi_norm_le_iff_of_nonneg (add_nonneg (jnorm_nonneg ..) (jnorm_nonneg ..))).mpr
    intro i
    cases i using Fin.cases with
    | zero => exact le_add_of_nonneg_of_le (jnorm_nonneg ..) (norm_le_jnorm 0 (state u t).2 y)
    | succ i =>
      change ‖gradSp u (tx t y) i‖ ≤ _
      rw [← grad_slice (hu.diff hI m)]
      exact le_add_of_le_of_nonneg ((norm_le_pi_norm _ i).trans
        (grad_small (a.cd_succ y))) (jnorm_nonneg ..)

private lemma energy_aux (a b : ℝ) (hz : 0 ∈ Icc a b)
    (A D C : ℝ) (hA : 0 < A) (hD : 0 < D) (hC : 0 < C) :
    ∃ L > 0, ∀ ⦃I u f j⦄, Range I (Icc a b) →
      Regular I (u : X → E) → Regular I (f : X → E) → Regular I (j : X → X) →
      (∀ x ∈ slab (Icc a b),
        ‖j1 u x‖^2 ≤ A * j x 0 ∧ j x 0 ≤ D * ‖j1 u x‖^2 ∧
        |currentDiv j x| ≤ C * (j x 0 + ‖f x‖^2)) →
      full (Icc a b) 1 u ≤ L * (energy 1 (state u 0) + bulk (Icc a b) 0 f) := by
  let w := (Real.exp (-C*(b-a)))⁻¹
  have hw : 0 < w := inv_pos.mpr (Real.exp_pos _)
  have hw' : 0 < (25*A) * (w * (D*25 + C)) := by positivity
  refine ⟨_, Real.sqrt_pos.mpr hw', ?_⟩
  intro I u f j hJ hu hf hj h
  let e (t : ℝ) := ∫ y, j (tx t y) 0 ∂vol
  have bal (t) (ht : t ∈ Icc a b) := balance hJ.isOpen hj (hJ.subset ht)
  have sqcont (t) (ht : t ∈ Icc a b) :
      Continuous (fun y => jnorm 1 u (tx t y) ^ 2) :=
    (hu.slice_cont hJ.isOpen (hJ.subset ht) (m := 1)).pow 2
  have init : e 0 ≤ D * (5 * energy 1 (state u 0))^2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (atNorm_nonneg ..)
      (at_energy hJ.isOpen hu (hJ.subset hz)) 2) hD.le)
    rw [hu.atNorm_sq hJ.isOpen (hJ.subset hz), ← integral_const_mul]
    apply integral_mono (integrable_vol (bal 0 hz).2.2.1)
      ((integrable_vol (sqcont 0 hz)).const_mul _)
    intro y
    have m := (tx_mem_slab _ y).mpr hz
    exact (h _ m).2.1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (jet_small (hu.cd_succ hJ.isOpen (hJ.slab m))) 2) hD.le)
  obtain ⟨t, ht, eqn⟩ := hu.full_attains hJ 1
  have out : full (Icc a b) 1 u ^ 2 ≤ 25*A * e t := by
    unfold e
    rw [eqn, hu.atNorm_sq hJ.isOpen (hJ.subset ht), ← integral_const_mul]
    apply integral_mono (integrable_vol (sqcont t ht))
      ((integrable_vol (bal t ht).2.2.1).const_mul _)
    intro y
    have m := (tx_mem_slab _ y).mpr ht
    refine (pow_le_pow_left₀ (jnorm_nonneg ..)
      (jet_large (hu.cd_succ hJ.isOpen (hJ.slab m))) 2).trans ?_
    rarith [(h _ m).1]
  have dir (s) (hs : s ∈ Icc a b) :
      |deriv e s| ≤ C * e s + C * atNorm 0 f s ^ 2 := by
    obtain ⟨-, d, c, c'⟩ := bal s hs
    unfold e
    rw [d.deriv, ← mul_add, hf.atNorm_sq hJ.isOpen (hJ.subset hs)]
    have cf : Continuous (fun y => jnorm 0 f (tx s y) ^ 2) :=
      (hf.slice_cont hJ.isOpen (hJ.subset hs) (m := 0)).pow 2
    rw [← integral_add (integrable_vol c) (integrable_vol cf), ← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono (integrable_vol c'.abs)
      ((integrable_vol (c.add cf)).const_mul _) (fun y => ?_))
    simpa only [jnorm_zero] using (h _ ((tx_mem_slab _ y).mpr hs)).2.2
  have nn : 0 ≤ e t :=
    nonneg_of_mul_nonneg_right ((sq_nonneg _).trans out) (by positivity)
  have gr : e t ≤ w * (e 0 + ∫ s in Icc a b, C * atNorm 0 f s ^ 2) :=
    gron hz ht hC.le (fun s hs => (bal s hs).2.1.differentiableAt.hasDerivAt)
      (fun s hs => ((bal s hs).1.derivWithin (by simp : (0 : ℕ∞ω) + 1 ≤ 1)
        ).continuousAt.continuousWithinAt)
      (continuousOn_const.mul (((hf.continuousOn_atNorm hJ.isOpen 0).mono hJ.subset).pow 2))
      (fun s => mul_nonneg hC.le (sq_nonneg _)) nn dir
  rw [integral_const_mul, ← hf.bulk_sq_time hJ] at gr
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _)
    (add_nonneg (energy_nonneg ..) (bulk_nonneg ..)))
  rw [mul_pow, Real.sq_sqrt hw'.le, mul_assoc (25*A), mul_assoc w]
  refine out.trans (mul_le_mul_of_nonneg_left (gr.trans (mul_le_mul_of_nonneg_left
    ?_ hw.le)) (by positivity))
  have hn := energy_nonneg 1 (state u 0)
  have hf0 := bulk_nonneg (Icc a b) 0 f
  rarith [init, hD*hf0*hf0, hD*hf0*hn, hC*hn*hn, hC*hn*hf0]

private lemma energy_base [StressAPI] [FiniteDimensional ℝ E]
    (a b : ℝ) (hz : 0 ∈ Icc a b) {K : Set M} (hK : IsCompact K)
    (hk : ∀ g ∈ K, Sliced g⁻¹) (R S : ℝ) :
    ∃ L > 0, ∀ ⦃I u f g⦄ ⦃d : X → Drift E⦄, Range I (Icc a b) →
      Regular I (u : X → E) → Regular I f → Regular I g →
      (∀ x ∈ slab (Icc a b), g x ∈ K ∧ jnorm 1 g x ≤ R ∧ ‖(d x : Drift E)‖ ≤ S ∧
        wavePrincipal (g x) u x = d x (j1 u x) + f x) →
      full (Icc a b) 1 u ≤ L * (energy 1 (state u 0) + bulk (Icc a b) 0 f) := by
  obtain ⟨B, hB⟩ := StressAPI.exists_posFiber E
  have k (g) (hg : g ∈ K) := StressAPI.goodWave_iff.mpr (hk g hg)
  obtain ⟨A, hA, D, hD, hs⟩ := stress_bounds hK k hB
  obtain ⟨C, hC, hv⟩ := div_bound hK k hB R S
  obtain ⟨L, hL, l⟩ := energy_aux (E := E) a b hz A D C hA hD hC
  refine ⟨L, hL, ?_⟩
  intro I u f g d hJ hu hf hg h
  have reg : Regular I (fun x => stress (g x) B (j1 u x)) :=
    (hg.prodMk (reg_jet hJ.isOpen hu)).comp
      (φ := fun z => stress z.1 B z.2) (fun _ _ =>
        contDiffAt_stress contDiffAt_fst contDiffAt_const contDiffAt_snd)
  refine l hJ hu hf reg fun x hx => ?_
  obtain ⟨mem, bg, bd, eqn⟩ := h x hx
  refine ⟨(hs _ mem _).1, (hs _ mem _).2, ?_⟩
  have m := hJ.slab hx
  have dv := StressAPI.divergence ((hg.cdAt hJ.isOpen m).of_le (by simp))
    (B := fun _ => B) contDiffAt_const
    ((hu.cdAt hJ.isOpen m).of_le (by norm_cast)) (k _ mem) hB
  rw [grad_const, eqn] at dv
  exact (congrArg abs dv).trans_le (hv _ mem _
    ((grad_small (hg.cd_succ hJ.isOpen m)).trans bg) _ bd _ _)

end Basic

/-! We now work with families, indexed by an arbitrary type.
This way we need not write explicit polynomials for costs in high levels. -/

structure Rate (ι : Type) where
  p : ι → ℝ
  le (i) : 2 ≤ p i

variable {ι : Type} (p : Rate ι)

structure Pay (r x : ι → ℝ) : Prop where
  nn (i) : 0 ≤ r i
  bound : ∃ n : ℕ, ∀ i, x i ≤ p.p i ^ n * r i

/-- Like Pay, with the option of a uniform constant times a second input size. -/
def Safe (d r x : ι → ℝ) : Prop :=
  ∃ C ≥ (0 : ℝ), Pay p r (fun i => x i - C * d i)

lemma Rate.nn (i) : 0 ≤ p.p i := (by norm_num : (0:ℝ) ≤ 2).trans (p.le i)
lemma Rate.one (i) : 1 ≤ p.p i := (by norm_num : (1:ℝ) ≤ 2).trans (p.le i)

lemma Pay.self {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) : Pay p r r :=
  ⟨hr, 0, by simp⟩

lemma Pay.const (C : ℝ) : Pay p (fun _ => 1) (fun _ => C) := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C (by norm_num : (1:ℝ) < 2)
  refine ⟨fun _ => zero_le_one, n, fun i => ?_⟩
  rw [mul_one]
  exact hn.le.trans (pow_le_pow_left₀ (by norm_num) (p.le i) n)

lemma Rate.pay : Pay p (fun _ => 1) p.p :=
  ⟨fun _ => zero_le_one, 1, by simp⟩

lemma Safe.self (d : ι → ℝ) {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) :
    Safe p d r d :=
  ⟨1, zero_le_one, hr, 0, by simpa⟩

variable {p} {d r x y : ι → ℝ} {C : ℝ}

namespace Pay

lemma of_le (h : Pay p r x) (hle : ∀ i, y i ≤ x i) : Pay p r y := by
  obtain ⟨n, hx⟩ := h.bound
  exact ⟨h.nn, n, fun i => (hle i).trans (hx i)⟩

lemma add (h : Pay p r x) (k : Pay p r y) : Pay p r (fun i => x i + y i) := by
  obtain ⟨n, hx⟩ := h.bound
  obtain ⟨m, hy⟩ := k.bound
  refine ⟨h.nn, max n m + 1, fun i => ?_⟩
  refine (add_le_add (hx i) (hy i)).trans ?_
  rw [← add_mul, pow_succ]
  refine mul_le_mul_of_nonneg_right ?_ (h.nn i)
  refine (add_le_add
    (pow_le_pow_right₀ (p.one i) (le_max_left n m))
    (pow_le_pow_right₀ (p.one i) (le_max_right n m))).trans ?_
  rw [← mul_two]
  exact mul_le_mul_of_nonneg_left (p.le i) (pow_nonneg (p.nn i) _)

lemma mul (h : Pay p (fun _ => 1) x) (k : Pay p r y) (hx : ∀ i, 0 ≤ x i) :
    Pay p r (fun i => x i * y i) := by
  obtain ⟨n, hx'⟩ := h.bound
  obtain ⟨m, hy⟩ := k.bound
  refine ⟨k.nn, n+m, fun i => ?_⟩
  rw [pow_add, mul_assoc]
  simp only [mul_one] at hx'
  exact (mul_le_mul_of_nonneg_left (hy i) (hx i)).trans
    (mul_le_mul_of_nonneg_right (hx' i) (mul_nonneg (pow_nonneg (p.nn i) _) (k.nn i)))

lemma scale (h : Pay p r x) (hC : 0 ≤ C) : Pay p r (fun i => C * x i) :=
  (Pay.const p C).mul h fun _ => hC

lemma pow (h : Pay p (fun _ => 1) x) (hx : ∀ i, 0 ≤ x i) (n : ℕ) :
    Pay p (fun _ => 1) (fun i => x i ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using Pay.const p 1
  | succ n ih => simpa only [pow_succ'] using h.mul ih hx

lemma safe (h : Pay p r x) : Safe p d r x :=
  ⟨0, le_rfl, by simpa⟩

end Pay

namespace Safe

lemma of_le (h : Safe p d r x) (hle : ∀ i, y i ≤ x i) : Safe p d r y := by
  obtain ⟨a, ha, hx⟩ := h
  exact ⟨a, ha, hx.of_le (fun i => sub_le_sub (hle i) le_rfl)⟩

lemma add (h : Safe p d r x) (k : Safe p d r y) :
    Safe p d r (fun i => x i + y i) := by
  obtain ⟨a, ha, hx⟩ := h
  obtain ⟨b, hb, hy⟩ := k
  refine ⟨a+b, add_nonneg ha hb, (hx.add hy).of_le (fun i => ?_)⟩
  rw [add_mul, add_sub_add_comm]

lemma scale (h : Safe p d r x) (hC : 0 ≤ C) :
    Safe p d r (fun i => C * x i) := by
  obtain ⟨a, ha, hx⟩ := h
  refine ⟨C*a, mul_nonneg hC ha, (hx.scale hC).of_le (fun i => ?_)⟩
  rw [mul_assoc, mul_sub]

end Safe

/-- The closed interval for estimates is fixed. The open neighborhood
for regularity and the equation may vary. -/
structure Window (ι : Type) where
  a : ℝ
  b : ℝ
  I : ι → Set ℝ
  lt : a < b
  zero : 0 ∈ Icc a b
  range (i) : Range (I i) (Icc a b)

abbrev Window.J (w : Window ι) := Icc w.a w.b

variable {w : Window ι} {k k' q q' : ℕ}
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {u v : ι → X → E} {z : ι → X → F}

structure Paid (w : Window ι) (p : Rate ι) (r : ι → ℝ) (k : ℕ)
    (u : ι → X → E) : Prop where
  reg (i) : Regular (w.I i) (u i)
  pay : Pay p r (fun i => full w.J k (u i))

structure Strong (w : Window ι) (p : Rate ι) (q k : ℕ)
    (u : ι → X → E) : Prop extends Paid w p (fun _ => 1) k u where
  low : ∃ A ≥ 1, ∀ i, ∀ x ∈ slab w.J, jnorm q (u i) x ≤ A

namespace Paid

lemma lower (hu : Paid w p r k u) (h : k' ≤ k) : Paid w p r k' u :=
  ⟨hu.reg, hu.pay.of_le (fun i => (hu.reg i).full_mono (w.range i) h)⟩

lemma bulk (hu : Paid w p r k u) : Pay p r (fun i => bulk w.J k (u i)) :=
  (hu.pay.scale (Real.sqrt_nonneg _)).of_le fun i => (hu.reg i).bulk_le (w.range i) k

lemma of_bulk (hu : ∀ i, Regular (w.I i) (u i))
    (h : Pay p r (fun i => Interior.bulk w.J (k+1) (u i))) : Paid w p r k u :=
  ⟨hu, (h.scale (add_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _))).of_le fun i => (hu i).full_le_bulk (w.range i) w.lt k⟩

lemma pair (hu : Paid w p r k u) (hz : Paid w p r k z) :
    Paid w p r k (fun i x => (u i x, z i x)) :=
  ⟨fun i => (hu.reg i).prodMk (hz.reg i), (hu.pay.add hz.pay).of_le
    (fun i => (hu.reg i).full_prodMk (hz.reg i) (w.range i) k)⟩

lemma add (hu : Paid w p r k u) (hv : Paid w p r k v) :
    Paid w p r k (fun i => u i + v i) :=
  ⟨fun i => (hu.reg i).add (hv.reg i), (hu.pay.add hv.pay).of_le
    (fun i => (hu.reg i).full_add (hv.reg i) (w.range i) k)⟩

lemma grad (hu : Paid w p r (k+1) u) : Paid w p r k (fun i => grad (u i)) :=
  ⟨fun i => (hu.reg i).grad (w.range i).isOpen,
    hu.pay.of_le (fun i => (hu.reg i).full_grad (w.range i) k)⟩

lemma jet (hu : Paid w p r (k+1) u) : Paid w p r k (fun i => j1 (u i)) :=
  (hu.lower (Nat.le_succ k)).pair hu.grad

lemma step (hu : Paid w p r k u) (hg : Paid w p r k (fun i => SmoothBranching.grad (u i))) :
    Paid w p r (k+1) u :=
  ⟨hu.reg, ((hu.lower (Nat.zero_le k)).pay.add
    (hg.pay.scale (by norm_num : (0:ℝ) ≤ 4))).of_le
      (fun i => (hu.reg i).full_succ (w.range i) k)⟩

lemma congr (hu : Paid w p r k u)
    (h : ∀ i, EqOn (v i) (u i) (slab (w.I i))) : Paid w p r k v := by
  refine ⟨fun i => (hu.reg i).congr (h i), hu.pay.of_le (fun i => ?_)⟩
  exact (full_closed (w.range i) w.lt ((hu.reg i).congr (h i)) (hu.reg i)
    ((h i).mono (w.range i).slab) k).le

end Paid

namespace Strong

lemma lower (hu : Strong w p q k u) (h : q' ≤ q) (h' : k' ≤ k) :
    Strong w p q' k' u := by
  obtain ⟨A, ha, a⟩ := hu.low
  exact ⟨hu.toPaid.lower h', A, ha,
    fun i x hx => (jnorm_mono h).trans (a i x hx)⟩

lemma pair (hu : Strong w p q k u) (hz : Strong w p q k z) :
    Strong w p q k (fun i x => (u i x, z i x)) := by
  obtain ⟨A, ha, a⟩ := hu.low
  obtain ⟨B, _, b⟩ := hz.low
  refine ⟨hu.toPaid.pair hz.toPaid, max A B, ha.trans (le_max_left ..), fun i x hx => ?_⟩
  have s := w.range i
  rw [jnorm_prodMk ((hu.reg i).cd s.isOpen (s.slab hx))
    ((hz.reg i).cd s.isOpen (s.slab hx))]
  exact max_le_max (a i x hx) (b i x hx)

lemma compact [FiniteDimensional ℝ E] (hu : Strong w p q k u) :
    ∃ K, IsCompact K ∧ ∀ i, MapsTo (u i) (slab w.J) K := by
  obtain ⟨A, _, a⟩ := hu.low
  exact ⟨_, isCompact_closedBall (0:E) A, fun i x hx =>
    mem_closedBall_zero_iff.mpr ((norm_le_jnorm ..).trans (a i x hx))⟩

lemma spatial (hu : Strong w p (q+1) (k+1) u) :
    Strong w p q k (fun i => gradSp (u i)) := by
  obtain ⟨A, ha, a⟩ := hu.low
  refine ⟨⟨fun i => (hu.reg i).gradSp (w.range i).isOpen,
    hu.pay.of_le fun i => (hu.reg i).full_gradSp (w.range i) k⟩, A, ha, fun i x hx => ?_⟩
  have s := w.range i
  exact (jnorm_gradSp ((hu.reg i).cd_succ s.isOpen (s.slab hx))).trans (a i x hx)

lemma comp (hu : Strong w p q k u) (hq : 3 ≤ q)
    (φ : E → F) (hr : ∀ i, ∀ x ∈ slab (w.I i), ContDiffAt ℝ ∞ φ (u i x))
    {K : Set E} (hK : IsCompact K) (hm : ∀ i, MapsTo (u i) (slab w.J) K)
    (hφ : ∀ y ∈ K, ContDiffAt ℝ ∞ φ y) :
    Strong w p q k (fun i x => φ (u i x)) := by
  obtain ⟨A, ha, a⟩ := hu.low
  obtain ⟨D, hD, hd⟩ := outer_bound (m := q) hK (fun y hy => (hφ y hy).of_le toInfty)
  let B := max 1 (mult q * D * A ^ q * (1+A))
  have low (i) (x) (hx : x ∈ slab w.J) : jnorm q (φ ∘ u i) x ≤ B := by
    have s := w.range i
    have b := a i x hx
    refine (jnorm_comp_tame ((hr i _ (s.slab hx)).of_le toInfty)
      ((hu.reg i).cd s.isOpen (s.slab hx)) (hd _ (hm i hx)) ha
      ((jnorm_mono (Nat.div_le_self q 2)).trans b)).trans ?_
    apply le_trans _ (le_max_right ..)
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl b)
      (mul_nonneg (mul_nonneg (mult_pos _).le hD.le) (pow_nonneg (zero_le_one.trans ha) q))
  refine ⟨⟨fun i => (hu.reg i).comp (hr i), ?_⟩, B, le_max_left .., low⟩
  rcases le_total k q with h|h
  · exact (Pay.const p B).of_le (fun i => full_le_bound (w.range i).ne
      (fun x hx => (jnorm_mono h).trans (low i x hx)))
  · obtain ⟨C, hC, c⟩ := full_comp hK (fun y hy => (hφ y hy).of_le toInfty) (hq.trans h)
    exact ((((Pay.const p 1).add hu.pay).pow
      (fun i => add_nonneg zero_le_one (full_nonneg ..)) (k+1)).scale hC.le).of_le
        (fun i => c (w.range i) (hu.reg i) (hm i))

lemma app {u : ι → X → E →L[ℝ] F} (hu : Strong w p q k u)
    (hq : 3 ≤ q) (hv : Paid w p r k v) :
    Paid w p r k (fun i x => u i x (v i x)) := by
  refine ⟨fun i => reg_app (hu.reg i) (hv.reg i), ?_⟩
  let L := ContinuousLinearMap.id ℝ (E →L[ℝ] F)
  rcases le_total k q with h|h
  · obtain ⟨A, ha, a⟩ := (hu.lower h le_rfl).low
    have hn : 0 ≤ ‖L‖ * 2^k * A :=
      mul_nonneg (by positivity) (zero_le_one.trans ha)
    exact (hv.pay.scale hn).of_le (fun i =>
      (hv.reg i).full_bilinear_left L (w.range i)
        (fun _ hx => (hu.reg i).cd (w.range i).isOpen ((w.range i).slab hx)) (a i))
  · have hn : 0 ≤ ‖L‖ * 2^k * (2 * emb) := by have := emb_pos; positivity
    exact ((hu.pay.scale hn).mul hv.pay (fun _ => mul_nonneg hn (full_nonneg ..))).of_le
      (fun i => (hu.reg i).full_bilinear (hv.reg i) L (w.range i) (hq.trans h))

end Strong

structure Principal (w : Window ι) (p : Rate ι) (k : ℕ)
    (a : ι → X → M) : Prop extends Strong w p 6 k a where
  nz (i) : ∀ x ∈ slab (w.I i), a i x 0 0 ≠ 0
  sliced : ∃ K, IsCompact K ∧ (∀ g ∈ K, Sliced g⁻¹) ∧ ∀ i, MapsTo (a i) (slab w.J) K

variable {a : ι → X → M} {b : ι → X → Drift E}

namespace Principal

lemma lower (ha : Principal w p k a) (h : k' ≤ k) : Principal w p k' a :=
  ⟨ha.toStrong.lower le_rfl h, ha.nz, ha.sliced⟩

variable [FiniteDimensional ℝ E]

lemma pair (ha : Principal w p k a) (hu : Strong w p q k u)
    (h : 3 ≤ q) (h' : q ≤ 6) (φ : M × E → F)
    (hφ : ∀ x, x.1 0 0 ≠ 0 → ContDiffAt ℝ ∞ φ x) :
    Strong w p q k (fun i x => φ (a i x, u i x)) := by
  obtain ⟨K, hK, hk, m⟩ := ha.sliced
  obtain ⟨B, hB, b⟩ := hu.compact
  exact ((ha.toStrong.lower h' le_rfl).pair hu).comp h φ
    (fun i _ hx => hφ _ (ha.nz i _ hx)) (hK.prod hB)
    (fun i _ hx => ⟨m i hx, b i hx⟩)
    (fun _ hx => hφ _ (dual_neg (hk _ hx.1)).ne)

lemma recover (ha : Principal w p k a) :
    Strong w p 6 k (fun i x => recover (E := E) (a i x)) := by
  obtain ⟨K, hK, hk, m⟩ := ha.sliced
  exact ha.toStrong.comp (by decide) _
    (fun i _ hx => recover_cd E (ha.nz i _ hx)) hK m
    (fun _ hx => recover_cd E (dual_neg (hk _ hx)).ne)

lemma drift (ha : Principal w p (k+1) a) (hb : Strong w p 5 k b) :
    Strong w p 5 k (fun i x => drift (a i x) (gradSp (a i) x) (b i x)) := by
  refine (ha.lower (Nat.le_succ k)).pair
    ((ha.toStrong.spatial (q := 5)).pair hb) (by decide) (by decide)
    (fun z => Prolong.drift z.1 z.2.1 z.2.2) (fun x h => ?_)
  exact drift_cd h contDiffAt_fst contDiffAt_snd.fst contDiffAt_snd.snd

lemma remainder (ha : Principal w p (k+1) a) (hb : Strong w p 5 (k+1) b) :
    Strong w p 4 k (fun i x =>
      remainder (a i x) (gradSp (a i) x) (b i x) (gradSp (b i) x)) := by
  have h := Nat.le_succ 4
  refine (ha.lower (Nat.le_succ k)).pair
    (((ha.toStrong.spatial (q := 5)).lower h le_rfl).pair
      ((hb.lower h (Nat.le_succ k)).pair hb.spatial))
    (by decide) (by decide)
    (fun z => Prolong.remainder z.1 z.2.1 z.2.2.1 z.2.2.2) (fun x hx => ?_)
  exact remainder_cd hx contDiffAt_fst contDiffAt_snd.fst contDiffAt_snd.snd.fst
    contDiffAt_snd.snd.snd

end Principal

/-- Local input at energy level k+1. -/
structure Test (w : Window ι) (p : Rate ι) (r : ι → ℝ) (k : ℕ)
    (a : ι → X → M) (b : ι → X → Drift E) (u f : ι → X → E) : Prop where
  chief : Principal w p k a
  drift : Strong w p 5 k b
  reg (i) : Regular (w.I i) (u i)
  source (i) : Regular (w.I i) (f i)
  fee : Pay p r (fun i => bulk w.J k (f i))
  init : 1 ≤ k → Pay p r (fun i => energy k (state (u i) 0))
  eqn (i) : ∀ x ∈ slab (w.I i),
    wavePrincipal (a i x) (u i) x = b i x (j1 (u i) x) + f i x

variable {f : ι → X → E}

namespace Test

lemma state (h : Test w p r k a b u f) (i) {t : ℝ} (ht : t ∈ w.J) :
    GoodState (state (u i) t) :=
  (h.reg i).state (w.range i).isOpen ((w.range i).subset ht)

lemma lower (h : Test w p r (k+1) a b u f) :
    Test w p r k a b u f :=
  ⟨h.chief.lower (Nat.le_succ k), h.drift.lower le_rfl (Nat.le_succ k),
    h.reg, h.source, h.fee.of_le
      (fun i => (h.source i).bulk_mono (w.range i) (Nat.le_succ k)),
    fun _ => (h.init (Nat.succ_pos k)).of_le
      (fun i => (h.state i w.zero).energy_mono (Nat.le_succ k)), h.eqn⟩

lemma init_sp (h : Test w p r k a b u f) (i) {m : ℕ} (hm : 1 ≤ m) :
    energy m (Interior.state (gradSp (u i)) 0) ≤ energy (m+1) (Interior.state (u i) 0) := by
  rw [(h.reg i).state_gradSp (w.range i).isOpen ((w.range i).subset w.zero)]
  exact (h.state i w.zero).energy_grad hm

variable [FiniteDimensional ℝ E]

lemma prolong (h : Test w p r (k+1) a b u f) (hu : Paid w p r (k+1) u) :
    ∃ b' f', Test w p r k a b' (fun i => gradSp (u i)) f' := by
  have hf := Paid.of_bulk h.source h.fee
  let g (i) (x) :=
    remainder (a i x) (gradSp (a i) x) (b i x) (gradSp (b i) x) (j1 (u i) x, f i x)
  have hg : Paid w p r k g :=
    (h.chief.remainder h.drift).app (by decide) (hu.jet.pair hf)
  have hs (i) := (h.source i).gradSp (w.range i).isOpen
  refine ⟨_, fun i => gradSp (f i) + g i, h.lower.chief, h.chief.drift h.lower.drift,
    fun i => (h.reg i).gradSp (w.range i).isOpen, fun i => (hs i).add (hg.reg i), ?_, ?_, ?_⟩
  · exact ((h.fee.of_le fun i => (h.source i).bulk_gradSp (w.range i) k).add hg.bulk).of_le
      (fun i => (hs i).bulk_add (hg.reg i) (w.range i) k)
  · exact fun hk => (h.init (Nat.succ_pos k)).of_le (fun i => h.init_sp i hk)
  · intro i x hx
    have s := (w.range i).isOpen
    exact linear (((hu.reg i).cdAt s hx).of_le (by norm_cast))
      ((h.chief.reg i).diff s hx) (h.chief.nz i _ hx) ((h.drift.reg i).diff s hx)
      ((h.source i).diff s hx) (mem_of_superset ((isOpen_slab s).mem_nhds hx) (h.eqn i))

lemma lift (h : Test w p r (k+1) a b u f) (hu : Paid w p r (k+1) u)
    (hs : Paid w p r (k+1) (fun i => gradSp (u i))) : Paid w p r (k+2) u := by
  have hf := (h.lower.drift.app (by decide) hu.jet).add (Paid.of_bulk h.source h.fee)
  apply hu.step
  apply hu.grad.step
  apply ((h.lower.chief.recover (E := E)).app (by decide) (hs.grad.pair hf)).congr
  intro i x hx
  have z := recover_grad (((h.reg i).cdAt (w.range i).isOpen hx).of_le (by norm_cast))
    (h.chief.nz i _ hx)
  rw [h.eqn i _ hx] at z
  exact z.symm

lemma energy [Gate.StressAPI] (h : Test w p r k a b u f) :
    (Pay p r (fun i => energy (k+1) (Interior.state (u i) 0)) → Paid w p r (k+1) u) ∧
    (∀ ⦃d⦄, Safe p d r (fun i => energy (k+1) (Interior.state (u i) 0)) →
      ∀ t ∈ w.J, Safe p d r (fun i => energy (k+1) (Interior.state (u i) t))) := by
  induction k generalizing E with
  | zero =>
    obtain ⟨K, hK, hk, m⟩ := h.chief.sliced
    obtain ⟨R, _, ha⟩ := h.chief.low
    obtain ⟨S, _, hb⟩ := h.drift.low
    obtain ⟨L, hL, l⟩ := energy_base (E := E) w.a w.b w.zero hK hk R S
    have le (i) := l (d := b i) (w.range i) (h.reg i) (h.source i) (h.chief.reg i)
      (fun x hx => ⟨m i hx, (jnorm_mono (by decide : 1 ≤ 6)).trans (ha i x hx),
        (norm_le_jnorm ..).trans (hb i x hx), h.eqn i _ ((w.range i).slab hx)⟩)
    refine ⟨fun h0 => ⟨h.reg, ((h0.add h.fee).scale hL.le).of_le le⟩, ?_⟩
    intro d hd _ ht
    exact ((((hd.add h.fee.safe).scale hL.le).of_le le).scale (by norm_num : (0:ℝ) ≤ 2)).of_le
      (fun i => (h.reg i).energy_full (w.range i) ht le_rfl)
  | succ k ih =>
    have h1 : 1 ≤ k+1 := Nat.succ_pos k
    have hu := (ih h.lower).1 (h.init h1)
    obtain ⟨_, _, hv⟩ := h.prolong hu
    refine ⟨fun hh => h.lift hu ((ih hv).1 (hh.of_le fun i => h.init_sp i h1)), ?_⟩
    intro d hd t ht
    have sv := (ih hv).2 (hd.of_le fun i => h.init_sp i h1) t ht
    refine (((hu.pay.scale (by norm_num : (0:ℝ) ≤ 2)).safe).add
      (sv.scale (by norm_num : (0:ℝ) ≤ 3))).of_le (fun i => ?_)
    have st := h.state i ht
    rw [(h.reg i).state_gradSp (w.range i).isOpen ((w.range i).subset ht)]
    exact (st.energy_succ (k+1)).trans (add_le_add
      ((st.energy_mono (Nat.zero_le (k+1))).trans
        ((h.reg i).energy_full (w.range i) ht h1)) le_rfl)

end Test

end Local

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s : Spec} {L : Op E} {m : ℕ} {P : ℝ}

section Solve

private lemma clip (v : Valid s) {I} (h : Range I s.J) :
    ∃ τ, ContDiff ℝ ∞ τ ∧ (∀ t : ℝ, τ t ∈ I) ∧ ∀ t ∈ s.J, τ t = t := by
  obtain ⟨δ, hδ, hsub⟩ := h.compact.exists_thickening_subset_open h.isOpen h.subset
  have hs := Metric.self_subset_thickening hδ s.J
  obtain ⟨χ, hc, hb, h1, h0⟩ := exists_contDiff_cutoff_of_isClosed h.compact.isClosed
    Metric.isOpen_thickening.isClosed_compl (disjoint_compl_right.mono_left hs)
  refine ⟨fun t => χ t * t, hc.mul contDiff_id, fun t => ?_, fun t ht => ?_⟩
  · by_cases ht : t ∈ Metric.thickening δ s.J
    · exact hsub (((convex_Icc ..).thickening δ).smul_mem_of_zero_mem
        (hs v.zero_mem_J) ht (hb _))
    beta_reduce
    rw [show χ t = 0 from subset_of_mem_nhdsSet h0 ht, zero_mul]
    exact h.subset v.zero_mem_J
  · beta_reduce
    rw [show χ t = 1 from subset_of_mem_nhdsSet h1 ht, one_mul]

private def design (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Wave (M × Drift E) E where
  dom := {z | Sliced (symmMat z.1.1)⁻¹}
  g z := (symmMat z.1.1)⁻¹
  F y := y.1.1.2 (y.1.2, y.2)
  sliced _ h := h
  smooth_g z h := by
    apply ContDiffAt.contDiffWithinAt
    apply ContDiffAt.matrix_inv
    · have hf : ContDiff ℝ ∞ (fun x : M => symmMat x) :=
        ContinuousLinearMap.contDiff (E := M) (F := M) (𝕜 := ℝ) symmMat
      exact (hf.comp contDiff_fst.fst).contDiffAt
    · exact (dual_lorentz h).det_ne
  smooth_F := by fun_prop
  open_dom := by
    refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
    have c : ContinuousAt (fun z : (M × Drift E) × E => symmMat z.1.1) z :=
      (symmMat.continuous.comp continuous_fst.fst).continuousAt
    exact (c.eventually (dual_nhds hz)).mono fun _ h => h (isSymm_symmMat _)

private lemma warp_reg {I : Set ℝ} {τ : ℝ → ℝ} (hd : ContDiff ℝ ∞ τ)
    (hm : ∀ t, τ t ∈ I) {f : X → E} (h : Regular I f) :
    Regular univ (fun x => f (tx (τ (x 0)) (sp x))) := by
  refine ⟨fun t _ y n => ?_, h.smooth.comp ?_ ?_⟩
  · simpa [slice] using h.per (τ t) (hm t) y n
  · have a : ContDiff ℝ ∞ (fun x : X => x 0) := by fun_prop
    exact ((hd.comp a).tx contDiff_sp).contDiffOn
  · exact fun _ _ => (tx_mem_slab ..).mpr (hm _)

private lemma slim {a b : ℝ} (j : Range univ (Icc a b))
    {f : X → E} (h : Regular univ f) :
    ∃ R, SmoothSlab 24 (Ioo a b) f R := by
  obtain ⟨D, d⟩ := h.bound j 24
  have hf := h.mono (subset_univ (Ioo a b))
  exact ⟨max D 0, hf.per, hf.smooth, le_max_right ..,
    fun _ hx => hf.cd isOpen_Ioo hx,
    fun _ hx => (d _ (Ioo_subset_Icc_self hx)).trans (le_max_left ..)⟩

private lemma small_scale {ε : ℝ} (h : 0 < ε) (D : ℝ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), |t| * D ≤ ε := by
  have c : ContinuousAt (fun t : ℝ => |t| * D) 0 := by fun_prop
  exact (c.eventually (ge_mem_nhds (by simpa))).filter_mono nhdsWithin_le_nhds

private lemma slim_data {f : Y → E} (hf : Reg f) {ε : ℝ} (h : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), SmoothData 24 (t • f) ε := by
  obtain ⟨D, d⟩ := hf.bound 24
  have hb : CBall 24 univ f (max D 0) :=
    ⟨le_max_right .., fun _ _ => hf.cd _, fun _ _ => (d _).trans (le_max_left ..)⟩
  filter_upwards [small_scale h (max D 0)] with t ht
  have hr := hf.const_smul t
  exact ⟨hr.per, hr.smooth, (hb.smul t).mono ht⟩

private lemma slim_field {a b : ℝ} (j : Range univ (Icc a b))
    {f : X → E} (hf : Regular univ f) {ε : ℝ} (h : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), SmoothSlab 24 (Ioo a b) (t • f) ε := by
  obtain ⟨D, d⟩ := slim j hf
  filter_upwards [small_scale h D] with t ht
  have hr := (hf.const_smul t).mono (subset_univ (Ioo a b))
  exact ⟨hr.per, hr.smooth, (d.bound.smul t).mono ht⟩

variable [FiniteDimensional ℝ E] [WaveAPI] {d : State E} {f : X → E}

private lemma make_aux {a b : ℝ} (hz : 0 ∈ Ioo a b)
    {p : X → M × Drift E} (hp : Regular univ p)
    (hs : ∀ x, Sliced (p x).1⁻¹) (hf : Regular univ f) (hd : GoodState d) :
    ∃ u, Regular (Ioo a b) u ∧ state u 0 = d ∧
      ∀ x ∈ slab (Ioo a b), wavePrincipal (p x).1 u x - (p x).2 (j1 u x) = f x := by
  have j : Range univ (Icc a b) :=
    ⟨isOpen_univ, isCompact_Icc, ⟨0, Ioo_subset_Icc_self hz⟩, subset_univ _⟩
  have hpc := hp.mono j.subset
  have hc := hpc.per.isCompact_image j.compact hpc.smooth.continuousOn
  have init : ∀ z ∈ p '' slab (Icc a b), (z, 0) ∈ (design E).dom ∧
      (design E).F ((z, 0), 0) = 0 := by
    rintro _ ⟨x, _, rfl⟩
    refine ⟨?_, (p x).2.map_zero⟩
    change Sliced (symmMat (p x).1)⁻¹
    rw [symmMat_of_isSymm (dual_lorentz (hs x)).isSymm]
    exact hs x
  obtain ⟨R, hR⟩ := slim j hp
  obtain ⟨ε, hε, _, _, make⟩ := (design E).solve_small hc init R hz
  obtain ⟨c, hc0, hcf, hcd, hce⟩ := ((eventually_mem_nhdsWithin
    (a := (0:ℝ)) (s := Ioi 0)).and ((slim_field j hf hε).and
      ((slim_data hd.fst hε).and (slim_data hd.snd hε)))).exists
  obtain ⟨u, hu, _, he, hv, hw⟩ := make le_rfl
    (fun x hx => ⟨x, Ioo_subset_Icc_self hx, rfl⟩) hR hcf hcd hce
  have ne : c ≠ 0 := ne_of_gt hc0
  have ru : Regular (Ioo a b) u := ⟨hu.per, hu.smooth⟩
  refine ⟨_, ru.const_smul c⁻¹, ?_, fun x hx => ?_⟩
  · rw [state_const_smul, show state u 0 = c • d from Prod.ext he hv, inv_smul_smul₀ ne]
  · have eq := hw hx
    change wavePrincipal (symmMat (p x).1)⁻¹⁻¹ u x - (p x).2 (j1 u x) = c • f x at eq
    have lor := dual_lorentz (hs x)
    rw [symmMat_of_isSymm lor.isSymm, lor.inv_inv] at eq
    rw [jet_smul, map_smul]
    change wavePrincipal _ (fun y => c⁻¹ • u y) _ - _ = _
    rw [wavePrincipal_const_smul, ← smul_sub, eq, inv_smul_smul₀ ne]

private lemma make_local (v : Valid s) (h : Good s L m P)
    (hf : Regular s.I f) (hd : GoodState d) :
    ∃ u, Regular s.I u ∧ state u 0 = d ∧
      ∀ x ∈ slab s.J, wavePrincipal (L.a x) u x - L.b x (j1 u x) = f x := by
  obtain ⟨I, sub, j, hs⟩ := h.wider v
  obtain ⟨τ, hτ, hm, he⟩ := clip v j
  obtain ⟨u, hu, hi, hw⟩ := make_aux v.zero_mem_I
    (warp_reg hτ hm ((h.reg_a.prodMk h.reg_b).mono sub))
    (fun _ => hs _ ((tx_mem_slab ..).mpr (hm _)))
    (warp_reg hτ hm (hf.mono sub)) hd
  refine ⟨u, hu, hi, fun x hx => ?_⟩
  have eq := hw x (v.range.slab hx)
  simpa [he _ hx] using eq

omit [FiniteDimensional ℝ E] [WaveAPI] in
private lemma resid_eq {x : X} {u : X → E} :
    L.apply u x = f x ↔
      wavePrincipal (L.a x) u x - L.b x (j1 u x) = f x + L.signal u x := by
  rw [L.apply_jet, ← sub_sub, sub_eq_iff_eq_add]

omit [WaveAPI] in
private lemma reach (v : Valid s) {b : ℝ} (hb : b ∈ Icc s.T (s.T+s.o))
    (Q : ℝ → Prop) (h0 : Q s.o)
    (step : ∀ t ∈ Ioc 0 s.T, Q t → ∀ t' ∈ Ioc 0 b, t' ≤ t + s.o → Q t') : Q b := by
  have h := v.o
  have t0 := v.T_pos
  have p (n : ℕ) : min (s.o + n*s.o) s.T ∈ Ioc 0 s.T :=
    ⟨lt_min (by positivity) t0, min_le_right ..⟩
  have q (n : ℕ) : Q (min (s.o + n*s.o) s.T) := by
    induction n with
    | zero =>
      simpa [min_eq_left (by rarith [v.period, h] : s.o ≤ s.T)]
    | succ n ih =>
      exact step _ (p n) ih _ ⟨(p _).1, (p _).2.trans hb.1⟩ (by
        rw [← min_add_add_right]
        apply min_le_min
        · rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
        · rarith [h])
  obtain ⟨n, hn⟩ := exists_nat_gt (s.T/s.o)
  rw [div_lt_iff₀ h] at hn
  have qn := q n
  rw [min_eq_right (by rarith [hn, h] : s.T ≤ s.o + n*s.o)] at qn
  exact step _ ⟨t0, le_rfl⟩ qn _ ⟨t0.trans_le hb.1, le_rfl⟩ hb.2

private lemma solve [FinitePropagation] (v : Valid s) (h : Good s L m P)
    (hf : Regular s.I f) (hd : GoodState d) :
    ∃ u, Regular s.I u ∧ state u 0 = d ∧ EqOn (L.apply u) f (slab s.J) := by
  have ho := v.o
  apply reach v (b := s.T+s.o) ⟨by rarith [ho], le_rfl⟩
    (fun t => ∃ u, Regular s.I u ∧ state u 0 = d ∧ EqOn (L.apply u) f (slab (Icc (-s.o) t)))
  · obtain ⟨u, hu, hi, hw⟩ := make_local v h hf hd
    refine ⟨u, hu, hi, fun x hx => ?_⟩
    have xj : x ∈ slab s.J := ⟨hx.1, by rarith [hx.2, v.T_pos]⟩
    rw [resid_eq, h.signal_start v hu (v.range.slab xj) (by rarith [hx.2, ho]), add_zero]
    exact hw x xj
  · rintro t ht ⟨u, hu, hi, hw⟩ t' ht' le
    obtain ⟨w, r, i, e⟩ := make_local v h (hf.add (h.reg hu)) hd
    have sub : Icc (-s.o) t ⊆ s.J := Icc_subset_Icc le_rfl (by rarith [ht.2, ho])
    have eq := h.eq_slab v ordConnected_Icc ⟨by rarith [ho], ht.1.le⟩ sub r hu
      (fun y hy => (e y (sub hy)).trans (resid_eq.mp (hw hy)).symm) (i.trans hi.symm)
    refine ⟨w, r, i, fun x hx => resid_eq.mpr ?_⟩
    have xj : x ∈ slab s.J := ⟨hx.1, hx.2.trans ht'.2⟩
    rw [h.signal_eq v r hu (t := t) ⟨ht.1.le, ht.2⟩
      (fun _ hy _ => eq ⟨by rarith [ho, hy.1], hy.2.le⟩)
      (v.range.slab xj) (by rarith [hx.2, le, ho])]
    exact e x xj

end Solve

structure Case (s : Spec) (m : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  P : ℝ
  le : 2 ≤ P
  L : Op E
  good : Good s L m P
  u : X → E
  reg : Regular s.I u

local notation "ι" => Case s m E

def rate : Rate ι := ⟨Case.P, Case.le⟩

def fixed : Rate ι := ⟨fun _ => 2, fun _ => le_rfl⟩

namespace Case

abbrev f (i : ι) := i.L.apply i.u

abbrev sig (i : ι) := i.L.signal i.u

def init (k : ℕ) (i : ι) := energy k (state i.u 0)

def final (k : ℕ) (i : ι) := energy k (s.reset i.u)

lemma reg_f [FiniteDimensional ℝ E] (i : ι) : Regular s.I i.f :=
  i.good.reg_apply i.reg

lemma reg_sig (i : ι) : Regular s.I i.sig :=
  i.good.reg i.reg

lemma init_mono (v : Valid s) (i : ι) {k l : ℕ} (h : k ≤ l) :
    init k i ≤ init l i :=
  (v.init i.reg).energy_mono h

structure Slice (s : Spec) (a b : ℝ) : Prop where
  left : a ∈ Icc (-s.o) 0
  right : b ∈ Ioc 0 (s.T+s.o)

variable {a b : ℝ} {k : ℕ}

lemma Slice.sub (w : Slice s a b) : Icc a b ⊆ s.J :=
  Icc_subset_Icc w.left.1 w.right.2

lemma Slice.lt (w : Slice s a b) : a < b := w.left.2.trans_lt w.right.1

lemma Slice.narrow (w : Slice s a b) {I} (h : Range I s.J) :
    Range I (Icc a b) :=
  ⟨h.isOpen, isCompact_Icc, nonempty_Icc.mpr w.lt.le, w.sub.trans h.subset⟩

lemma Slice.range (w : Slice s a b) (v : Valid s) :
    Range s.I (Icc a b) := w.narrow v.range

variable {p : Rate (Case s m E)} {r : Case s m E → ℝ}

def Yield (p : Rate ι) (r : ι → ℝ) (k : ℕ) (J : Set ℝ) : Prop :=
  (Pay p r (init (k+1)) → Pay p r (fun i => full J (k+1) i.u)) ∧
  ∀ ⦃d⦄, Safe p d r (init (k+1)) → s.T ∈ J → Safe p d r (final (k+1))

variable [FiniteDimensional ℝ E] [Gate.StressAPI] (v : Valid s)

lemma launch (w : Slice s a b)
    (ha : Pay p (fun _ => 1) (fun i => full (Icc a b) k i.L.a))
    (hb : Pay p (fun _ => 1) (fun i => full (Icc a b) k i.L.b))
    (hf : Pay p r (fun i => bulk (Icc a b) k i.f))
    (hs : Pay p r (fun i => full (Icc a b) k i.sig))
    (hi : Pay p r (init k)) (v : Valid s) :
    Yield p r k (Icc a b) := by
  choose I sub ran sl using fun i : ι => i.good.wider v
  let win : Window ι := ⟨a, b, I, w.lt, ⟨w.left.2, w.right.1.le⟩, fun i => w.narrow (ran i)⟩
  have paid : Paid win p r k sig := ⟨fun i => i.reg_sig.mono (sub i), hs⟩
  have test : Test win p r k (fun i => i.L.a) (fun i => i.L.b) u (fun i => i.f + i.sig) := {
    chief :=
      ⟨⟨⟨fun i => i.good.reg_a.mono (sub i), ha⟩,
        s.B, v.bound, fun i _ hx => i.good.low_a _ (w.sub hx)⟩,
        fun i _ hx => (dual_neg (sl i _ hx)).ne,
        s.K, v.compact, v.sliced, fun i _ hx => i.good.compact (w.sub hx)⟩
    drift :=
      ⟨⟨fun i => i.good.reg_b.mono (sub i), hb⟩,
        s.B, v.bound, fun i _ hx => (jnorm_mono (by decide : 5 ≤ 6)).trans
          (i.good.low_b _ (w.sub hx))⟩
    reg i := i.reg.mono (sub i)
    source i := (i.reg_f.add i.reg_sig).mono (sub i)
    fee := (hf.add paid.bulk).of_le fun i => i.reg_f.bulk_add i.reg_sig (w.range v) k
    init _ := hi
    eqn i _ _ := sub_eq_iff_eq_add'.mp (resid_eq.mp rfl)
  }
  obtain ⟨h, h'⟩ := test.energy
  refine ⟨fun hi' => (h hi').pay, ?_⟩
  intro d hd ht
  obtain ⟨C, hC, c⟩ := v.cut_bound (E := E) (k+1)
  exact ((h' hd _ ht).scale hC.le).of_le (fun i => c _ i.reg)

include v

lemma low (w : Slice s a b) (hb : s.T ≤ b)
    (hi : Pay p r (init 5)) (hf : Pay p r (fun i => bulk (Icc a b) 4 i.f)) :
    Pay p r (fun i => full (Icc a b) 5 i.u) := by
  have window {t} (ht : t ∈ Ioc 0 b) : Slice s a t :=
    ⟨w.left, ht.1, ht.2.trans w.right.2⟩
  have lo : 4 ≤ 6 := by decide
  have go {t} (ht : t ∈ Ioc 0 b)
      (hs : Pay p r (fun i => full (Icc a t) 4 i.sig)) :
      Pay p r (fun i => full (Icc a t) 5 i.u) := by
    have win := window ht
    have ne := (win.range v).ne
    refine (launch win ?_ ?_ (hf.of_le (fun i => i.reg_f.bulk_subset (w.range v)
      (Icc_subset_Icc le_rfl ht.2) 4)) hs
      (hi.of_le (fun i => i.init_mono v (by decide : 4 ≤ 5))) v).1 hi
    · exact (Pay.const p s.B).of_le fun i => full_le_bound ne fun _ hx =>
        (jnorm_mono lo).trans (i.good.low_a _ (win.sub hx))
    · exact (Pay.const p s.B).of_le fun i => full_le_bound ne fun _ hx =>
        (jnorm_mono lo).trans (i.good.low_b _ (win.sub hx))
  apply reach v ⟨hb, w.right.2⟩ (fun t => Pay p r (fun i => full (Icc a t) 5 i.u))
  · have ho : s.o ∈ Ioc 0 b := ⟨v.o, by rarith [hb, v.period, v.o]⟩
    refine go ho ((Pay.self p hi.nn).of_le (fun i => ?_))
    have j := (window ho).range v
    refine le_trans (full_le_bound j.ne (fun x hx => ?_)) (hi.nn i)
    refine (jnorm_mono lo).trans ?_
    simpa using i.good.delay _ i.reg 0 ⟨le_rfl, v.T_pos.le⟩ 0 le_rfl
      (fun _ hy => False.elim ((not_lt_of_ge v.o.le) (hy.1.trans hy.2)))
      x (j.slab hx) (by rarith [hx.2, v.o])
  · intro t ht ih t' ht' le
    refine go ht' (((ih.scale emb_pos.le).scale (zero_le_one.trans v.bound)).of_le
      (fun i => ?_))
    have j := (window (t := t) ⟨ht.1, ht.2.trans hb⟩).range v
    have j' := (window ht').range v
    exact full_le_bound j'.ne fun x hx => (jnorm_mono lo).trans
      (i.good.delay _ i.reg t ⟨ht.1.le, ht.2⟩ _ (mul_nonneg emb_pos.le (full_nonneg ..))
        (fun _ hy _ => i.reg.jnorm_le j
          ⟨w.left.2.trans (v.o.trans hy.1).le, hy.2.le⟩ (by decide))
        x (j'.slab hx) (by rarith [hx.2, le, v.o]))

lemma high (w : Slice s a b) (hb : s.T ≤ b)
    (hk : k ∈ Icc 5 (m-1))
    (hi : Pay rate r (init k)) (hf : Pay rate r (fun i => bulk (Icc a b) k i.f)) :
    Yield rate r k (Icc a b) := by
  have j := w.range v
  refine launch w (rate.pay.of_le (fun i => ?_)) (rate.pay.of_le (fun i => ?_)) hf ?_ hi v
  · exact (i.good.reg_a.full_mono j hk.2).trans
      ((i.good.reg_a.full_subset v.range w.sub _).trans i.good.high_a)
  · exact (i.good.reg_b.full_mono j hk.2).trans
      ((i.good.reg_b.full_subset v.range w.sub _).trans i.good.high_b)
  · have lo := low v w hb (hi.of_le fun i => i.init_mono v hk.1)
      (hf.of_le fun i => i.reg_f.bulk_mono j ((by decide : 4 ≤ 5).trans hk.1))
    refine (rate.pay.mul (lo.scale emb_pos.le) rate.nn).of_le fun i =>
      full_le_bound j.ne fun x hx => ?_
    exact (jnorm_mono hk.2).trans
      (i.good.delay_high _ i.reg s.T ⟨v.T_pos.le, le_rfl⟩ _
        (mul_nonneg emb_pos.le (full_nonneg ..))
        (fun _ hy _ => i.reg.jnorm_le j
          ⟨w.left.2.trans (v.o.trans hy.1).le, hy.2.le.trans hb⟩ (by decide))
        x (j.slab hx) (by rarith [hx.2, w.right.2, v.o]))

lemma total (w : Slice s a b) (hb : s.T ≤ b) (hm : 10 ≤ m)
    (hi : Pay rate r (init m)) (hf : Pay rate r (fun i => bulk (Icc a b) (m-1) i.f)) :
    Pay rate r (fun i => full (Icc a b) m i.u) := by
  cases m with
  | zero => omega
  | succ m =>
    exact (high v w hb (k := m) ⟨by omega, le_rfl⟩
      (hi.of_le fun i => i.init_mono v (Nat.le_succ m)) hf).1 hi

omit [Gate.StressAPI] [FiniteDimensional ℝ E] in
lemma cut (w : Slice s a b) (hb : s.T ≤ b) (hk : 1 ≤ k)
    (h : Pay p r (fun i => full (Icc a b) k i.u)) : Pay p r (final k) := by
  have hp := (h.scale (by norm_num : (0:ℝ) ≤ 2)).of_le fun i =>
    i.reg.energy_full (w.range v) (t := s.T) ⟨w.left.2.trans v.T_pos.le, hb⟩ hk
  obtain ⟨C, hC, c⟩ := v.cut_bound (E := E) k
  exact (hp.scale hC.le).of_le fun i => c _ i.reg

omit v [Gate.StressAPI] [FiniteDimensional ℝ E] in
lemma output {x : Case s m E → ℝ} (h : Pay p r x) :
    ∀ᶠ n : ℕ in atTop, ∀ i, x i ≤ p.p i ^ n * r i := by
  obtain ⟨n, hn⟩ := h.bound
  exact (eventually_ge_atTop n).mono fun _ hj i => (hn i).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (p.one i) hj) (h.nn i))

def cost (k j : ℕ) (i : ι) := init k i + full s.J j i.f

omit [Gate.StressAPI] in
lemma budget (p : Rate ι) (k j : ℕ) :
    Pay p (cost k j) (init k) ∧ Pay p (cost k j) (fun i => bulk s.J j i.f) := by
  have h := Pay.self p (r := cost k j) (fun i => add_nonneg (energy_nonneg ..)
    (full_nonneg ..))
  have hf : Pay p (cost k j) (fun i => full s.J j i.f) :=
    h.of_le (fun _ => le_add_of_nonneg_left (energy_nonneg ..))
  exact ⟨h.of_le (fun _ => le_add_of_nonneg_right (full_nonneg ..)),
    (hf.scale (Real.sqrt_nonneg _)).of_le fun i => i.reg_f.bulk_le v.range j⟩

omit [Gate.StressAPI] in
lemma hom_cost (i : ι) (hi : Hom s i.L i.u) (k j : ℕ) :
    cost k j i = init k i := by
  rw [cost, f, hi.full_eq v i.good, add_zero]

omit [Gate.StressAPI] in
lemma entire : Slice s (-s.o) (s.T+s.o) ∧ s.T ≤ s.T+s.o :=
  ⟨⟨⟨le_rfl, neg_nonpos.mpr v.o.le⟩, add_pos v.T_pos v.o, le_rfl⟩, by rarith [v.o]⟩

lemma estimate (hm : 10 ≤ m) :
    ∀ᶠ n : ℕ in atTop, ∀ i : ι, full s.J m i.u ≤ i.P ^ n * cost m (m-1) i :=
  output (total v (entire v).1 (entire v).2 hm
    (budget v rate m (m-1)).1 (budget v rate m (m-1)).2)

lemma low_hom :
    ∀ᶠ n : ℕ in atTop, ∀ i : ι, Hom s i.L i.u → final 5 i ≤ 2^n * init 5 i := by
  obtain ⟨w, h⟩ := entire v
  obtain ⟨hi, hf⟩ := budget v (fixed : Rate ι) 5 4
  filter_upwards [output (cut v w h (by decide : 1 ≤ 5)
    (low v w h hi hf))] with n hn
  intro i hom
  rw [← i.hom_cost v hom 5 4]
  exact hn i

lemma level (k : ℕ) (hk : k ∈ Icc 6 m) :
    ∀ᶠ n : ℕ in atTop, ∀ i : ι, Hom s i.L i.u →
      final k i ≤ 2^n * init k i + i.P^n * init (k-1) i := by
  obtain ⟨wk, up⟩ := hk
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨w, h⟩ := entire v
    obtain ⟨hi, hf⟩ := budget v (rate : Rate ι) k k
    obtain ⟨C, _, pay⟩ := (high v w h ⟨by omega, by omega⟩ hi hf).2
      (Safe.self _ _ hi.nn) v.T_mem_J
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C (by norm_num : (1:ℝ) < 2)
    filter_upwards [output pay, eventually_ge_atTop n] with j hj nj
    intro i hom
    specialize hj i
    rw [i.hom_cost v hom, sub_le_iff_le_add'] at hj
    exact hj.trans (add_le_add (mul_le_mul_of_nonneg_right
      (hn.le.trans (pow_le_pow_right₀ (by norm_num) nj)) (energy_nonneg ..)) le_rfl)

lemma triangular :
    ∀ᶠ n : ℕ in atTop, ∀ k ∈ Icc 6 m, ∀ i : ι, Hom s i.L i.u →
      final k i ≤ 2^n * init k i + i.P^n * init (k-1) i := by
  rw [eventually_all_finite (finite_Icc ..)]
  exact level v

lemma zero_estimate (hm : 10 ≤ m) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, ∀ i : ι, state i.u 0 = 0 →
      final m i ≤ i.P^n * (C⁻¹ * bulk (Icc 0 s.T) (m-1) i.f) := by
  have w : Slice s 0 s.T :=
    ⟨⟨neg_nonpos.mpr v.o.le, le_rfl⟩, v.T_pos, (entire v).2⟩
  have h := Pay.self rate (r := fun i : ι =>
      init m i + C⁻¹ * bulk (Icc 0 s.T) (m-1) i.f)
    (fun _ => add_nonneg (energy_nonneg ..)
      (mul_nonneg (inv_nonneg.mpr hC.le) (bulk_nonneg ..)))
  have hp := total v w le_rfl hm
    (h.of_le (fun _ => le_add_of_nonneg_right
      (mul_nonneg (inv_nonneg.mpr hC.le) (bulk_nonneg ..))))
    ((h.scale hC.le).of_le fun i => by
      rw [mul_add, mul_inv_cancel_left₀ hC.ne']
      exact le_add_of_nonneg_left (mul_nonneg hC.le (energy_nonneg ..)))
  filter_upwards [output (cut v w le_rfl (by omega : 1 ≤ m) hp)] with n hn
  intro i hz
  specialize hn i
  rw [init, hz, energy_zero, zero_add] at hn
  exact hn

variable [WaveAPI] [FinitePropagation]

lemma localize (hm : 10 ≤ m) :
    ∀ᶠ n : ℕ in atTop, ∀ i : ι, Out s i.L →
      (∀ y, rad y < 0.1304 → (state i.u 0).1 y = 0 ∧ (state i.u 0).2 y = 0) →
      final m i ≤ i.P^n * High.sob s.foot (m-1) i.f := by
  obtain ⟨μ, r, e, b⟩ := v.exists_mask E
  obtain ⟨D, hD, d⟩ := b (m-1)
  filter_upwards [zero_estimate (E := E) v hm hD] with n hn
  intro i out init
  have rf := r.smul i.reg_f
  obtain ⟨z, hz, h0, eq⟩ := solve v i.good rf GoodState.zero
  have same : s.reset (i.u - z) = 0 := by
    apply i.good.core_zero v out (i.reg.sub hz)
    · intro x hx
      have xj : x ∈ slab s.J := v.Icc_sub hx.1
      rw [i.good.apply_sub i.reg hz (v.range.slab xj), Pi.sub_apply, eq xj]
      change i.f x - μ x • i.f x = 0
      rw [show μ x = 1 from e hx, one_smul, sub_self]
    · rw [i.reg.state_sub hz s.open_I v.zero_mem_I, h0, sub_zero]
      exact init
  rw [v.reset_sub i.reg hz, sub_eq_zero] at same
  rw [final, same]
  specialize hn { i with u := z, reg := hz } h0
  change energy m (s.reset z) ≤ i.P^n *
    (D⁻¹ * bulk (Icc 0 s.T) (m-1) (i.L.apply z)) at hn
  have w : Slice s 0 s.T :=
    ⟨⟨neg_nonpos.mpr v.o.le, le_rfl⟩, v.T_pos, (entire v).2⟩
  rw [bulk_closed (w.range v) v.T_pos (i.good.reg_apply hz) rf
    (fun _ hx => eq (w.sub hx))] at hn
  exact hn.trans (mul_le_mul_of_nonneg_left ((inv_mul_le_iff₀ hD).mpr (d _ i.reg_f))
    (pow_nonneg (rate.nn i) n))

lemma complete (hm : 10 ≤ m) :
    ∃ C ≥ (1 : ℝ), ∃ n : ℕ, ∀ P ≥ (2 : ℝ), ∀ L : Op E, Good s L m P →
      Estimates s L m C (P ^ n) := by
  obtain ⟨n, he, hl, ht, hi⟩ := ((estimate (E := E) v hm).and
    ((low_hom (E := E) (m := m) v).and
      ((triangular (E := E) (m := m) v).and (localize (E := E) v hm)))).exists
  refine ⟨2^n, one_le_pow₀ (by norm_num), n, fun P hP L h =>
    ⟨?_, fun hu => he ⟨P, hP, L, h, _, hu⟩,
      fun hu => hl ⟨P, hP, L, h, _, hu.reg⟩ hu,
      fun hu k hk => ht k hk ⟨P, hP, L, h, _, hu.reg⟩ hu,
      fun o _ hu => hi ⟨P, hP, L, h, _, hu⟩ o⟩⟩
  intro d hd
  obtain ⟨u, r, e, f⟩ := solve v h Regular.zero hd
  exact ⟨u, ⟨r, f⟩, e⟩

end Case

public theorem theory [Gate.StressAPI] [WaveAPI] [FinitePropagation] :
    Theory :=
  ⟨fun _ _ _ _ _ v _ => Case.complete v⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Interior.Short.Cycle.WP.theory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.Short.Cycle.WP
