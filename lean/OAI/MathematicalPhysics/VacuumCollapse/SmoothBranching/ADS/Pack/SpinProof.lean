module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APISpin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyKmanBridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKPolar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationRender
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Boost invariance and angular disintegration

Proof of `SpinTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.SpinProof

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc KSpin
open scoped ComplexConjugate

variable [Zoom]

/-! ## Twistor algebra -/

lemma twX_twMove (q : K) (Z W : Zond) :
    twX (twMove q Z) (twMove q W) = twX Z W :=
  (kSympl_twMove _).twX_eq (fun θ V => (twPhase_twMove θ q V).symm) Z W

lemma twY_twMove (q : K) (Z W : Zond) :
    twY (twMove q Z) (twMove q W) = KC.I * (spdet Z.1 W.1 + spdet Z.2 W.2) / 2 := by
  rw [twY_eq, twFlip_twMove, twX_twMove, twX_eq]
  simp only [spK_flip, phase_eq_spC, spIP_neg_left, spIP_spC_left, KC.conj_phase, neg_neg,
    KC.phase_pi_div_two, spdet_eq]
  ring

lemma relative_loc (q q' u : K) (Z : Zond) :
    twLoc q u Z = twMove q' (twRot (q-q') (Z.1, u • Z.2)) := by
  rw [twLoc, ← twUnmove_twMove_eq_twRot, twMove_twUnmove]

lemma twX_twLoc_broad (q u : K) (Z : Zond) (q' : K) (y : Sp) :
    twX (twLoc q u Z) (twBroad q' y) =
      -spIP (K.sin ((q-q')/2) • Z.1 + K.cos ((q-q')/2) • u • Z.2) y / 2 := by
  rw [relative_loc q q', twBroad, twX_twMove, twX_eq]
  simp only [twRot, spIP_zero_right, zero_sub]

lemma twY_twLoc_broad (q u : K) (Z : Zond) (q' : K) (y : Sp) :
    twY (twLoc q u Z) (twBroad q' y) =
      KC.I * spdet (K.cos ((q-q')/2) • Z.1 - K.sin ((q-q')/2) • u • Z.2) y / 2 := by
  rw [relative_loc q q', twBroad, twY_twMove]
  simp only [twRot, free_spdet.zero_right, add_zero]

lemma loc_zero (q : K) (z w : Sp) : twLoc q 0 (z,w) = twBroad q z := by
  simp only [twLoc, twBroad, zero_smul]

lemma fast_sin (a : K) : a.sin = 2 * K.sin (a/2) * K.cos (a/2) := by
  rw [← K.sin_two_mul, mul_div_cancel₀ _ two_ne_zero]

lemma fast_cos_sin (a : K) : a.cos = 1 - 2 * K.sin (a/2)^2 := by
  rw [← K.cos_two_mul', mul_div_cancel₀ _ two_ne_zero]

lemma fast_cos (a : K) : a.cos = 2 * K.cos (a/2)^2 - 1 := by
  rw [fast_cos_sin]
  linear_combination -2 * K.sin_sq_add_cos_sq (a/2)

lemma half_sq (x : KC) : (x/2).normSq = x.normSq * (2:K)⁻¹^2 := by
  rw [div_eq_mul_inv, KC.normSq_mul, ← KC.normSq_ofK, KC.ofK_inv, KC.ofK_ofNat]

lemma normSq_twX_broad (q : K) (z : Sp) (q' : K) (y : Sp) :
    (twX (twBroad q z) (twBroad q' y)).normSq =
      (1 - K.cos (q-q')) * (1 + (dir z).1 ⬝ᵥ (dir y).1) * erg z * erg y := by
  rw [← loc_zero q z 0, twX_twLoc_broad]
  dsimp only
  rw [zero_smul, smul_zero, add_zero, spIP_smul_left, half_sq, KC.normSq_neg,
    KC.normSq_mul, KC.normSq_ofK, normSq_spIP, fast_cos_sin]
  ring

lemma normSq_twY_broad (q : K) (z : Sp) (q' : K) (y : Sp) :
    (twY (twBroad q z) (twBroad q' y)).normSq =
      (1 + K.cos (q-q')) * (1 - (dir z).1 ⬝ᵥ (dir y).1) * erg z * erg y := by
  rw [← loc_zero q z 0, twY_twLoc_broad]
  dsimp only
  rw [zero_smul, smul_zero, sub_zero, spdet_smul_left, half_sq, KC.normSq_mul,
    KC.normSq_I, KC.normSq_mul, KC.normSq_ofK, normSq_spdet, fast_cos (q-q')]
  ring

/-! ## Invariance under boost -/

lemma boost_adj (v : Fin 3 → K) (z w : Sp) :
    spIP (spBoost v z) w = spIP z (spBoost v w) := by
  rw [spBoost, spBoost, spIP_smul_left, spIP_smul_right, adj_spSigma]

lemma skew_sigma (v : Fin 3 → K) (z w : Sp) :
    spdet (spSigma v z) w = -spdet z (spSigma v w) := by
  have h : psigma v 1 1 = -psigma v 0 0 := by
    simp [psigma, Fin.sum_univ_three, pauli, mat2]
  simp only [spdet, spSigma_eq, asSpin_spMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h]
  ring

lemma boost_skew (v : Fin 3 → K) (z w : Sp) :
    spdet (spBoost v z) w = -spdet z (spBoost v w) := by
  rw [spBoost, spBoost, spdet_smul_left, spdet_smul_right, skew_sigma, mul_neg]

section

local notation "P" => K × K × Sp × Sp

variable {q q' : K} {Z : Zond} {y : Sp}

local notation "at₀" => (q, (0:K), Prod.fst Z, y)
local notation "vel₀" => boostVel q q' Z y

lemma half_dif :
    HasDifZ (fun p : P => (p.1 - q')/2) at₀ vel₀ (-K.sin (q-q') * twTime Z / 2) :=
  (((HasDifZ.id (x := at₀) (v := vel₀)).fst.sub (.const q')).div (.const 2) two_ne_zero).congr_value (by
    dsimp only [boostVel]
    ring)

variable [ElemTheory]

local notation "s" => K.sin ((q-q')/2)
local notation "c" => K.cos ((q-q')/2)

omit [ElemTheory] in
lemma y_dif : HasDifZ (fun p : P => p.2.2.2) at₀ vel₀ (-spBoost (twImpact Z) y) :=
  (HasDifZ.id (x := at₀) (v := vel₀)).snd.snd.snd

/-- First leg in the X pairing. Its two terms are a boost (cancels the
other leg) and a phase. -/
lemma ip_dif (hz : Z.1 ≠ 0) :
    HasDifZ (fun p : P =>
      K.sin ((p.1-q')/2) • p.2.2.1 + K.cos ((p.1-q')/2) • p.2.1 • Z.2)
      at₀ vel₀
      (s • (spBoost (twImpact Z) Z.1 + (twOut Z * c^2) • spC KC.I Z.1)) := by
  have h := HasDifZ.id (x := at₀) (v := vel₀)
  refine ((half_dif.sin.smul h.snd.snd.fst).add
    (half_dif.cos.smul (h.snd.fst.smul (.const Z.2)))).congr_value ?_
  dsimp only [boostVel]
  rw [tw_decomp Z hz, spBoost, fast_sin (q-q'), fast_cos (q-q')]
  module

/-- First leg in the Y pairing. -/
lemma det_dif (hz : Z.1 ≠ 0) :
    HasDifZ (fun p : P =>
      K.cos ((p.1-q')/2) • p.2.2.1 - K.sin ((p.1-q')/2) • p.2.1 • Z.2)
      at₀ vel₀
      (-(c • (spBoost (twImpact Z) Z.1 + (twOut Z * s^2) • spC KC.I Z.1))) := by
  have h := HasDifZ.id (x := at₀) (v := vel₀)
  refine ((half_dif.cos.smul h.snd.snd.fst).sub
    (half_dif.sin.smul (h.snd.fst.smul (.const Z.2)))).congr_value ?_
  dsimp only [boostVel]
  rw [tw_decomp Z hz, spBoost, fast_sin (q-q'), fast_cos_sin (q-q')]
  module

end

section

variable [ElemTheory]

lemma hasDifZ_twX_boost (q q' : K) {Z : Zond} (hz : Z.1 ≠ 0) (y : Sp) :
    HasDifZ (fun p : K × K × Sp × Sp =>
        twX (twLoc p.1 p.2.1 (p.2.2.1,Z.2)) (twBroad q' p.2.2.2))
      (q,0,Z.1,y) (boostVel q q' Z y)
      (-KC.I * ↑(twOut Z * K.cos ((q-q')/2)^2) * twX (twBroad q Z.1) (twBroad q' y)) := by
  rw [← loc_zero q Z.1 Z.2]
  simp only [twX_twLoc_broad]
  have h := free_spIP.dif (ip_dif (q := q) (q' := q') (y := y) hz) y_dif
  refine (h.neg.div (.const 2) two_ne_zero).congr_value ?_
  simp only [zero_smul, smul_zero, add_zero, spIP_smul_left, spIP_neg_right,
    spIP_add_left, boost_adj, spIP_spC_left, KC.conj_I]
  ring

lemma hasDifZ_twY_boost (q q' : K) {Z : Zond} (hz : Z.1 ≠ 0) (y : Sp) :
    HasDifZ (fun p : K × K × Sp × Sp =>
        twY (twLoc p.1 p.2.1 (p.2.2.1,Z.2)) (twBroad q' p.2.2.2))
      (q,0,Z.1,y) (boostVel q q' Z y)
      (-KC.I * ↑(twOut Z * K.sin ((q-q')/2)^2) * twY (twBroad q Z.1) (twBroad q' y)) := by
  rw [← loc_zero q Z.1 Z.2]
  simp only [twY_twLoc_broad]
  have h := free_spdet.dif (det_dif (q := q) (q' := q') (y := y) hz) y_dif
  refine (((HasDifZ.const KC.I).mul h).div (.const 2) two_ne_zero).congr_value ?_
  simp only [zero_smul, smul_zero, sub_zero, free_spdet.neg_left,
    spdet_smul_left, free_spdet.neg_right, spdet_add_left, boost_skew, spdet_spC_left]
  ring

end

lemma qmat_dif (b : Fin 3 → K) :
    qmat (packQ ((2:K)⁻¹ • b) 0) = (-KC.I / 2) • psigma b := by
  rw [qmat, reQ_packQ, KC.ofK_zero, zero_smul, zero_sub, imQ_packQ, psigma_smul,
    smul_smul, KC.ofK_inv, KC.ofK_ofNat, ← neg_smul, ← neg_mul, div_eq_mul_inv]

lemma hasDifZ_spin [KPolarAPI] (b : Fin 3 → K) (z : Sp) :
    HasDifZ (fun t : K => spin (KS3.exp ((t/2) • b)) z) 0 1 (spinGen b z) := by
  have h : HasDifZ (fun t : K => (KS3.exp ((t/2) • b)).1) 0 1 (packQ ((2:K)⁻¹ • b) 0) :=
    (KS3.hasDifZ_exp_zero _).congr_line (.of_forall fun t => by
      rw [zero_add, smul_eq_mul, mul_one, zero_add, smul_smul, div_eq_mul_inv])
  refine (free_spMat.dif (free_qmat.dif h) (.const z)).congr_value ?_
  rw [qmat_dif, smul_spMat, spMat_zero, add_zero, spinGen_eq, spSigma_eq]

/-! ## One-dimensional substitution -/

variable {B R : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [AddCommGroup R] [Module ℝ R] [Reps B R] [RepsCart B R]

section

open Ultra

omit [Zoom] in
lemma continuous_rhs {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun E => 2 * f (2 * Real.sqrt E)) :=
  continuous_const.mul (hf.comp (continuous_const.mul Real.continuous_sqrt))

omit [Zoom] in
lemma energy_real {b : ℝ} (hb : 0 ≤ b) {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ r in 0..b, r * f r = ∫ E in 0..b^2/4, 2 * f (2 * Real.sqrt E) := by
  have d (r : ℝ) : HasDerivAt (fun t => t^2/4) (r/2) r :=
    ((hasDerivAt_pow 2 r).div_const 4).congr_deriv (by norm_num; ring)
  have h := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := b)
    (f' := fun r => r/2) (fun r _ => d r) (continuous_id.div_const 2).continuousOn
    (continuous_rhs hf)
  rw [show (0:ℝ)^2/4 = 0 by norm_num] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun r hr => ?_
  rw [Set.uIcc_of_le hb] at hr
  rw [Function.comp_apply, show r^2/4 = (r/2)^2 by ring, Real.sqrt_sq (div_nonneg hr.1 (by norm_num)),
    mul_div_cancel₀ _ two_ne_zero]
  ring

variable [FilterTheory] [RenderIntegrationTheory]

lemma energy_k {f : K → K} {b : K} (hb : 0 ≤ b) (hf : LiftsOn f (Set.Icc 0 b)) :
    ∫ᶻ r in 0..b, r * f r = ∫ᶻ E in 0..b^2/4, 2 * f (2 * K.sqrt E) := by
  obtain ⟨g, hg, cg⟩ := hf.exists_continuous
  have B' : Reads b (max (rep b) 0) := by
    simpa only [max_eq_left hb] using (Reads.rep b).max .zero
  have l : ModelsOn (fun r => r * f r) (fun x => x * g x) (boxZ 0 b).set := by
    rw [boxZ_set_k, Set.uIcc_of_le hb]
    exact fun _ hr _ hx => hx.mul (hg hr hx)
  have h : ModelsOn (fun E => 2 * f (2 * K.sqrt E))
      (fun y => 2 * g (2 * Real.sqrt y)) (boxZ 0 (b^2/4)).set := by
    rw [boxZ_set_k, Set.uIcc_of_le (by positivity)]
    intro E hE y hy
    refine (Reads.ofNat 2).mul (hg ⟨mul_nonneg (by norm_num) (K.sqrt_nonneg E), ?_⟩
      ((Reads.ofNat 2).mul hy.sqrt))
    apply le_of_sq_le_sq _ hb
    rw [mul_pow, K.sq_sqrt hE.1, show (2:K)^2 = 4 by norm_num]
    exact (le_div_iff₀' (by norm_num : (0:K) < 4)).mp hE.2
  exact (reads_boxZ_k .zero B' l (cg.mono fun c =>
      (continuous_id.mul c.1).intervalIntegrable ..)).eq
    (reads_boxZ_k .zero ((B'.pow 2).div (.ofNat 4) (by norm_num)) h (cg.mono fun c =>
      (continuous_rhs c.1).intervalIntegrable ..))
    (cg.mono fun c => energy_real (le_max_right ..) c.1)

lemma interval_rad_energy {f : K → B} {b : K} (hb : 0 ≤ b)
    (hf : LiftsOn f (Set.Icc 0 b)) :
    ∫ᶻ r in 0..b, r • f r = ∫ᶻ E in 0..b^2/4, (2:K) • f (2 * K.sqrt E) := by
  refine Cart.coord.injective (funext fun i => ?_)
  simp only [Cart.coord_integralZ, map_smul, Pi.smul_apply, smul_eq_mul]
  exact energy_k hb (LiftsOn.coord_iff.mp hf i)

end

/-! ## Disintegrating Hopf -/

lemma sphere_iff {z : Sp} : z ∈ spSphere ↔ erg z = 1/4 := by
  rw [erg, div_left_inj' (by norm_num : (4:K) ≠ 0)]
  rfl

lemma spin_mem (r : KS3) {z : Sp} (hz : z ∈ spSphere) : spin r z ∈ spSphere := by
  rwa [sphere_iff, erg_spin, ← sphere_iff]

lemma phase_mem (θ : K) {z : Sp} (hz : z ∈ spSphere) : phase θ z ∈ spSphere := by
  rwa [sphere_iff, erg_phase, ← sphere_iff]

lemma lift_rotate : Lifts (Function.uncurry KS2.rotate) :=
  ⟨Function.uncurry S2.rotate, fun _ _ _ h => h.fst.ks2_rotate h.snd⟩

section

variable {f : Sp → B} (hf : LiftsOn f spSphere)

include hf

variable [IntegrationTheory]

lemma fiberAvg_dir (z : Sp) (hz : z ∈ spSphere) :
    fiberAvg f (dir z) = ∫ᶻ θ, f (phase θ z) ∂circleZ := by
  obtain ⟨he, hw⟩ := momUnit_spec (dir z)
  obtain ⟨t, ht⟩ := exists_sp_phase ((sphere_iff.mp hz).trans (sphere_iff.mp hw).symm) he.symm
  rw [fiberAvg, ← ht]
  simp only [← phase_add]
  refine circleZ_translate t (f := fun θ => f (phase θ z))
    (PeriodicAngle.phase.post fun a => f (spC a z)) ?_
  exact hf.comp (free_spC.lifts LiftsOn.id.phase (.const z)) fun _ _ => phase_mem _ hz

variable [GenericTheory]

lemma lifts_fiberAvg : Lifts (fiberAvg f) := by
  apply liftsOn_descend_dir LiftsOn.id
  refine LiftsOn.congr (f := fun p => ∫ᶻ θ, f (phase θ p.2.1) ∂circleZ) ?_
    (fun p hp => by rw [← hp.2, fiberAvg_dir hf _ p.2.2])
  exact .integralZ_finite (hf.comp
    (free_spC.lifts LiftsOn.id.snd.phase LiftsOn.id.fst.snd.ksph_val)
      fun x _ => phase_mem _ x.1.2.2)

end

section

variable [KAreaRender] [KAreaSym]

lemma rotate_integral {g : KS2 → B} (hg : Lifts g) (r : KS3) :
    ∫ᶻ n, g (KS2.rotate r n) ∂kProb2 = ∫ᶻ n, g n ∂kProb2 := by
  have h : Lifts (fun n => g (KS2.rotate r n)) :=
    (((LiftsOn.const r).pair .id).post lift_rotate).post hg
  rw [kProb_integral h, kProb_integral hg, kArea2_rotate r hg]

variable {f : Sp → B} (hf : LiftsOn f spSphere)

include hf

lemma spin_integral {z : Sp} (hz : z ∈ spSphere) :
    ∫ᶻ r, f (spin r z) ∂kProb3 = ∫ᶻ w, f w.1 ∂kProb3 := by
  have h : Lifts (fun r => f (spin r z)) :=
    hf.comp (free_spMat.lifts (free_qmat.lifts LiftsOn.id.ksph_val) (.const z))
      fun r _ => spin_mem r hz
  have g : Lifts (fun w : KS3 => f w.1) := hf.comp LiftsOn.id.ksph_val fun w _ => w.2
  rw [kProb_integral h, kProb_integral g]
  congr 1
  let L : Sp →ₗ[K] Sp := (free_spMat.comp_left free_qmat).symm.toBilin z
  exact kArea_comp_matrix (LinearMap.toMatrix' L) (fun r => ⟨_, spin_mem r hz⟩) g
    (fun _ => (LinearMap.toMatrix'_mulVec L _).symm)

variable [IntegrationTheory] [GenericTheory]

/-- The fiber mean evaluated at rotated points, averaged over rotations. -/
lemma fiber_rotate (n : KS2) :
    ∫ᶻ r, fiberAvg f (KS2.rotate r n) ∂kProb3 = ∫ᶻ w, f w.1 ∂kProb3 := by
  let z := momUnit n
  have hd : dir z = n := (momUnit_spec n).1
  have hz : z ∈ spSphere := (momUnit_spec n).2
  have nz : z ≠ 0 := KSph.val_ne_zero ⟨z,hz⟩
  have eq (r : KS3) :
      fiberAvg f (KS2.rotate r n) = ∫ᶻ θ, f (spin r (phase θ z)) ∂circleZ := by
    rw [← hd, ← dir_spin r nz, fiberAvg_dir hf _ (spin_mem r hz)]
    simp only [spin_phase]
  simp only [eq]
  rw [integralZ_swap_finite]
  · simp only [spin_integral hf (phase_mem _ hz), circleZ_const]
  · exact hf.comp (free_spMat.lifts (free_qmat.lifts LiftsOn.id.fst.ksph_val)
      (free_spC.lifts LiftsOn.id.snd.phase (.const z)))
        fun _ _ => spin_mem _ (phase_mem _ hz)

lemma kProb3_dir :
    ∫ᶻ z, f z.1 ∂kProb3 =
      ∫ᶻ n, (∫ᶻ θ, f (phase θ (momUnit n)) ∂circleZ) ∂kProb2 := by
  have l := lifts_fiberAvg hf
  have h :
      ∫ᶻ r, ∫ᶻ n, fiberAvg f (KS2.rotate r n) ∂kProb2 ∂kProb3 =
        ∫ᶻ n, ∫ᶻ r, fiberAvg f (KS2.rotate r n) ∂kProb3 ∂kProb2 :=
    integralZ_swap_finite ((lift_rotate.post l).mono (Set.subset_univ _))
  simp only [fiber_rotate hf, rotate_integral l, integralZ_const, kProb_mass, one_smul] at h
  exact h.symm

end

/-! ## Energy and angles -/

def perFiber (f : Sp → B) (z : Sp) : B :=
  ∫ᶻ E, spJac E • f ((2 * K.sqrt E) • z)

section

variable [IntegrationTheory] {f : Sp → B}

omit [Module K B] [Prices B] [Arcs B] [Cart B]
  [AddCommGroup R] [Module ℝ R] [RepsCart B R] in
lemma cutoff (hf : IntegrableZ f volumeZ) :
    ∃ b, 0 ≤ b ∧ ∀ x, b ≤ krad x → f x = 0 := by
  obtain ⟨p, hp⟩ := hf.boundSupport
  obtain ⟨q,hq⟩ := exists_lt p
  refine ⟨mon q, (mon_pos q).le, fun x hx => ?_⟩
  by_contra h
  exact (hx.trans (le_abs_self _)).not_gt ((hp x h).krad.high hq).abs_lt_mon

lemma restrict (hf : Lifts f) {b : K}
    (h : ∀ x, b ≤ krad x → f x = 0) {z} (hz : z ∈ spSphere) :
    perFiber f z = ∫ᶻ E in 0..b^2/4, spJac E • f ((2 * K.sqrt E) • z) := by
  have hp : 0 ≤ b^2/4 := by positivity
  refine volumeZ_eq_boxZ ?_ (fun _ => hp) ?_
  · exact ((LiftsOn.const _).mul (LiftsOn.id.max (.const 0))).smul
      ((((LiftsOn.const _).mul LiftsOn.id.sqrt).smul (.const z)).post hf)
  intro E hE
  rw [boxZ_set_k, Set.uIcc_of_le hp]
  have nn : 0 ≤ E := le_of_not_gt fun g => hE (by
    rw [spJac, max_eq_right g.le, mul_zero, zero_smul])
  refine ⟨nn, le_of_not_gt fun g => hE ?_⟩
  rw [h, smul_zero]
  rw [krad_smul, krad_eq_one.mpr hz, mul_one]
  apply le_of_sq_le_sq _ (abs_nonneg _)
  rw [sq_abs, mul_pow, K.sq_sqrt nn, show (2:K)^2 = 4 by norm_num]
  exact (div_le_iff₀' (by norm_num : (0:K) < 4)).mp g.le

variable [FilterTheory] [RenderIntegrationTheory] [KAreaRender]

lemma radial (hf : Lifts f) {b : K} (hb : 0 ≤ b)
    (h : ∀ x, b ≤ krad x → f x = 0) {z} (hz : z ∈ spSphere) :
    perFiber f z = kArea3.mass • ∫ᶻ r in 0..b, r^3 • f (r • z) := by
  have l : LiftsOn (fun r : K => r^2 • f (r • z)) (Set.Icc 0 b) :=
    (LiftsOn.id.pow 2).smul ((LiftsOn.id.smul (.const z)).post hf)
  simp only [pow_succ' _ 2, mul_smul]
  rw [interval_rad_energy hb l, ← integralZ_smul, restrict hf h hz]
  refine integralZ_congr' fun E _ => ?_
  rw [smul_smul (2:K), smul_smul, kArea3_mass, mul_pow (2:K), K.sq_sqrt', spJac]
  congr 1
  ring

variable [GenericTheory]

lemma liftsOn_spJac_int (hf : IntegrableZ f volumeZ) :
    LiftsOn (perFiber f) spSphere := by
  obtain ⟨b,hb,h⟩ := cutoff hf
  refine LiftsOn.congr ?_ (fun _ hz => (radial hf.lifts hb h hz).symm)
  exact (LiftsOn.const _).smul (.integralZ_finite
    ((LiftsOn.id.snd.pow 3).smul ((LiftsOn.id.snd.smul LiftsOn.id.fst).post hf.lifts)))

variable [KAnnulus]

lemma volumeZ_erg (hf : IntegrableZ f volumeZ) :
    ∫ᶻ z, f z = ∫ᶻ z, perFiber f z.1 ∂kProb3 := by
  obtain ⟨b,hb,h⟩ := cutoff hf
  have l : Lifts (fun z : KS3 => perFiber f z.1) :=
    (liftsOn_spJac_int hf).comp LiftsOn.id.ksph_val fun z _ => z.2
  have e (z : KS3) := radial hf.lifts hb h z.2
  rw [volumeZ_polar (n := 3) hf.lifts hb h, kProb_integral l]
  simp only [e]
  rw [integralZ_smul, inv_smul_smul₀ (mass_kArea_pos _).ne', integralZ_swap_finite]
  · simp only [integralZ_smul]
  · exact (LiftsOn.id.snd.pow 3).smul ((LiftsOn.id.snd.smul LiftsOn.id.fst.ksph_val).post hf.lifts)

lemma volumeZ_dir [KAreaSym] (hf : IntegrableZ f volumeZ)
    (he : ∀ θ z, f (phase θ z) = f z) :
    ∫ᶻ z, f z = ∫ᶻ n, perFiber f (momUnit n) ∂kProb2 := by
  have h (θ : K) (z : Sp) : perFiber f (phase θ z) = perFiber f z := by
    refine integralZ_congr' fun E _ => ?_
    rw [phase_eq_spC, ← spC_smul, ← phase_eq_spC, he]
  rw [volumeZ_erg hf, kProb3_dir (liftsOn_spJac_int hf)]
  simp only [h, circleZ_const]

end

omit [Zoom] in
theorem provider [ElemTheory] [KPolarAPI] [IntegrationTheory] [GenericTheory]
    [FilterTheory] [RenderIntegrationTheory] [KBridgeTheory] :
    SpinTheory where
  twX_twMove := twX_twMove
  twY_twMove := twY_twMove
  twX_twLoc_broad := twX_twLoc_broad
  twY_twLoc_broad := twY_twLoc_broad
  normSq_twX_broad := normSq_twX_broad
  normSq_twY_broad := normSq_twY_broad
  hasDifZ_twX_boost := hasDifZ_twX_boost
  hasDifZ_twY_boost := hasDifZ_twY_boost
  hasDifZ_spin := hasDifZ_spin
  interval_rad_energy := interval_rad_energy
  lifts_fiberAvg h := lifts_fiberAvg h
  fiberAvg_dir h := fiberAvg_dir h
  liftsOn_spJac_int := liftsOn_spJac_int
  kProb3_dir h := kProb3_dir h
  volumeZ_erg := volumeZ_erg
  volumeZ_dir := volumeZ_dir

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Pack.SpinProof.provider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.SpinProof
