module

public import OAI.MathematicalPhysics.NewtonianGravity.Five.Hamilton
public import OAI.MathematicalPhysics.NewtonianGravity.Five.Lens
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox

noncomputable section

open Filter MeasureTheory Set
open Complex (I)
open scoped Topology InnerProductSpace ComplexConjugate
    OAI.MathematicalPhysics.NewtonianGravity.FastNormed

set_option maxSynthPendingDepth 2

namespace OAI.MathematicalPhysics.NewtonianGravity.Five

open Lens
open scoped FastWave

/-! ## Penalties for transport -/

@[expose] public section

namespace Transport

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def slack {X : Type} (b : X → ℝ) (h : ℝ) (z : X) : ℝ :=
  1 - (1 - delta h) * b z

/-- Penalize failure of the test to be 1; leave an offset of the order of the
packet width (at the initial time). -/
def penalty {X : Type} (b : X → ℝ) (k : ℕ) (h : ℝ) (z : X) : ℝ :=
  slack b h z ^ k

variable {b : ℝ × E × E → ℝ} {S : System E} {h : ℝ}

lemma slack_range (hb : IsTest S b) (hh : delta h ∈ Ioc 0 1) (z) :
    slack b h z ∈ Icc (delta h) 1 := by
  have h₁ := sub_nonneg.mpr hh.2
  exact ⟨le_sub_comm.mpr (mul_le_of_le_one_right h₁ (hb.range z).2),
    sub_le_self _ (mul_nonneg h₁ (hb.range z).1)⟩

lemma penalty_range (hb : IsTest S b) (hh : delta h ∈ Ioc 0 1) (k : ℕ) (z) :
    penalty b k h z ∈ Icc 0 1 :=
  have hl := hh.1.le.trans (slack_range hb hh z).1
  ⟨pow_nonneg hl _, pow_le_one₀ hl (slack_range hb hh z).2⟩

lemma penalty_smooth (hb : IsTest S b) (k : ℕ) (h : ℝ) :
    ContDiff ℝ 1 (penalty b k h) :=
  (contDiff_const.sub (contDiff_const.mul hb.smooth)).pow _

lemma penalty_grad (hb : IsTest S b) (k : ℕ) (h : ℝ) (z v) :
    fderiv ℝ (penalty b k h) z v =
      ((k : ℝ) * penalty b (k - 1) h z) * (-((1 - delta h) * fderiv ℝ b z v)) := by
  have hd := ((((hb.smooth.differentiable one_ne_zero z).hasFDerivAt.const_mul
    (1 - delta h)).const_sub 1).pow k)
  unfold penalty slack
  rw [hd.fderiv, nsmul_eq_mul]
  rfl

lemma penalty_test (hb : IsTest S b) (hh : delta h ∈ Ioc 0 1) (k : ℕ) :
    IsTest S (penalty b k h) := by
  refine ⟨penalty_smooth hb k h, penalty_range hb hh k, ?_, ?_⟩
  · obtain ⟨D, hD⟩ := hb.bound
    refine ⟨k * D, fun t x p v => ?_⟩
    obtain ⟨hl, hu⟩ := penalty_range hb hh (k - 1) (t, x, p)
    rw [penalty_grad hb, abs_mul, abs_neg, abs_mul (1 - delta h),
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg k) hl),
      abs_of_nonneg (sub_nonneg.mpr hh.2), mul_assoc _ D]
    exact mul_le_mul (mul_le_of_le_one_right (Nat.cast_nonneg _) hu)
      ((mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ hh.1.le)).trans (hD ..))
      (mul_nonneg (sub_nonneg.mpr hh.2) (abs_nonneg _)) (Nat.cast_nonneg _)
  · obtain ⟨c, hc, ht⟩ := hb.tangent
    refine ⟨c, hc, fun t h0 i x p hx v => ?_⟩
    rw [penalty_grad hb, ht t h0 i x p hx v, mul_zero, neg_zero, mul_zero]

end Transport

end

namespace Commutator

open SchwartzMap
open scoped ContDiff FourierTransform Real

variable {K F : Type} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Characters of the displacement variable. -/
def wave (y : C(K, F)) (e : F) : C(K, ℂ) :=
  ⟨fun k => Complex.exp (⟪e, y k⟫_ℝ * I),
    ((Complex.continuous_ofReal.comp (continuous_const.inner y.continuous)).mul
      continuous_const).cexp⟩

lemma norm_wave (y : C(K, F)) (e : F) : ‖wave y e‖ ≤ 1 :=
  (ContinuousMap.norm_le _ zero_le_one).mpr fun _ => (Complex.norm_exp_ofReal_mul_I _).le

omit [CompactSpace K] in
lemma continuous_wave (y : C(K, F)) : Continuous (wave y) :=
  ContinuousMap.continuous_of_continuous_uncurry _ <|
    ((Complex.continuous_ofReal.comp
      (continuous_fst.inner (y.continuous.comp continuous_snd))).mul
      continuous_const).cexp

/-! ## Testing on smooth data -/

section Inversion

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

lemma moments (f : 𝓢(F, ℂ)) (a : ℝ) (m n : ℕ) :
    Integrable (fun x => (1 + a * ‖x‖) ^ m * (‖x‖ ^ n * ‖f x‖)) := by
  induction m generalizing n with
  | zero =>
    simpa only [pow_zero, one_mul] using f.integrable_pow_mul volume n
  | succ m ih =>
    refine ((ih n).add ((ih (n + 1)).const_mul a)).congr (.of_forall fun x => ?_)
    dsimp only [Pi.add_apply]
    rw [pow_succ, pow_succ]
    rw [mul_left_comm a, ← mul_add, mul_assoc _ (1 + a * _)]
    rw [add_mul, one_mul, mul_assoc a, ← mul_assoc ‖x‖, mul_comm ‖x‖ (_ ^ _)]

variable (K) in
lemma inversion (f : 𝓢(F, ℂ)) {D : ℝ} (hD : 0 ≤ D) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (J : C(K, ℂ) →L[ℂ] ℂ) (y : C(K, F)) (g : C(K, ℂ)),
      (∀ k, g k = f (y k)) →
      ∀ B, (∀ e, ‖J (wave y e)‖ ≤ (1 + D * ‖e‖) ^ m * B) → ‖J g‖ ≤ C * B := by
  let φ := 𝓕 f
  let p (e : F) := (1 + D * (2 * π) * ‖e‖) ^ m * ‖φ e‖
  have ip : Integrable p := by
    simpa only [pow_zero, one_mul] using moments φ (D * (2 * π)) m 0
  refine ⟨∫ e, p e, integral_nonneg (fun e => by unfold p; positivity), ?_⟩
  intro J y g hg B hB
  let v (e : F) := φ e • wave y ((2 * π) • e)
  have iv : Integrable v :=
    φ.integrable.mono (φ.continuous.smul
      ((continuous_wave y).comp (continuous_const.smul continuous_id))).aestronglyMeasurable
      (.of_forall fun e => (norm_smul_le ..).trans <|
        mul_le_of_le_one_right (norm_nonneg _) (norm_wave ..))
  have heq : g = ∫ e, v e := ContinuousMap.ext fun k => by
    have : f = 𝓕⁻ φ := (FourierTransform.fourierInv_fourier_eq f).symm
    rw [hg, this, fourierInv_coe, Real.fourierInv_eq', ContinuousMap.integral_apply iv]
    refine integral_congr_ae (.of_forall fun e => ?_)
    dsimp only
    rw [← real_inner_smul_left, smul_eq_mul, mul_comm]
    rfl
  rw [heq, ← J.integral_comp_comm iv, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (ip.mul_const B) (.of_forall fun e => ?_)
  unfold v p
  rw [map_smul, norm_smul]
  refine (mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)).trans ?_
  rw [norm_smul_of_nonneg (by positivity), ← mul_assoc D, ← mul_assoc,
    mul_comm ‖φ e‖]

end Inversion

variable [FiniteDimensional ℝ F]

variable (K) in
lemma smooth_bound {f : F → ℂ} (hf : ContDiff ℝ ∞ f)
    {s : Set F} (hs : IsCompact s) {D : ℝ} (hD : 0 ≤ D) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (J : C(K, ℂ) →L[ℂ] ℂ) (y : C(K, F)) (g : C(K, ℂ)),
      (∀ k, y k ∈ s) → (∀ k, g k = f (y k)) →
      ∀ B, (∀ e, ‖J (wave y e)‖ ≤ (1 + D * ‖e‖) ^ m * B) → ‖J g‖ ≤ C * B := by
  borelize F
  obtain ⟨r, hr⟩ := hs.isBounded.subset_closedBall 0
  let β : ContDiffBump (0 : F) := ⟨max r 1, _,
    zero_lt_one.trans_le (le_max_right ..), lt_add_one _⟩
  let φ := β.hasCompactSupport.smul_right.toSchwartzMap (β.contDiff.smul hf)
  obtain ⟨C, hc, h⟩ := inversion K φ hD m
  refine ⟨C, hc, fun J y g hy hg => h J y g fun k => ?_⟩
  have hβ := β.one_of_mem_closedBall ((Metric.closedBall_subset_closedBall
    (le_max_left r 1)) (hr (hy k)))
  show _ = β _ • f (y k)
  rw [hg, hβ, one_smul]

lemma smooth_zero (J : C(K, ℂ) →L[ℂ] ℂ) (y : C(K, F))
    (h : ∀ e, J (wave y e) = 0) (f : C(F, ℂ)) : J (f.comp y) = 0 := by
  have hc : Continuous (fun g : C(F, ℂ) => g.comp y) :=
    ContinuousMap.continuous_of_continuous_uncurry _
      (continuous_fst.eval (y.continuous.comp continuous_snd))
  refine closure_minimal ?_ (isClosed_eq (J.continuous.comp hc) continuous_const)
    (ContinuousMap.dense_setOfPred_contDiff f)
  intro g (hg : ContDiff ℝ ∞ g)
  obtain ⟨C, _, hb⟩ := smooth_bound K hg (isCompact_range y.continuous) zero_le_one 0
  have h₁ := hb J y (g.comp y) (mem_range_self) (fun _ => rfl) 0
    (fun e => by rw [h, norm_zero, mul_zero])
  exact norm_le_zero_iff.mp (h₁.trans (mul_zero _).le)

variable (K) in
lemma family {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {f : P × F → ℂ} (hf : ContDiff ℝ ∞ f)
    {s : Set (P × F)} (hs : IsCompact s) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (J : C(K, ℂ) →L[ℂ] ℂ) (y : C(K, F)) (B : ℝ), 0 ≤ B →
      (∀ e, ‖J (wave y e)‖ ≤ (1 + ‖e‖) ^ m * B) →
      ∀ (p : P) (g : C(K, ℂ)), (∀ k, (p, y k) ∈ s) →
        (∀ k, g k = f (p, y k)) → ‖J g‖ ≤ C * B := by
  let A := toEuclidean (E := P × F)
  let L := A.toContinuousLinearMap.comp (.inr ℝ P F)
  let L' := L.adjoint
  obtain ⟨C, hc, h⟩ := smooth_bound K (hf.comp A.symm.contDiff)
    (hs.image A.continuous) (norm_nonneg L') m
  refine ⟨C, hc, ?_⟩
  intro J y B hB hJ p g hy hg
  let z : C(K, _) := ⟨_, A.continuous.comp ((continuous_const (y := p)).prodMk y.continuous)⟩
  have hz k : z k = A (p, 0) + L (y k) := by
    show A (p, y k) = _ + A (0, y k)
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  refine h J z g (fun k => mem_image_of_mem _ (hy k)) ?_ B ?_
  · intro k
    exact (hg k).trans (congrArg f (A.symm_apply_apply _).symm)
  · intro e
    have wa : wave z e = Complex.exp (⟪e, A (p, 0)⟫_ℝ * I) • wave y (L' e) :=
      ContinuousMap.ext fun k => by
        change Complex.exp (⟪e, z k⟫_ℝ * I) = _ * Complex.exp (⟪L' e, y k⟫_ℝ * I)
        rw [hz, inner_add_right, L.adjoint_inner_left, Complex.ofReal_add,
          add_mul, Complex.exp_add]
    rw [wa, map_smul, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact (hJ _).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (add_nonneg zero_le_one (norm_nonneg _))
        (add_le_add le_rfl (L'.le_opNorm _)) _) hB)

/-! ## Taylor estimate on the packet ball -/

/-- Linear multipliers. -/
def coord (y : C(K, F)) : F →ₗ[ℝ] C(K, ℂ) where
  toFun e := ⟨_, Complex.continuous_ofReal.comp
    (continuous_const (y := e) |>.inner y.continuous)⟩
  map_add' _ _ := ContinuousMap.ext fun _ =>
    (congrArg Complex.ofReal (inner_add_left ..)).trans (Complex.ofReal_add ..)
  map_smul' _ _ := ContinuousMap.ext fun _ =>
    (congrArg Complex.ofReal (real_inner_smul_left ..)).trans (Complex.ofReal_mul ..)

omit [FiniteDimensional ℝ F] in
lemma wave_deriv (y : C(K, F)) (e : F) :
    HasDerivAt (fun t : ℝ => wave y (t • e)) (I • coord y e) 0 := by
  have he : wave y ((0 : ℝ) • e) = 1 := ContinuousMap.ext fun k => by
    change Complex.exp (⟪(0 : ℝ) • e, y k⟫_ℝ * I) = 1
    rw [zero_smul, inner_zero_left, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  have h : Continuous (fun t : ℝ => wave y (t • e) * (I • coord y e)) :=
    ((continuous_wave y).comp (continuous_id.smul continuous_const)).mul continuous_const
  rw [← one_mul (I • _), ← he]
  refine hasDerivAt_of_eval h ?_ _
  intro t k
  change HasDerivAt (fun t => Complex.exp (⟪t • e, y k⟫_ℝ * I))
    (Complex.exp (⟪t • e, y k⟫_ℝ * I) * (I * ⟪e, y k⟫_ℝ)) t
  simp only [real_inner_smul_left]
  rw [mul_comm I]
  refine ((HasDerivAt.ofReal_comp ?_).mul_const I).cexp
  simpa only [one_mul] using (hasDerivAt_id' t).mul_const ⟪e, y k⟫_ℝ

lemma increment {f f' : ℝ → ℂ} (hf : ∀ t, HasDerivAt f (f' t) t)
    {C a : ℝ} (hC : 0 ≤ C) (ha : 0 ≤ a) (bound : ∀ t ∈ Icc 0 a, ‖f' t‖ ≤ C) :
    ∀ t ∈ Icc 0 a, ‖f t - f 0‖ ≤ C * a := by
  intro t ht
  apply ((convex_Icc 0 a).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hf t).hasDerivWithinAt) bound ⟨le_rfl, ha⟩ ht).trans
  rw [sub_zero, Real.norm_of_nonneg ht.1]
  exact mul_le_mul_of_nonneg_left ht.2 hC

lemma remainder (J : C(K, ℂ) →L[ℂ] ℂ) {g q r : ℝ → C(K, ℂ)}
    (h : ∀ t, HasDerivAt g (q t) t) (h' : ∀ t, HasDerivAt q (r t) t)
    {C a : ℝ} (hC : 0 ≤ C) (ha : 0 ≤ a) (bound : ∀ t ∈ Icc 0 a, ‖J (r t)‖ ≤ C) :
    ‖J (g a - g 0 - a • q 0)‖ ≤ C * a ^ 2 := by
  have df (t : ℝ) : HasDerivAt (fun t => J (g t - t • q 0)) (J (q t) - J (q 0)) t := by
    have ht := (hasDerivAt_id' t).smul_const (q 0)
    rw [one_smul] at ht
    rw [← map_sub]
    exact (J.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t ((h t).sub ht)
  have dq (t : ℝ) : HasDerivAt (fun t => J (q t)) (J (r t)) t :=
    (J.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (h' t)
  have hh := increment df (mul_nonneg hC ha) ha (increment dq hC ha bound) a ⟨ha, le_rfl⟩
  rw [zero_smul, sub_zero, ← map_sub, sub_right_comm, mul_assoc, ← sq] at hh
  exact hh

local notation "Vars" => (ℝ × F) × F

omit [FiniteDimensional ℝ F] in
lemma dt {g : Vars → ℂ} (hg : ContDiff ℝ ∞ g) :
    ∃ q : Vars → ℂ, ContDiff ℝ ∞ q ∧ ∀ t x y,
      HasDerivAt (fun t => g ((t, x), y)) (q ((t, x), y)) t := by
  refine ⟨fun v => fderiv ℝ g v ((1, 0), 0),
    (hg.fderiv_right (by simp)).clm_apply contDiff_const, fun t x y => ?_⟩
  have hd : HasDerivAt (fun t => ((t, x), y)) ((1, 0), 0) t := by
    simpa only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, smul_eq_mul, mul_one,
      zero_add, add_zero] using
      ((hasDerivAt_id' t).smul_const (((1 : ℝ), 0), 0)).const_add ((0, x), y)
  exact (hg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hd

omit [FiniteDimensional ℝ F] [CompactSpace K] in
lemma curry {g : Vars → ℂ} (hg : ContDiff ℝ ∞ g) (x : F) (y : C(K, F)) :
    ∃ f : ℝ → C(K, ℂ), Continuous f ∧ ∀ t k, f t k = g ((t, x), y k) :=
  ⟨fun t => ⟨_, hg.continuous.comp ((continuous_const (y := (t, x))).prodMk y.continuous)⟩,
    ContinuousMap.continuous_of_continuous_uncurry _ (hg.continuous.comp
      ((continuous_fst.prodMk continuous_const).prodMk (y.continuous.comp continuous_snd))),
    fun _ _ => rfl⟩

variable (K) in
lemma taylor {f : F → ℂ} (hf : ContDiff ℝ ∞ f) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (J : C(K, ℂ) →L[ℂ] ℂ) (y : C(K, F)), (∀ k, ‖y k‖ ≤ 1) →
      ∀ B : ℝ, 0 ≤ B → (∀ e, ‖J (wave y e)‖ ≤ (1 + ‖e‖) ^ m * B) →
      ∀ x : F, ‖x‖ ≤ 1 →
      ∃ (g : ℝ → C(K, ℂ)) (q : C(K, ℂ)), (∀ t k, g t k = f (x + t • y k)) ∧
        (∀ k, HasDerivAt (fun t : ℝ => f (x + t • y k)) (q k) 0) ∧
        ∀ a ∈ Icc (0 : ℝ) 1, ‖J (g a - g 0 - a • q)‖ ≤ C * B * a ^ 2 := by
  have hg : ContDiff ℝ ∞ (fun v : Vars => f (v.1.2 + v.1.1 • v.2)) :=
    hf.comp (contDiff_fst.snd.add (contDiff_fst.fst.smul contDiff_snd))
  obtain ⟨u, hu, dg⟩ := dt hg
  obtain ⟨v, hv, du⟩ := dt hu
  have ball : IsCompact {x : F | ‖x‖ ≤ 1} := by
    simpa only [Metric.closedBall, dist_zero_right] using isCompact_closedBall (0 : F) 1
  obtain ⟨C, hC, bound⟩ := family K hv
    (((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod ball).prod ball) m
  refine ⟨C, hC, ?_⟩
  intro J y hy B hB hw x hx
  obtain ⟨g, _, eg⟩ := curry hg x y
  obtain ⟨q, hq, eq⟩ := curry hu x y
  obtain ⟨r, hr, er⟩ := curry hv x y
  refine ⟨g, q 0, eg, fun k => (eq 0 k).symm ▸ dg 0 x (y k), fun a ha =>
    remainder J (hasDerivAt_of_eval hq ?_) (hasDerivAt_of_eval hr ?_) (mul_nonneg hC hB) ha.1 ?_⟩
  · intro t k
    simpa only [eg, eq] using dg t x (y k)
  · intro t k
    simpa only [eq, er] using du t x (y k)
  · intro t ht
    exact bound J y B hB hw (t, x) (r t)
      (fun k => ⟨⟨⟨ht.1, ht.2.trans ha.2⟩, hx⟩, hy k⟩) (er t)

/-! ## Homogeneity -/

variable {d : ℕ} (P : Pair F d)

lemma smooth_potential :
    ∃ f : F → ℂ, ContDiff ℝ ∞ f ∧ ∀ x, 1 / 2 ≤ ‖P.Q x‖ → f x = P.pot x := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
    ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  refine ⟨fun x => Complex.ofReal ((1 - b (P.Q x)) * P.pot x),
    Complex.ofRealCLM.contDiff.comp (contDiff_iff_contDiffAt.mpr fun x => ?_), ?_⟩
  · by_cases hx : P.Q x = 0
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      have : Metric.closedBall 0 b.rIn ∈ 𝓝 (P.Q x) := hx.symm ▸
        Metric.closedBall_mem_nhds _ b.rIn_pos
      filter_upwards [(P.Q.continuous.tendsto x) this] with y hy
      rw [b.one_of_mem_closedBall hy, sub_self]
      exact zero_mul _
    · exact (contDiffAt_const.sub (b.contDiff.comp P.Q.contDiff).contDiffAt).mul
        (P.contDiffAt_pot hx)
  · intro x hx
    dsimp only
    rw [b.zero_of_le_dist (by rwa [dist_zero_right]), sub_zero, one_mul]

variable {x : F} {r ε : ℝ}

/-- Scale the potential on a ball of relative radius 1/2 around x. Project
the scaled center to the normal space to keep its norm 1. -/
lemma scale {f : F → ℂ} (hf : ∀ x, 1 / 2 ≤ ‖P.Q x‖ → f x = P.pot x)
    (hx : ‖P.Q x‖ = r) (hr : 0 < r) (hε : ε ≤ r / 2) :
    ∃ z : F, ‖z‖ ≤ 1 ∧ ∀ v : F, ‖v‖ ≤ 1 / 2 →
      P.regPot ε (x + r • v) = P.pot (x + r • v) ∧
      (P.pot (x + r • v) : ℂ) = r ^ (-P.alpha) • f (z + v) := by
  let w := r⁻¹ • P.Q x
  have hw : ‖w‖ = 1 := by
    unfold w
    rw [norm_smul_of_nonneg (inv_nonneg.mpr hr.le), hx, inv_mul_cancel₀ hr.ne']
  refine ⟨P.adj w, (by rw [P.norm_adjoint_Q, hw]), fun v hv => ?_⟩
  have hw' : 1 / 2 ≤ ‖P.Q (P.adj w + v)‖ := by
    rw [map_add, P.Q_sq]
    refine le_of_add_le_add_right ((add_le_add le_rfl ((P.norm_Q_le _).trans hv)).trans ?_)
    rw [add_halves, ← hw]
    simpa only [add_sub_cancel_right] using norm_sub_le (w + P.Q v) (P.Q v)
  have e : ‖P.Q (x + r • v)‖ = r * ‖P.Q (P.adj w + v)‖ := by
    rw [map_add, map_add, map_smul, P.Q_sq, ← norm_smul_of_nonneg hr.le, smul_add]
    dsimp only [w]
    rw [smul_inv_smul₀ hr.ne']
  constructor
  · have he : ε ≤ ‖P.Q (x + r • v)‖ := hε.trans (by
      rw [e, ← mul_one_div]
      exact mul_le_mul_of_nonneg_left hw' hr.le)
    rw [Pair.regPot, max_eq_left he]
    rfl
  · rw [hf _ hw', Pair.pot, Pair.pot, e, Real.mul_rpow hr.le (norm_nonneg _),
      mul_left_comm P.c, Complex.ofReal_mul]
    rfl

lemma path_deriv (hx : P.Q x ≠ 0) (r : ℝ) (v : F) :
    HasDerivAt (fun t : ℝ => Complex.ofReal (P.pot (x + r • (t • v))))
      (r • Complex.ofReal ⟪P.force x, v⟫_ℝ) 0 := by
  have h : HasDerivAt (fun t : ℝ => x + r • (t • v)) (r • v) 0 := by
    have h := (hasDerivAt_id' (0 : ℝ)).smul_const v
    rw [one_smul] at h
    exact (h.const_smul r).const_add x
  have hd := ((P.contDiffAt_pot hx).differentiableAt one_ne_zero).hasFDerivAt
  have hc := (hd.comp_hasDerivAt_of_eq _ h (by rw [zero_smul, smul_zero, add_zero])).ofReal_comp
  rw [map_smul, P.fderiv_pot_apply hx, smul_eq_mul, Complex.ofReal_mul] at hc
  exact hc

omit [FiniteDimensional ℝ F] in
lemma norm_half {t : ℝ} {v : F} (ht : ‖t‖ ≤ 1 / 2) (hv : ‖v‖ ≤ 1) :
    ‖t • v‖ ≤ 1 / 2 :=
  (norm_smul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) hv).trans ht)

lemma pair_zero (J : C(K, ℂ) →L[ℂ] ℂ) (y : C(K, F))
    (h : ∀ e, J (wave y (P.adj e)) = 0)
    (x : F) (ρ ε : ℝ) (hε : 0 < ε) :
    ∃ g : C(K, ℂ), (∀ k, g k = P.regPot ε (x + ρ • y k)) ∧
      J (g - ρ • coord y (P.force x)) = 0 := by
  let z : C(K, _) := ⟨_, P.Q.continuous.comp y.continuous⟩
  have hz (e) : J (wave z e) = 0 := by
    have hw : wave z e = wave y (P.adj e) := ContinuousMap.ext fun k => by
      change Complex.exp (⟪e, P.Q (y k)⟫_ℝ * I) = _
      rw [← P.Q.adjoint_inner_left]
      rfl
    rw [hw, h]
  have ht : Continuous (fun v => ‖P.Q x + ρ • v‖) :=
    ((continuous_const (y := P.Q x)).add ((continuous_const (y := ρ)).smul continuous_id)).norm
  let u : C(EuclideanSpace ℝ (Fin d), ℂ) := ⟨fun v => Complex.ofReal
    (P.c * max ‖P.Q x + ρ • v‖ ε ^ (-P.alpha)),
    Complex.continuous_ofReal.comp <| continuous_const.mul
      ((ht.max (continuous_const (y := ε)))
        |>.rpow_const fun _ => Or.inl (hε.trans_le (le_max_right ..)).ne')⟩
  refine ⟨u.comp z, fun k => ?_, ?_⟩
  · rw [Pair.regPot, map_add, map_smul]
    rfl
  obtain ⟨e, he⟩ := P.force_mem_range x
  let v : C(EuclideanSpace ℝ (Fin d), ℂ) := ⟨_, Complex.continuous_ofReal.comp
    ((continuous_const (y := e)).inner continuous_id)⟩
  have eq : coord y (P.force x) = v.comp z := ContinuousMap.ext fun k => by
    change Complex.ofReal ⟪P.force x, y k⟫_ℝ = _
    change P.adj e = _ at he
    rw [← he, P.Q.adjoint_inner_left]
    rfl
  rw [eq, map_sub, J.map_smul_of_tower, smooth_zero J z hz, smooth_zero J z hz,
    smul_zero, sub_zero]

variable (K) in
lemma pair_bound (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (J : C(K, ℂ) →L[ℂ] ℂ) (y : C(K, F)), (∀ k, ‖y k‖ ≤ 1) →
      J 1 = 0 → ∀ B : ℝ, 0 ≤ B → (∀ e, ‖J (wave y e)‖ ≤ (1 + ‖e‖) ^ m * B) →
      ∀ (x : F) (ρ ε R : ℝ), 0 < R → ρ ∈ Ioc 0 (R / 2) → ε ∈ Ioc 0 (R / 2) →
        (‖P.Q x‖ ≤ R → ∀ e, J (wave y (P.adj e)) = 0) →
        ∃ g : C(K, ℂ), (∀ k, g k = P.regPot ε (x + ρ • y k)) ∧
          ‖J (g - ρ • coord y (P.force x))‖ ≤
            R ^ (-P.alpha) * (C * B * (ρ / R) ^ 2) := by
  obtain ⟨f, hf, eq⟩ := smooth_potential P
  obtain ⟨C, hc, ht⟩ := taylor K hf m
  refine ⟨C, hc, ?_⟩
  intro J y hy hJ B hB hw x ρ ε R hR hρ hε h
  let r := ‖P.Q x‖
  obtain hr | hr := le_total r R
  · obtain ⟨g, hg, hz⟩ := pair_zero P J y (h hr) x ρ ε hε.1
    exact ⟨g, hg, by rw [hz, norm_zero]; positivity⟩
  have hr' := hR.trans_le hr
  have hd := div_le_div_of_nonneg_left hρ.1.le hR hr
  let a := ρ / r
  have ha : 0 < a := div_pos hρ.1 hr'
  have ha' : ‖a‖ ≤ 1 / 2 :=
    (Real.norm_of_nonneg ha.le).le.trans (hd.trans
      ((div_le_iff₀ hR).mpr (by rw [one_div, inv_mul_eq_div]; exact hρ.2)))
  have hac : a * r = ρ := div_mul_cancel₀ _ hr'.ne'
  obtain ⟨z, hz, scale⟩ := scale P eq rfl hr'
    (hε.2.trans (div_le_div_of_nonneg_right hr zero_le_two))
  obtain ⟨g, q, hg, hq, bound⟩ := ht J y hy B hB hw z hz
  refine ⟨r ^ (-P.alpha) • g a, fun k => ?_, ?_⟩
  · obtain ⟨he, he'⟩ := scale _ (norm_half ha' (hy k))
    rw [ContinuousMap.smul_apply, hg, ← he', ← he, smul_smul, mul_comm r, hac]
  have hq' : r ^ (-P.alpha) • q = r • coord y (P.force x) :=
    ContinuousMap.ext fun k => by
      have hp := path_deriv P (norm_pos_iff.mp hr') r (y k)
      refine ((hq k).const_smul (r ^ (-P.alpha))).unique (hp.congr_of_eventuallyEq ?_)
      filter_upwards [Metric.closedBall_mem_nhds 0 (one_half_pos (α := ℝ))] with t ht
      exact (scale _ (norm_half (by rwa [Metric.mem_closedBall, dist_zero_right] at ht)
        (hy k))).2.symm
  have hc' : g 0 = f z • (1 : C(K, ℂ)) :=
    ContinuousMap.ext fun k => by
      rw [hg, zero_smul, add_zero, ContinuousMap.smul_apply, ContinuousMap.one_apply,
        smul_eq_mul, mul_one]
  have h0 : J (g 0) = 0 := by rw [hc', map_smul, hJ, smul_zero]
  have hv : r ^ (-P.alpha) • (a • q) = ρ • coord y (P.force x) := by
    rw [smul_comm, hq', smul_smul, hac]
  have hp : 0 ≤ r ^ (-P.alpha) := Real.rpow_nonneg hr'.le _
  rw [← hv, ← smul_sub, J.map_smul_of_tower, norm_smul_of_nonneg hp]
  apply mul_le_mul (Real.rpow_le_rpow_of_nonpos hR hr (neg_nonpos.mpr P.alpha_pos.le))
    _ (norm_nonneg _) (Real.rpow_nonneg hR.le _)
  have hb := bound a ⟨ha.le, (le_abs_self _).trans (ha'.trans one_half_lt_one.le)⟩
  rw [sub_right_comm, map_sub, h0, sub_zero] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hd _) (by positivity))

lemma decay {α u C B c T δ : ℝ} (hu : u ≤ α) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hc : 0 < c) (hT : 1 ≤ T) (hδ : 0 < δ) :
    (c * T) ^ (-α) * (C * (B / (δ * T)) * (δ * T / (c * T)) ^ 2) ≤
      (c ^ (-α) * C / c ^ 2) * δ * T ^ (-1 - u) * B := by
  have ht := zero_lt_one.trans_le hT
  rw [Real.mul_rpow hc.le ht.le, mul_div_mul_right _ _ ht.ne']
  calc
    _ ≤ c ^ (-α) * T ^ (-u) * (C * (B / (δ * T)) * (δ / c) ^ 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hT (neg_le_neg hu))
        (Real.rpow_nonneg hc.le _)) (by positivity)
    _ = _ := by
      rw [show -1 - u = -u - 1 by ring, Real.rpow_sub_one ht.ne']
      field_simp

variable (K) in
/-- Potential estimate with scale `ρ = δ * T`. We allow a bound growing as
`1 / ρ` on testing J against unit-scale characters. The Taylor remainder
contributes two powers of `δ`; overall decay `δ * T ^ (-1 - u)`. -/
lemma potential (S : System F) (m : ℕ) {c u : ℝ} (hc : 0 < c)
    (hu : ∀ i, u ≤ (S.pair i).alpha) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (J : C(K, ℂ) →L[ℂ] ℂ) (y : C(K, F)), (∀ k, ‖y k‖ ≤ 1) → J 1 = 0 →
      ∀ (B T δ ε : ℝ), 0 ≤ B → 1 ≤ T → δ ∈ Ioc 0 (c / 2) → ε ∈ Ioc 0 (c / 2) →
        let ρ := δ * T
        (∀ e, ‖J (wave y e)‖ ≤ (1 + ‖e‖) ^ m * (B / ρ)) →
        ∀ x, (∀ i, ‖(S.pair i).Q x‖ ≤ c * T → ∀ e, J (wave y ((S.pair i).adj e)) = 0) →
        ∃ g : C(K, ℂ), (∀ k, g k = S.regPot ε (x + ρ • y k)) ∧
          ‖J (g - ρ • coord y (S.force x))‖ ≤ C * δ * T ^ (-1 - u) * B := by
  choose C hC hb using fun i => pair_bound K (S.pair i) m
  refine ⟨∑ i, c ^ (-(S.pair i).alpha) * C i / c ^ 2, Finset.sum_nonneg fun i _ =>
    div_nonneg (mul_nonneg (Real.rpow_nonneg hc.le _) (hC i)) (sq_nonneg _), ?_⟩
  intro J y hy hJ B T δ ε hB hT hδ hε ρ hw x hz
  have ht := zero_lt_one.trans_le hT
  have hρ := mul_pos hδ.1 ht
  have hρ' : ρ ≤ c * T / 2 :=
    (mul_le_mul_of_nonneg_right hδ.2 ht.le).trans (div_mul_eq_mul_div ..).le
  have hε' := hε.2.trans (div_le_div_of_nonneg_right (le_mul_of_one_le_right hc.le hT) zero_le_two)
  choose g hg bound using fun i => hb i J y hy hJ _ (div_nonneg hB hρ.le) hw x ρ ε
    _ (mul_pos hc ht) ⟨hρ, hρ'⟩ ⟨hε.1, hε'⟩ (hz i)
  refine ⟨∑ i, g i, fun k => ?_, ?_⟩
  · rw [ContinuousMap.sum_apply, System.regPot, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => hg i k
  rw [System.force, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, map_sum,
    Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  exact (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ =>
    (bound i).trans (decay (hu i) (hC i) hB hc hT hδ.1))

end Commutator

open Packet Transport

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace K] [CompactSpace K]

namespace Commutator

/-! ## Commutator at fixed center -/

def form (b : E → ℝ) (u v : Wave E) : ℂ :=
  ⟪mult (fun p => b p) u, v⟫_ℂ

variable {b d : E → ℝ}

lemma complex_mem (hb : MemLp b ⊤) : MemLp (fun p => (b p : ℂ)) ⊤ := hb.ofReal

lemma form_eq (hb : MemLp b ⊤) (u v : Wave E) :
    form b u v = (∫ p, (b p : ℂ) * ⟪u p, v p⟫_ℂ) ∧
      Integrable (fun p => (b p : ℂ) * ⟪u p, v p⟫_ℂ) := by
  let z := mult (fun p => (b p : ℂ)) u
  have he : (fun p => ⟪z p, v p⟫_ℂ) =ᵐ[volume] (fun p => (b p : ℂ) * ⟪u p, v p⟫_ℂ) := by
    filter_upwards [mult_ae (complex_mem hb) u] with p hp
    change z p = _ at hp
    rw [hp, ← smul_eq_mul, inner_smul_left, Complex.conj_ofReal]
  exact ⟨(L2.inner_def z v).trans (integral_congr_ae he), (L2.integrable_inner z v).congr he⟩

lemma form_scale (hb : MemLp b ⊤) (u v : Wave E) (r : ℝ) :
    form (fun p => r * b p) u v = r • form b u v := by
  rw [(form_eq (hb.const_mul r) u v).1, (form_eq hb u v).1,
    Complex.real_smul, ← integral_const_mul]
  simp only [Complex.ofReal_mul, mul_assoc]

def diff (b : E → ℝ) (a : E) (p : E) := b p - b (p - a)

lemma diff_mem (hb : MemLp b ⊤) (a : E) : MemLp (diff b a) ⊤ :=
  hb.sub (hb.comp_measurePreserving (measurePreserving_sub_right volume a))

lemma form_shift (hb : MemLp b ⊤) (u : Wave E) (a : E) :
    form b u (translate a u) - form b (translate (-a) u) u =
      form (diff b a) u (translate a u) := by
  have hm : MemLp (fun p => b (p - a)) ⊤ :=
    hb.comp_measurePreserving (measurePreserving_sub_right volume a)
  unfold form
  rw [← (translate a).inner_map_map
    (mult (fun p => b p) (translate (-a) u)) u, ← inner_sub_left]
  have he : translate a (mult (fun p => b p) (translate (-a) u)) =
      mult (fun p => b (p - a)) u := by
    apply Lp.ext
    have hu : mult (fun p => b p) (translate (-a) u) =ᵐ[volume]
        fun p => (b p : ℂ) * u (p - -a) :=
      (mult_ae (complex_mem hb) _).trans (.mul .rfl (translate_ae _ u))
    refine (translate_rep a _ hu).trans (EventuallyEq.trans ?_ (mult_ae (complex_mem hm) u).symm)
    filter_upwards with p
    rw [sub_neg_eq_add, sub_add_cancel]
  rw [he, ← mult_sub (complex_mem hb) (complex_mem hm)]
  simp only [diff, Complex.ofReal_sub]

/-- The commutator functional. -/
def current (b : E → ℝ) (H : C(K, ℂ) →L[ℂ] Wave E) : C(K, ℂ) →L[ℂ] ℂ where
  toFun f := I * (form b (H 1) (H f) - form b (H (star f)) (H 1))
  map_add' f g := by
    unfold form
    rw [map_add, inner_add_right, star_add, map_add, map_add, inner_add_left,
      add_sub_add_comm, mul_add]
  map_smul' r f := by
    unfold form
    rw [map_smul, inner_smul_right, star_smul, map_smul, map_smul, inner_smul_left,
      starRingEnd_apply, star_star, ← mul_sub, mul_left_comm I]
    rfl
  cont :=
    continuous_const.mul ((continuous_const.inner H.continuous).sub
      ((((mult _).continuous.comp H.continuous).comp continuous_star).inner continuous_const))

lemma current_one (b : E → ℝ) (H : C(K, ℂ) →L[ℂ] Wave E) : current b H 1 = 0 := by
  change I * (_ - form b (H (star 1)) _) = _
  rw [star_one, sub_self, mul_zero]

def Shifts (H : C(K, ℂ) →L[ℂ] Wave E) (y : C(K, E)) (η : ℝ) : Prop :=
  ∀ e, H (wave y e) = translate (η • e) (H 1)

variable {H : C(K, ℂ) →L[ℂ] Wave E} {y : C(K, E)} {η : ℝ}

lemma current_wave (hb : MemLp b ⊤) (h : Shifts H y η) (e) :
    current b H (wave y e) = I * form (diff b (η • e)) (H 1) (H (wave y e)) := by
  have he : star (wave y e) = wave y (-e) := ContinuousMap.ext fun k => by
    change conj (Complex.exp (⟪e, y k⟫_ℝ * I)) = Complex.exp (⟪-e, y k⟫_ℝ * I)
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
      inner_neg_left, Complex.ofReal_neg, neg_mul, mul_neg]
  change I * (_ - form b (H (star _)) _) = _
  rw [he, h, h, smul_neg, form_shift hb]

/-- Derivative in direction a. -/
def slope (b : E → ℝ) (a : E) (d : E → ℝ) : Prop :=
  ∀ p (t : ℝ), HasDerivAt (fun t => diff b (t • a) p) (d (p - t • a)) t

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma slope.bound {a : E} (hs : slope b a d) {D : ℝ} (hD : ∀ p, ‖d p‖ ≤ D)
    (t : ℝ) (p : E) : ‖diff b (t • a) p‖ ≤ D * ‖t‖ := by
  have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hs p t).hasDerivWithinAt) (fun _ _ => hD _) (mem_univ 0) (mem_univ t)
  simpa only [diff, zero_smul, sub_zero, sub_self] using h

lemma slope.limit {a : E} (hs : slope b a d) (hb : MemLp b ⊤) (hd : MemLp d ⊤)
    {D : ℝ} (hD : ∀ p, ‖d p‖ ≤ D) (u : Wave E) :
    Tendsto (fun t : ℝ => mult (fun p => Complex.ofReal (t⁻¹ * diff b (t • a) p)) u)
      (𝓝[≠] 0) (𝓝 (mult (fun p => d p) u)) := by
  refine tendsto_mult (complex_mem hd)
    (.of_forall fun t => complex_mem ((diff_mem hb _).const_mul t⁻¹)) (C := D) ?_ ?_ u
  · filter_upwards [self_mem_nhdsWithin] with t ht
    filter_upwards with p
    rw [Complex.norm_real, norm_mul, norm_inv]
    exact (inv_mul_le_iff₀ (norm_pos_iff.mpr ht)).mpr ((hs.bound hD t p).trans (mul_comm ..).le)
  · filter_upwards with p
    apply Complex.continuous_ofReal.continuousAt.tendsto.comp
    simpa only [zero_add, diff, zero_smul, sub_zero, sub_self, smul_eq_mul] using
      hasDerivAt_iff_tendsto_slope_zero.mp (hs p 0)

/-- Differentiate the shift formula at the zero frequency. -/
lemma current_coord (hb : MemLp b ⊤) (h : Shifts H y η) (e : E)
    (hs : slope b (η • e) d) (hd : MemLp d ⊤)
    {D : ℝ} (hD : ∀ p, ‖d p‖ ≤ D) :
    current b H (coord y e) = form d (H 1) (H 1) := by
  have hw := wave_deriv y e
  have hw0 : wave y ((0 : ℝ) • e) = 1 := ContinuousMap.ext fun k => by
    change Complex.exp (⟪(0 : ℝ) • e, y k⟫_ℝ * I) = 1
    rw [zero_smul, inner_zero_left, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  have hH : Tendsto (fun t : ℝ => H (wave y (t • e))) (𝓝[≠] 0) (𝓝 (H 1)) := by
    rw [← hw0]
    exact (H.continuous.continuousAt.tendsto.comp hw.continuousAt).mono_left nhdsWithin_le_nhds
  have h₁ := ((current b H).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hw
  change HasDerivAt (fun t : ℝ => current b H (wave y (t • e)))
    (current b H (I • _)) 0 at h₁
  rw [map_smul, smul_eq_mul] at h₁
  refine mul_left_cancel₀ Complex.I_ne_zero (h₁.unique ?_)
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine (((hs.limit hb hd hD _).inner hH).const_mul I).congr (fun t => ?_)
  rw [hw0, current_one, sub_zero, zero_add, current_wave hb h, smul_comm η,
    ← mul_smul_comm, ← form_scale (diff_mem hb _)]
  rfl

lemma current_bound (hb : MemLp b ⊤) (h : Shifts H y η)
    (w : E → ℝ) (hw : MemLp w ⊤) (e : E) {L : ℝ}
    (hp : ∀ p, ‖diff b (η • e) p‖ ≤ L * w p)
    (hm : ∀ p, ‖diff b (η • -e) p‖ ≤ L * w p) :
    ‖current b H (wave y e)‖ ≤ L * ∫ p, w p * ‖H 1 p‖ ^ 2 := by
  rw [current_wave hb h, h, norm_mul, Complex.norm_I, one_mul,
    (form_eq (diff_mem hb _) ..).1]
  let a := η • e
  let v (p : E) := w p * ‖H 1 p‖ ^ 2
  have hv : Integrable v :=
    hw.integrable_mul (memLp_one_iff_integrable.mpr (Lp.memLp (H 1)).norm.integrable_sq)
  have hv' : Integrable (fun p => v (p - a)) := hv.comp_sub_right a
  have hi : Integrable (fun p => L / 2 * (v p + v (p - a))) :=
    (hv.add hv').const_mul _
  refine (norm_integral_le_of_norm_le hi ?_).trans ?_
  swap
  · rw [integral_const_mul, integral_add hv hv', integral_sub_right_eq_self,
      ← two_mul, ← mul_assoc, div_mul_cancel₀ _ two_ne_zero]
  filter_upwards [translate_ae a (H 1)] with p hpa
  have he : ‖diff b a p‖ ≤ L * w (p - a) := by
    have he := hm (p - a)
    rw [diff, smul_neg, sub_neg_eq_add, sub_add_cancel, norm_sub_rev] at he
    exact he
  rw [norm_mul, Complex.norm_real, hpa, div_mul_eq_mul_div]
  apply (le_div_iff₀ zero_lt_two).mpr
  rw [mul_assoc, mul_comm _ 2, mul_add L]
  apply (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (norm_inner_le_norm ..) zero_le_two).trans
      ((mul_assoc ..).symm.le.trans (two_mul_le_add_sq ..))) (norm_nonneg _)).trans
  dsimp only [v]
  rw [mul_add, ← mul_assoc L, ← mul_assoc L]
  exact add_le_add (mul_le_mul_of_nonneg_right (hp _) (sq_nonneg _))
    (mul_le_mul_of_nonneg_right he (sq_nonneg _))

lemma real_error (b d : ℝ) (u v : ℂ) :
    (I * (b * ⟪u, v⟫_ℂ - b * ⟪v, u⟫_ℂ) - d * ⟪u, u⟫_ℂ).re =
      b * (2 * (⟪u, I * v⟫_ℂ).re) - d * ‖u‖ ^ 2 := by
  rw [← inner_conj_symm v u, ← smul_eq_mul I v, inner_smul_right,
    Complex.sub_re, Complex.re_ofReal_mul,
    show (⟪u, u⟫_ℂ).re = _ from real_inner_self_eq_norm_sq u,
    ← mul_sub, mul_left_comm I,
    Complex.re_ofReal_mul]
  simp only [Complex.I_mul_re, Complex.sub_im, Complex.conj_im, sub_neg_eq_add, two_mul, neg_add]

lemma current_error (hb : MemLp b ⊤) (hd : MemLp d ⊤) {g q : C(K, ℂ)}
    (hg : star g = g) (hq : current b H q = form d (H 1) (H 1)) :
    (current b H (g - q)).re = ∫ p,
      (b p * (2 * (⟪H 1 p, I * H g p⟫_ℂ).re) - d p * ‖H 1 p‖ ^ 2) := by
  obtain ⟨e1, i1⟩ := form_eq hb (H 1) (H g)
  obtain ⟨e2, i2⟩ := form_eq hb (H g) (H 1)
  obtain ⟨e3, i3⟩ := form_eq hd (H 1) (H 1)
  rw [map_sub, hq]
  change (I * (form b _ _ - form b (H (star g)) _) - _).re = _
  rw [hg, e1, e2, e3, ← integral_sub i1 i2, ← integral_const_mul,
    ← integral_sub ((i1.sub' i2).const_mul _) i3]
  refine (integral_re (((i1.sub' i2).const_mul _).sub i3)).symm.trans ?_
  exact integral_congr_ae (.of_forall fun p => real_error ..)

/-! ## The amplitude map with multipliers inserted -/

lemma packet_ball (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X) (y : C(X, E)),
      (∀ k, ‖y k‖ ≤ 1) ∧ ∀ ρ : ℝ, 0 < ρ →
        ∃ R : C(E, X), ∀ r, ‖r‖ ≤ ρ → ρ • y (R r) = r := by
  let s := Metric.closedBall (0 : E) 1
  have hm (r : E) : r ∈ s ↔ ‖r‖ ≤ 1 := by unfold s; rw [Metric.mem_closedBall, dist_zero_right]
  refine ⟨s, inferInstance, isCompact_iff_compactSpace.mp (isCompact_closedBall _ _),
    ⟨_, continuous_subtype_val⟩, fun k => (hm _).mp k.property, fun ρ hρ => ?_⟩
  have hd (r : E) : 0 < max ρ ‖r‖ := hρ.trans_le (le_max_left ..)
  let π (r : E) := (max ρ ‖r‖)⁻¹ • r
  have hc : Continuous π :=
    ((continuous_const.max continuous_norm).inv₀ (fun r => (hd r).ne')).smul continuous_id
  have hp (r) : π r ∈ s := by
    unfold π
    rw [hm, norm_smul_of_nonneg (inv_nonneg.mpr (hd r).le), inv_mul_le_iff₀ (hd r), mul_one]
    exact le_max_right ..
  refine ⟨⟨_, hc.subtype_mk hp⟩, fun r hr => ?_⟩
  show ρ • (max ρ ‖r‖)⁻¹ • r = _
  rw [max_eq_left hr, smul_inv_smul₀ hρ.ne']

lemma lift (u : Wave E) (R : C(E, K)) :
    ∃ L : C(K, ℂ) →L[ℂ] Wave E, ∀ g, ∀ᵐ r ∂volume, L g r = g (R r) * u r := by
  let f (g : C(K, ℂ)) (r : E) := g (R r)
  have le (g : C(K, ℂ)) : ∀ᵐ r ∂volume, ‖f g r‖ ≤ ‖g‖ :=
    .of_forall fun _ => g.norm_coe_le_norm _
  have mem (g) : MemLp (f g) ⊤ :=
    memLp_top_of_bound (g.continuous.comp R.continuous).aestronglyMeasurable ‖g‖ (le g)
  let L : C(K, ℂ) →ₗ[ℂ] Wave E :=
    { toFun := fun g => mult (f g) u
      map_add' := fun g v => mult_add (mem g) (mem v) u
      map_smul' := fun c g =>
        (mult_mul (memLp_top_const c) (mem g) u).trans (mult_const c _) }
  exact ⟨L.mkContinuous ‖u‖ (fun g =>
    (norm_mult_apply_le (mem g) (le g) u).trans (mul_comm ..).le),
    fun g => mult_ae (mem g) u⟩

variable {h ρ : ℝ}

lemma family_from_wave (hh : 0 < h) (hρ : 0 < ρ) (u : Wave E)
    (R : C(E, K)) (hs : ∀ᵐ r ∂volume, ρ • y (R r) = r ∨ u r = 0) :
    ∃ H : C(K, ℂ) →L[ℂ] Wave E, Shifts H y (h / ρ) ∧ H 1 = fourierH h u ∧
      ∀ g, ∃ v : Wave E, H g = fourierH h v ∧ ∀ᵐ r ∂volume, v r = g (R r) * u r := by
  obtain ⟨L, hL⟩ := lift u R
  have l1 : L 1 = u := Lp.ext ((hL 1).mono fun _ he => he.trans (one_mul _))
  let H := (fourierH h).toLinearIsometry.toContinuousLinearMap.comp L
  have h1 : H 1 = fourierH h u := congrArg _ l1
  refine ⟨H, fun e => ?_, h1, fun g => ⟨L g, rfl, hL g⟩⟩
  rw [h1, ← fourierH_modulate hh]
  refine congrArg (fourierH h) (Lp.ext ?_)
  filter_upwards [hL (wave y e), modulate_ae h ((h / ρ) • e) u, hs] with r hl hm hs
  change L (wave y e) r = _
  rw [hl, hm]
  rcases hs with hs | hs
  · have he : ⟪(h / ρ) • e, r⟫_ℝ / h = ⟪e, y (R r)⟫_ℝ := by
      calc
        _ = ⟪(h / ρ) • e, ρ • y (R r)⟫_ℝ / h := by rw [hs]
        _ = _ := by
          rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
            div_mul_cancel₀ _ hρ.ne', mul_div_cancel_left₀ _ hh.ne']
    rw [cisH, he]
    rfl
  · rw [hs, mul_zero, mul_zero]

lemma for_packet (R : C(E, K)) (hh : 0 < h) (hρ : 0 < ρ)
    (hR : ∀ r, ‖r‖ ≤ ρ → ρ • y (R r) = r)
    (w : Wave E) (hw : ∃ A, ∀ᵐ y ∂volume, ‖w y‖ ≤ A)
    (hs : ∀ᵐ y ∂volume, ρ < ‖y‖ → w y = 0)
    (v Vv : Wave E) (V : E → ℝ) (hV : ∀ᵐ y ∂volume, Vv y = (V y : ℂ) * v y) (x : E) :
    ∃ H, Shifts H y (h / ρ) ∧
      H 1 =ᵐ[volume] (fun p => amp h w v (x, p)) ∧
      ∀ g : C(K, ℂ), (∀ k, g k = V (x + ρ • y k)) →
        H g =ᵐ[volume] (fun p => amp h w Vv (x, p)) := by
  let f (u : Wave E) (r) := conj (w r) * u (x + r)
  have mp := measurePreserving_add_left volume x
  have hw' : MemLp (fun r => conj (w r)) 2 := (Lp.memLp w).star
  have mv (u : Wave E) : MemLp (fun r => u (x + r)) 2 :=
    (Lp.memLp u).comp_measurePreserving mp
  have int (u) : Integrable (f u) := hw'.integrable_mul (mv u)
  have ft (u z : Wave E) (hu : z =ᵐ[volume] f u) :
      fourierH h z =ᵐ[volume] fun p => amp h w u (x, p) :=
    (fourierH_rep hh _ hu (int u)).trans (.of_forall fun p => (amp_eq_shift h w u x p).symm)
  have m2 : MemLp (f v) 2 := by
    obtain ⟨A, hA⟩ := hw
    refine (mv v).of_le_mul (c := A) (int v).1 ?_
    filter_upwards [hA] with r hr
    unfold f
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_right hr (norm_nonneg _)
  let u := m2.toLp (f v)
  have hu : u =ᵐ[volume] f v := m2.coeFn_toLp
  have hs' : ∀ᵐ r ∂volume, ρ • y (R r) = r ∨ u r = 0 := by
    filter_upwards [hs, hu] with r hs hu
    exact (le_or_gt ..).imp (hR r) fun h => by
      rw [hu]
      unfold f
      rw [hs h, map_zero, zero_mul]
  obtain ⟨H, hH, h1, hg⟩ := family_from_wave hh hρ u R hs'
  refine ⟨H, hH, h1.symm ▸ ft v u hu, fun g eq => ?_⟩
  obtain ⟨z, hz, hz'⟩ := hg g
  rw [hz]
  apply ft
  filter_upwards [hz', hs', mp.quasiMeasurePreserving.ae hV, hu] with r hr hs hV hu
  dsimp only [f] at hu ⊢
  rw [hr, eq, hV, mul_left_comm (conj _), ← hu]
  rcases hs with hs | hs
  · rw [hs]
  · rw [hs, mul_zero, mul_zero]

/-! ## Estimates for slices of a test -/

variable {q : ℝ × E × E → ℝ} {S : System E}

def cut (q : ℝ × E × E → ℝ) (h t : ℝ) (x p : E) :=
  q (t, x, p) / h

def grad (q : ℝ × E × E → ℝ) (t : ℝ) (x e p : E) :=
  fderiv ℝ q (t, x, p) (0, 0, e)

lemma test_mem (hq : IsTest S q) (t : ℝ) (x : E) :
    MemLp (fun p => q (t, x, p)) ⊤ :=
  memLp_top_of_bound (hq.smooth.continuous.comp
    (continuous_const.prodMk (continuous_const.prodMk continuous_id))).aestronglyMeasurable
    1 (.of_forall fun _ => (Real.norm_of_nonneg (hq.range _).1).le.trans (hq.range _).2)

lemma cut_mem (hq : IsTest S q) (h t : ℝ) (x : E) : MemLp (cut q h t x) ⊤ :=
  (test_mem hq t x).mul_const h⁻¹

lemma grad_mem (hq : IsTest S q) (t : ℝ) (x e : E) : MemLp (grad q t x e) ⊤ := by
  obtain ⟨D, hD⟩ := hq.bound
  have hc := hq.smooth.continuous_fderiv one_ne_zero
  exact memLp_top_of_bound ((hc.comp (continuous_const.prodMk
    (continuous_const.prodMk continuous_id))).clm_apply continuous_const).aestronglyMeasurable
    (D * ‖e‖) (.of_forall fun _ => hD ..)

omit [MeasurableSpace E] [BorelSpace E] in
lemma cut_slope (hq : IsTest S q) (hh : 0 < h) (t : ℝ) (x e : E) :
    slope (cut q h t x) (h • e) (grad q t x e) := by
  intro p r
  have hd : HasDerivAt (fun r : ℝ => (t, x, p - r • h • e)) (- (h • (0, 0, e))) r := by
    simpa only [Prod.smul_mk, Prod.mk_sub_mk, smul_zero, sub_zero, one_smul] using
      ((hasDerivAt_id' r).smul_const (h • (0, 0, e))).const_sub (t, x, p)
  have hd' := ((hq.smooth.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt r hd)
  have hd'' := (hd'.div_const h).const_sub (q (t, x, p) / h)
  rw [map_neg, map_smul, smul_eq_mul, neg_div, neg_neg,
    mul_div_cancel_left₀ _ hh.ne'] at hd''
  exact hd''

omit [MeasurableSpace E] [BorelSpace E] in
lemma cut_slope' (hq : IsTest S q) (hh : 0 < h) (t : ℝ) (x e : E) :
    slope (cut q h t x) ((h / ρ) • e) (grad q t x (ρ⁻¹ • e)) := by
  rw [div_eq_mul_inv, mul_smul]
  exact cut_slope hq hh _ _ _

lemma linear_term (hq : IsTest S q) (hh : 0 < h) (hρ : 0 < ρ) (t : ℝ) (x e : E)
    (hs : Shifts H y (h / ρ)) :
    current (cut q h t x) H (ρ • coord y e) =
      form (grad q t x e) (H 1) (H 1) := by
  obtain ⟨D, hD⟩ := hq.bound
  rw [← map_smul]
  refine current_coord (cut_mem hq ..) hs _ ?_ (grad_mem hq ..) (fun p => hD t x p e)
  rw [smul_smul, div_mul_cancel₀ _ hρ.ne']
  exact cut_slope hq hh _ _ _

lemma current_zero (hq : IsTest S q) (hh : 0 < h) (t : ℝ) (x e : E)
    (hs : Shifts H y (h / ρ)) (hz : ∀ p, grad q t x (ρ⁻¹ • e) p = 0) :
    current (cut q h t x) H (wave y e) = 0 := by
  have hc := cut_mem hq h t x
  rw [current_wave hc hs, (form_eq (diff_mem hc _) ..).1]
  have h0 (p) : diff (cut q h t x) ((h / ρ) • e) p = 0 := by
    have hb := (cut_slope' (ρ := ρ) hq hh t x e).bound (D := 0)
      (fun _ => by rw [hz, norm_zero]) 1 p
    rw [one_smul, zero_mul, norm_le_zero_iff] at hb
    exact hb
  simp only [h0, Complex.ofReal_zero, zero_mul, integral_zero, mul_zero]

lemma power_cost {u v δ L r : ℝ} (hh : 0 < h) (hδ : δ ∈ Ioc 0 1)
    (hu : δ ≤ 1 - (1 - δ) * u) (hv : δ ≤ 1 - (1 - δ) * v)
    (hL : 0 ≤ L) (hr : 0 ≤ r) (small : L * h ≤ δ)
    (hinc : ‖u / h - v / h‖ ≤ L * r) (k : ℕ) :
    let a := 1 - (1 - δ) * u
    let b := 1 - (1 - δ) * v
    ‖a ^ (k + 1) / h - b ^ (k + 1) / h‖ ≤
      (1 + r) ^ (k + 1) * (L * (k+1 : ℕ)) * a ^ k := by
  intro a b
  have ha : 0 ≤ a := hδ.1.le.trans hu
  have hb : 0 ≤ b := hδ.1.le.trans hv
  rw [← sub_div, norm_div, Real.norm_of_nonneg hh.le] at hinc ⊢
  have hd : |a - b| ≤ |u - v| := by
    unfold a b
    rw [sub_sub_sub_cancel_left, ← mul_sub, abs_mul, abs_sub_comm v,
      abs_of_nonneg (sub_nonneg.mpr hδ.2)]
    exact mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ hδ.1.le)
  have hmax : max |a| |b| ≤ (1 + r) * a := by
    rw [abs_of_nonneg ha, abs_of_nonneg hb, add_mul, one_mul]
    refine max_le (le_add_of_nonneg_right (mul_nonneg hr ha)) (sub_le_iff_le_add'.mp ?_)
    apply ((le_abs_self _).trans (((abs_sub_comm ..).le.trans hd).trans
      ((div_le_iff₀ hh).mp hinc))).trans
    rw [mul_comm L, mul_assoc]
    exact mul_le_mul_of_nonneg_left (small.trans hu) hr
  have hi : |a - b| / h ≤ L * (1 + r) :=
    ((div_le_div_of_nonneg_right hd hh.le).trans hinc).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hL)
  apply (div_le_div_of_nonneg_right (abs_pow_sub_pow_le ..) hh.le).trans
  rw [Nat.add_sub_cancel, ← div_mul_eq_mul_div, ← div_mul_eq_mul_div]
  apply (mul_le_mul (mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg _))
    (pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _)) hmax k)
    (pow_nonneg (le_max_of_le_left (abs_nonneg _)) _) (by positivity)).trans
  rw [mul_pow, pow_succ]
  exact le_of_eq (by ac_rfl)

def weighted (w : E → ℝ) (A : E → ℂ) : ℝ :=
  ∫ p, w p * ‖A p‖ ^ 2

lemma polynomial (hq : IsTest S q) {D : ℝ} (hD : 0 ≤ D)
    (hb : ∀ t x e p, ‖grad q t x e p‖ ≤ D * ‖e‖)
    (hh : 0 < h) (hd : delta h ∈ Ioc 0 1) (hρ : 0 < ρ)
    (small : D / ρ * h ≤ delta h)
    (hs : Shifts H y (h / ρ)) (k : ℕ) (t : ℝ) (x e : E) :
    ‖current (cut (penalty q (k + 1) h) h t x) H (wave y e)‖ ≤
      (1 + ‖e‖) ^ (k + 1) * ((D * (k + 1 : ℕ)) *
        weighted (fun p => penalty q k h (t, x, p)) (H 1) / ρ) := by
  let f := cut (penalty q (k + 1) h) h t x
  let w := fun p => penalty q k h (t, x, p)
  have hi (e p : E) : ‖diff f ((h / ρ) • e) p‖ ≤
      (1 + ‖e‖) ^ (k + 1) * (D / ρ * (k + 1 : ℕ)) * w p := by
    refine power_cost hh hd (slack_range hq hd _).1 (slack_range hq hd _).1
      (by positivity) (norm_nonneg _) small ?_ k
    have e₁ := (cut_slope' (ρ := ρ) hq hh t x e).bound (hb t x _) 1 p
    rw [one_smul, norm_one, mul_one, norm_smul_of_nonneg (inv_nonneg.mpr hρ.le),
      ← mul_assoc, ← div_eq_mul_inv] at e₁
    exact e₁
  rw [← div_mul_eq_mul_div, ← div_mul_eq_mul_div, ← mul_assoc]
  refine current_bound (cut_mem (penalty_test hq hd _) ..) hs w
    (test_mem (penalty_test hq hd _) ..) e (hi e) ?_
  simpa only [norm_neg] using hi (-e)

lemma small_bound {D T : ℝ} (hh : 0 < h) (hT : 1 ≤ T) (hD : 0 ≤ D)
    (hs : delta h ≤ 1 / (D + 1)) :
    D / (delta h * T) * h ≤ delta h := by
  have ht := zero_lt_one.trans_le hT
  have hd := delta_pos hh
  have hd' : delta h * D ≤ T :=
    ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hd.le).trans
      ((le_div_iff₀ (by positivity : 0 < D + 1)).mp hs)).trans hT
  rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos hd ht)]
  calc
    _ = D * delta h ^ 3 := by rw [delta_cube hh]
    _ = delta h * (delta h * (delta h * D)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd' hd.le) hd.le

lemma as_integral (hq : IsTest S q) (hh : 0 < h) (hρ : 0 < ρ)
    (hs : Shifts H y (h / ρ)) (t : ℝ) (x e : E)
    {g : C(K, ℂ)} (hg : star g = g)
    {A B : E → ℂ} (hA : H 1 =ᵐ[volume] A) (hB : H g =ᵐ[volume] B) :
    (∫ p, (q (t, x, p) * (2 / h * (⟪A p, I * B p⟫_ℂ).re) -
        grad q t x e p * ‖A p‖ ^ 2)) =
      (current (cut q h t x) H (g - ρ • coord y e)).re := by
  rw [current_error (cut_mem hq ..) (grad_mem hq _ _ e) hg
    (linear_term hq hh hρ _ _ _ hs)]
  exact integral_congr_ae ((hA.and hB).mono fun p hp => by
    dsimp only
    rw [hp.1, hp.2, cut, div_mul_eq_mul_div, div_mul_eq_mul_div, ← mul_div_assoc])

omit [MeasurableSpace E] [BorelSpace E] in
lemma common_exponent (S : System E) :
    ∃ u ∈ Ioc (0 : ℝ) 1, ∀ i, u ≤ (S.pair i).alpha := by
  have h : ∀ᶠ u in 𝓝[>] (0 : ℝ), u ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT zero_lt_one
  exact (h.and (eventually_all.mpr fun i =>
    (eventually_le_nhds (S.pair i).alpha_pos).filter_mono nhdsWithin_le_nhds)).exists

end Commutator

open Commutator

/-- The potential term minus the classical force term is smaller than
the previous penalty times an integrable-in-time factor costing `h^(1/3)`.
Uniform in position (even on singular planes), after integration in momentum.
We state this for the clipped potential as used in the proof; constants are
independent of clipping. -/
public theorem commutatorEstimate (S : System E) (b) (hb : IsTest S b) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ u ∈ Ioc (0 : ℝ) 1,
      ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ∀ t : ℝ, 0 ≤ t →
          ∀ w : Wave E,
            (∃ A, ∀ᵐ y ∂volume, ‖w y‖ ≤ A) →
            (∀ᵐ y ∂volume, delta h * (1 + t) < ‖y‖ → w y = 0) →
          ∀ v Vv : Wave E, (∀ᵐ y ∂volume, Vv y = (S.regPot ε y : ℂ) * v y) →
          ∀ x : E,
            let q := penalty b (k + 1) h
            |∫ p, (q (t, x, p) *
                (2 / h * (⟪amp h w v (x, p), Complex.I * amp h w Vv (x, p)⟫_ℂ).re) -
              fderiv ℝ q (t, x, p) (0, 0, S.force x) * ‖amp h w v (x, p)‖ ^ 2)| ≤
            C * delta h * (1 + t) ^ (-1 - u) *
              ∫ p, penalty b k h (t, x, p) * ‖amp h w v (x, p)‖ ^ 2 := by
  obtain ⟨X, _, _, y, hy, proj⟩ := packet_ball E
  obtain ⟨c, hc, tangent⟩ := hb.tangent
  obtain ⟨D, hD, bound⟩ :
      ∃ D : ℝ, 0 ≤ D ∧ ∀ t x e p, ‖grad b t x e p‖ ≤ D * ‖e‖ := by
    obtain ⟨M, hM⟩ := hb.bound
    exact ⟨|M|, abs_nonneg _, fun _ _ _ _ =>
      (hM ..).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))⟩
  obtain ⟨u, hu, hu'⟩ := common_exponent S
  obtain ⟨C, hC, potential⟩ := potential X S (k + 1) hc hu'
  let L := D * (k + 1 : ℕ)
  have hL : 0 ≤ L := by unfold L; positivity
  refine ⟨C * L, mul_nonneg hC hL, u, hu, ?_⟩
  filter_upwards [self_mem_nhdsWithin, delta_small zero_lt_one, delta_small (half_pos hc),
    delta_small (show 0 < 1 / (D + 1) by positivity)] with h hh hd hd' hd''
  filter_upwards [Ioc_mem_nhdsGT (half_pos hc)] with ε hε
  intro t ht w hw hs v Vv hV x q
  let T := 1 + t
  have hT : 1 ≤ T := le_add_of_nonneg_right ht
  let ρ := delta h * T
  have hρ : 0 < ρ := mul_pos hd.1 (zero_lt_one.trans_le hT)

  -- Functional at this center
  obtain ⟨R, hR⟩ := proj ρ hρ
  obtain ⟨H, shifts, h1, rep⟩ := for_packet R hh hρ hR w hw hs v Vv _ hV x
  let J := current (cut q h t x) H
  let W := weighted (fun p => penalty b k h (t, x, p)) (H 1)
  have hW : 0 ≤ W := integral_nonneg fun p =>
    mul_nonneg (penalty_range hb hd _ _).1 (sq_nonneg _)
  have hq : IsTest S q := penalty_test hb hd _

  -- Invoke the smooth multiplier argument. The normal modes vanish exactly.
  have vanish (i) (hx : ‖(S.pair i).Q x‖ ≤ c * T) (e) :
      J (wave y ((S.pair i).adj e)) = 0 := by
    refine current_zero hq hh _ _ _ shifts fun p => ?_
    rw [grad, ← map_smul, penalty_grad hb, tangent t ht i x p hx,
      mul_zero, neg_zero, mul_zero]
  obtain ⟨g, hg, estimate⟩ := potential J y hy (current_one ..) (L * W) T _ ε
    (mul_nonneg hL hW) hT hd' hε
    (polynomial hb hD bound hh hd hρ (small_bound hh hT hD hd''.2) shifts k t x)
    x vanish

  -- Rewrite in terms of amplitudes.
  have hg' : star g = g := ContinuousMap.ext fun z => by
    change conj (g z) = _
    rw [hg, Complex.conj_ofReal]
  have eq : (∫ p, penalty b k h (t, x, p) * ‖amp h w v (x, p)‖ ^ 2) = W :=
    integral_congr_ae (h1.mono fun p hp => by dsimp only; rw [hp])
  erw [eq, as_integral hq hh hρ shifts t x (S.force x) hg' h1 (rep g hg)]
  refine ((Complex.abs_re_le_norm _).trans estimate).trans ?_
  rw [← mul_assoc, mul_right_comm _ _ L, mul_right_comm C]

end OAI.MathematicalPhysics.NewtonianGravity.Five
