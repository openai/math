module

public import OAI.MathematicalPhysics.NavierStokes.LerayHopf.Common
import OAI.Analysis.Calculus.JetBounds.Special
import OAI.Analysis.VectorCalculus.Solenoidal
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.InnerProductSpace.Adjoint


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Fourier.WeightedSobolev
open OAI.Analysis.HeatKernel OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.SobolevSolution

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace LerayHopf

open Set _root_.MeasureTheory Filter
open scoped RealInnerProductSpace ContDiff Topology
open scoped FastNormed FastVector FastLp FastSob

@[expose] public def tailMass (R : ℝ) (f : H0) : ℝ :=
  ∫ x in {x | R < ‖x‖}, ‖f x‖ ^ 2

open Gagliardo

namespace TailProof

/-- Square of the L⁴ norm. -/
def Q (v : H3) := Real.sqrt (∫ x, ‖v x‖ ^ 4)

theorem q_cost (B : ℝ) :
    ∃ K ≥ 0, ∀ {v : H3}, ContDiff ℝ ∞ v → HasCompactSupport v → ‖toH0 v‖ ≤ B →
      Q v ≤ K * (1 + gradSq (toH1 v)) := by
  obtain ⟨C, cpos, gn⟩ := Gagliardo.compact_GN
  refine ⟨1 + C * B ^ 2, by positivity, fun {v} hv hc hvB => ?_⟩
  rw [← dirichlet_h3]
  have d0 := dirichlet_nonneg v
  have l2 := pow_le_pow_left₀ (norm_nonneg _) hvB 2
  rw [mass, toH0_coe] at l2
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by positivity)
  calc
    Q v ^ 4 = (∫ x, ‖v x‖ ^ 4) ^ 2 := by
      rw [Q, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (by positivity)]
    _ ≤ C * (∫ x, ‖v x‖ ^ 2) * Dirichlet v ^ 3 := gn hv hc
    _ ≤ _ := by
      have big : 1 ≤ 1 + C * B ^ 2 := le_add_of_nonneg_right (by positivity)
      rw [pow_succ' _ 3]
      refine mul_le_mul ?_ (pow_le_pow_left₀ d0 ?_ 3) (pow_nonneg d0 _) (by positivity)
      · exact ((mul_le_mul_of_nonneg_left l2 cpos.le).trans (by simp)).trans
          (le_mul_of_one_le_right (zero_le_one.trans big) (le_add_of_nonneg_right d0))
      · exact (le_add_of_nonneg_left zero_le_one).trans
          (le_mul_of_one_le_left (add_nonneg zero_le_one d0) big)

/-! ## The pressure in L² -/

open SobolevSolution (pressure)

theorem p_reg (v : H3) : ContDiff ℝ 1 (pressure v) :=
  HartleySpace.contDiff (k := 1) (by decide) (pressure v)

theorem pressure_cost : ∃ K ≥ 0, ∀ M : Sobolev 3 (Mat 3 3),
    ‖(HartleySpace.pressure M).toL2‖ ≤ K * ‖M.toL2‖ := by
  -- The pressure map is continuous also at order zero (bounded multiplier).
  let P := HartleySpace.pressure (𝕜 := ℝ) (w := .polynomial 0)
  let H := hartley (E := Mat 3 3)
  refine ⟨‖P‖ * ‖H‖, mul_nonneg (norm_nonneg _) (norm_nonneg _), fun M => ?_⟩
  have h : Weight.polynomial 0 ≤ Weight.polynomial 3 := Weight.polynomial_mono (by decide)
  let N := HartleySpace.toWeight (.polynomial 0) M
  have bound := P.le_opNorm N
  -- H⁰(Mat) norm to L²: not Hilbert, but still equivalent.
  have e : ‖N‖ ≤ ‖H‖ * ‖N.toL2‖ := by
    simpa only [H, HartleySpace.hartley_toL2, ← HartleySpace.coeff_H0,
      HartleySpace.norm_coeff] using H.le_opNorm N.toL2
  have z := (toL2_norm (P N)).le.trans (bound.trans (mul_le_mul_of_nonneg_left e (norm_nonneg _)))
  simpa only [N, P, HartleySpace.pressure_toWeight h, HartleySpace.toL2_toWeight h, mul_assoc] using z

public theorem pressure_bound : ∃ K ≥ 0, ∀ v : H3,
    Real.sqrt (∫ x, ‖pressure v x‖ ^ 2) ≤ K * Real.sqrt (∫ x, ‖v x‖ ^ 4) := by
  obtain ⟨K, hK, hk⟩ := pressure_cost
  refine ⟨K, hK, fun v => ?_⟩
  have e : ‖(HartleySpace.outer v v).toL2‖ ^ 2 = ∫ x, ‖v x‖ ^ 4 := by
    simp only [HartleySpace.norm_toL2_sq, HartleySpace.outer_apply (by decide) v v,
      norm_outer, ← sq (M := ℝ), show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
  simp only [← HartleySpace.norm_toL2_sq, ← e, Real.sqrt_sq (norm_nonneg _)]
  exact hk _

/-! ## Encoding cutoff energy by an operator -/

/-- `A` realizes localization by squared cutoff. We package it as a continuous linear
map, convenient for passing to the limit here and differentiating later on. -/
def Tests (A : H0 →L[ℝ] H0) (χ : R3 → ℝ) : Prop :=
  ∀ u v : H0, ⟪A u, v⟫ = ∫ x, dot (χ x ^ 2 • u x) (v x)

theorem compress {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (L : E →L[ℝ] F) (M : F →L[ℝ] F) :
    ∃ A : E →L[ℝ] E, ∀ u v, ⟪A u, v⟫ = ⟪M (L u), L v⟫ :=
  ⟨L.adjoint ∘L M ∘L L, fun _ _ => L.adjoint_inner_left ..⟩

theorem tests_exists {χ : R3 → ℝ} (m : MemLp (fun x => χ x ^ 2) ⊤ volume) :
    ∃ A, Tests A χ := by
  let k := m.toLp _
  let B : ℝ →L[ℝ] R3 →L[ℝ] R3 := .lsmul ℝ ℝ
  -- Multiply on L² and pull back.
  let M : SpatialL2 R3 →L[ℝ] SpatialL2 R3 := B.holderL volume ⊤ 2 2 k
  obtain ⟨A, hA⟩ := compress (HartleySpace.toL2 (w := .polynomial 0)) M
  refine ⟨A, fun u v => ?_⟩
  rw [hA, L2.inner_def]
  have h : M u.toL2 =ᵐ[volume] fun x => k x • u.toL2 x :=
    B.coeFn_holder k u.toL2
  apply integral_congr_ae
  have mk : k =ᵐ[volume] fun x => χ x ^ 2 := m.coeFn_toLp
  filter_upwards [h, mk, u.toL2_ae, v.toL2_ae] with x hx hk hu hv
  simp only [hx, hk, hu, hv, dot_eq_inner]

variable {A : H0 →L[ℝ] H0} {χ : R3 → ℝ}

theorem Tests.swap (h : Tests A χ) (u v : H0) :
    ⟪A u, v⟫ = ⟪A v, u⟫ := by
  rw [h u v, h v u]
  simp_rw [dot_smul_left, dot_comm]

theorem Tests.diag (h : Tests A χ) (u : H0) :
    ⟪A u, u⟫ = ∫ x, χ x ^ 2 * ‖u x‖ ^ 2 := by
  rw [h u u]
  simp_rw [dot_smul_left, dot_self]

/-- A cutoff with small slope. -/
structure Slow (χ : R3 → ℝ) (δ : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  bound : ∀ x, |χ x| ≤ 1
  slope : ∀ x, ‖fderiv ℝ χ x‖ ≤ δ

theorem Slow.square {δ : ℝ} (slow : Slow χ δ) (x : R3) : χ x ^ 2 ≤ 1 := by
  rw [← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) (slow.bound x)

theorem wall {δ : ℝ} (slow : Slow χ δ) {R : ℝ} (hw : ∀ x : R3, R < ‖x‖ → χ x = 1) :
    ∃ A, Tests A χ ∧ ∀ g : H0, tailMass R g ≤ ⟪A g, g⟫ := by
  have m : AEStronglyMeasurable (fun x => χ x ^ 2) volume :=
    (slow.smooth.continuous.pow 2).aestronglyMeasurable
  have b : ∀ᵐ x ∂volume, ‖χ x ^ 2‖ ≤ 1 := .of_forall fun x => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact slow.square x
  obtain ⟨A, h⟩ := tests_exists (memLp_top_of_bound m _ b)
  refine ⟨A, h, fun g => ?_⟩
  rw [h.diag]
  have hi := mass_integrable g
  have ms : MeasurableSet {x : R3 | R < ‖x‖} :=
    measurableSet_lt measurable_const measurable_id.norm
  calc
    _ = ∫ x in {x | R < ‖x‖}, χ x ^ 2 * ‖g x‖ ^ 2 :=
      setIntegral_congr_fun ms (fun x hx => by rw [hw x hx, one_pow, one_mul])
    _ ≤ _ := setIntegral_le_integral (hi.bdd_mul m b) (.of_forall fun _ => by positivity)

theorem slow_exists {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r) :
    ∃ R > 0, ∃ χ, Slow χ δ ∧ (∀ x, R < ‖x‖ → χ x = 1) ∧ (∀ x, ‖x‖ ≤ r → χ x = 0) := by
  let R := r + (36 / δ) * 8192
  have hR : r < R := lt_add_of_pos_right _ (by positivity)
  refine ⟨R, hr.trans hR, fun x => 1 - cutBall 0 r R x,
    ⟨contDiff_const.sub contDiff_cutBall, fun x => ?_, fun x => ?_⟩,
    fun x hx => ?_, fun x hx => ?_⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr cutBall_le_one)]
    exact sub_le_self _ cutBall_nonneg
  · rw [fderiv_const_sub, norm_neg]
    have eq : (R - r) / 8192 = 36 / δ := by simp [R]
    refine ((jetAt_cutBall hr.le hR).fderiv_le (by rw [eq]; positivity) le_rfl).trans ?_
    rw [eq, div_div_eq_mul_div, mul_div_cancel_left₀ _ (by norm_num)]
  · dsimp only
    rw [cutBall_zero hr.le hR (by rw [dist_zero_right]; exact hx.le), sub_zero]
  · dsimp only
    rw [cutBall_one hR (by rwa [dist_zero_right]), sub_self]

-- Select an exterior cutoff with prescribed slow slope bound, dominating tail energy
-- and charging little on a given field (for initial data).
theorem select {δ ε : ℝ} (f : H0) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ R > 0, ∃ χ A, Slow χ δ ∧ Tests A χ ∧ (∀ g : H0, tailMass R g ≤ ⟪A g, g⟫) ∧
      ⟪A f, f⟫ < ε := by
  choose R hR χ slow outside inside using
    fun n : ℕ => slow_exists hδ (r := (n : ℝ) + 1) (by positivity)
  have i := mass_integrable f
  have ht : Tendsto (fun n => ∫ x, χ n x ^ 2 * ‖f x‖ ^ 2) atTop (𝓝 0) := by
    rw [← show (∫ _ : R3, (0 : ℝ)) = 0 from integral_zero ..]
    refine tendsto_integral_of_dominated_convergence _ (fun n =>
      ((slow n).smooth.continuous.pow 2).aestronglyMeasurable.mul i.1) i ?_ ?_
    · exact fun n => .of_forall fun x => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_of_le_one_left (sq_nonneg _) ((slow n).square x)
    · refine .of_forall fun x => tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖x‖)] with n hn
      rw [inside n x (hn.trans (by simp)), sq, zero_mul, zero_mul]
  obtain ⟨n, low⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  obtain ⟨A, h, tail⟩ := wall (slow n) (outside n)
  exact ⟨_, hR n, _, _, slow n, h, tail, by rw [h.diag]; exact low⟩

/-! ## Localized estimate on compact fields -/

open Energy
variable {v : H3}

theorem pointwise_div (hv : ContDiff ℝ ∞ v) (hs : Solenoidal v) :
    ∀ x, coordDivergence v x = 0 :=
  congrFun ((solenoidal_iff_coordDivergence (hv.of_le (by simp))).mp hs)

theorem Tests.local (h : Tests A χ) (v : H3) (g : H0) :
    ⟪A (toH0 v), g⟫ = pair (test χ v) g := by
  rw [h _ _, toH0_coe]
  simp_rw [sq, mul_smul]
  rfl

/-- Localized energy identity in Sobolev notation. -/
theorem balance (ν c : ℝ) (hχ : ContDiff ℝ ∞ χ) (h : Tests A χ)
    (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) (hs : Solenoidal v) :
    ⟪A (toH0 v), rhs ν c v⟫ =
      ν * (visc χ v - D χ v) + c * (flux χ v v + press χ v (pressure v)) := by
  have w1 : (Weight.polynomial 0).up 1 ≤ Weight.polynomial 3 := Weight.polynomial_mono (by decide)
  have w2 : (Weight.polynomial 0).up 2 ≤ Weight.polynomial 3 := Weight.polynomial_mono (by decide)
  have div := pointwise_div hv hs
  have L := funext (HartleySpace.coordLaplacian_apply (f := v) w2 (hv.of_le (by decide)))
  have M : (HartleySpace.matrixDivergence (.polynomial 0)
    (HartleySpace.outer v v) : R3 → R3) = advect v v := by
    have d := hv.differentiable (by simp)
    funext x
    rw [HartleySpace.matrixDivergence_apply (f := HartleySpace.outer v v) w1
      (HartleySpace.contDiff (k := 1) (by decide) _),
      funext (HartleySpace.outer_apply
        (by decide) v v), matrixDivergence_outer_zero (d x) (d x) (div x)]
  have G : (HartleySpace.grad (.polynomial 0)
    (HartleySpace.pressure (HartleySpace.outer v v)) : R3 → R3) =
      grad (pressure v) := funext (HartleySpace.grad_apply w1 (p_reg v))
  rw [rhs, HartleySpace.leray_matrixDivergence w1,
    inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    inner_add_right, h.local, h.local, h.local, L, M, G,
    pair_test_coordLaplacian (.inr hc) hχ hv, pair_test_advect (.inr hc) hχ hv hv div,
    pair_grad (test_compact (.inr hc)) (test_smooth hχ hv) (p_reg v),
    ← neg_add, mul_neg, sub_neg_eq_add]
  rfl

/-! ## Pricing the boundary terms -/

variable {δ : ℝ}

/-- Both convective and pressure fluxes pair an L² quantity with the edge factor
`χ * advect v χ`, bounded by cutoff slope times velocity. -/
theorem edge (v : H3) (slow : Slow χ δ) (hδ : 0 ≤ δ)
    {g : R3 → ℝ} (hg : MemLp g 2 volume) :
    |∫ x, χ x * advect v χ x * g x| ≤ δ * ‖toH0 v‖ * Real.sqrt (∫ x, ‖g x‖ ^ 2) := by
  have m : Integrable (fun x => ‖v x‖ * ‖g x‖) := v.memLp.norm.integrable_mul hg.norm
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (m.const_mul δ) (.of_forall fun x => ?_)).trans ?_
  · rw [norm_mul, norm_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    apply (mul_le_of_le_one_left (norm_nonneg _) (slow.bound x)).trans
    rw [advect_eq_fderiv]
    exact (fderiv ℝ χ x).le_of_opNorm_le (slow.slope _) _
  · rw [integral_const_mul, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hδ
    have e := mass (toH0 v)
    rw [toH0_coe] at e
    simpa only [← e, Real.sqrt_sq (norm_nonneg _)] using
      integral_mul_le_sqrt_mul_sqrt v.memLp.norm hg.norm

theorem fluxes : ∃ K ≥ 0, ∀ {v : H3}, ContDiff ℝ ∞ v → HasCompactSupport v → Solenoidal v →
    ∀ {δ χ}, Slow χ δ → 0 ≤ δ →
      |flux χ v v + press χ v (pressure v)| ≤ δ * ‖toH0 v‖ * (K * Q v) := by
  obtain ⟨K, K0, p⟩ := pressure_bound
  refine ⟨1 + 2 * K, by positivity, fun {v} hv hc hs {δ χ} slow hδ => ?_⟩
  rw [add_mul, one_mul, mul_add]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · rw [Q, show (4 : ℕ) = 2 * 2 from rfl]
    have h := edge v slow hδ (norm_power_l2 hv.continuous hc (n := 2) (by decide))
    simpa only [Energy.flux, pow_mul, Real.norm_eq_abs, sq_abs] using h
  · have d (x) := coordDivergence_test (slow.smooth.differentiable (by simp) x)
      (hv.differentiable (by simp) x) (pointwise_div hv hs x)
    simp only [press, d, mul_assoc (2 : ℝ), integral_const_mul]
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num), mul_left_comm (_ * _) 2]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact (edge v slow hδ (pressure v).memLp).trans
      (mul_le_mul_of_nonneg_left (p v) (by positivity))

/-- Pick a positive cutoff slope small enough for the desired error,
uniform in smooth compact velocities with bounded kinetic energy. -/
theorem slope (ν C B : ℝ) {ε : ℝ} (hν : 0 < ν) (hε : 0 < ε) :
    ∃ δ > 0, ∀ {χ A}, Slow χ δ → Tests A χ → ∀ {c}, |c| ≤ C →
      ∀ {v : H3}, ContDiff ℝ ∞ v → HasCompactSupport v → Solenoidal v → ‖toH0 v‖ ≤ B →
        ⟪A (rhs ν c v), toH0 v⟫ + ⟪A (toH0 v), rhs ν c v⟫
          ≤ ε * (1 + gradSq (toH1 v)) := by
  obtain ⟨K, -, q⟩ := q_cost B
  obtain ⟨F, F0, transport⟩ := fluxes
  let cost (δ : ℝ) := 2 * (ν * (3 * (δ ^ 2 * B ^ 2)) + C * (δ * B * (F * K)))
  have cont : Continuous cost := by unfold cost; fun_prop
  have low : cost 0 < ε := by simpa [cost] using hε
  obtain ⟨δ, cheap, δpos⟩ := ((cont.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))).eventually (gt_mem_nhds low) |>.and self_mem_nhdsWithin).exists
  refine ⟨δ, δpos, fun {χ A} slow testA {c} hc {v} hv cp hs bv => ?_⟩
  have δ0 : 0 ≤ δ := le_of_lt δpos
  have B0 : 0 ≤ B := (norm_nonneg _).trans bv
  let g := 1 + gradSq (toH1 v)
  have g1 : 1 ≤ g := le_add_of_nonneg_right (gradSq_nonneg _)
  have g0 := zero_le_one.trans g1
  have boundary : |flux χ v v + press χ v (pressure v)| ≤ δ * B * (F * K) * g := by
    apply (transport hv cp hs slow δ0).trans
    rw [mul_assoc (δ * B), mul_assoc F]
    have q0 : 0 ≤ Q v := Real.sqrt_nonneg _
    exact mul_le_mul (mul_le_mul_of_nonneg_left bv δ0)
      (mul_le_mul_of_nonneg_left (q hv cp bv) F0) (mul_nonneg F0 q0) (mul_nonneg δ0 B0)
  have diffusion : visc χ v - D χ v ≤ 3 * (δ ^ 2 * B ^ 2) * g := by
    have pos : 0 ≤ D χ v := by unfold D; positivity
    apply (sub_le_self _ pos).trans
    apply le_trans _ (le_mul_of_one_le_right (by positivity) g1)
    have hi : Integrable (fun x => ‖v x‖ ^ 2) := MemLp.integrable_norm_pow v.memLp (by decide)
    have he : (∫ x, ‖v x‖ ^ 2) ≤ B ^ 2 := by
      rw [← toH0_coe v, ← mass]
      exact pow_le_pow_left₀ (norm_nonneg _) bv _
    simpa only [Nat.cast_ofNat] using visc_le he hi slow.slope
  apply le_trans _ (mul_le_mul_of_nonneg_right (show cost δ ≤ ε from le_of_lt cheap) g0)
  rw [testA.swap, ← two_mul, balance ν c slow.smooth testA hv cp hs]
  unfold cost
  rw [mul_assoc 2, add_mul, mul_assoc ν, mul_assoc C]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine add_le_add (mul_le_mul_of_nonneg_left diffusion hν.le) ((le_abs_self _).trans ?_)
  rw [abs_mul]
  exact mul_le_mul hc boundary (abs_nonneg _) ((abs_nonneg _).trans hc)

/-! ## Putting the bounds and cutoff together; passage by density -/

public theorem cutoff (ν C B : ℝ) (f : H0) {ε : ℝ} (hν : 0 < ν) (hε : 0 < ε) :
    ∃ R > 0, ∃ A : H0 →L[ℝ] H0,
      (∀ g : H0, tailMass R g ≤ ⟪A g, g⟫) ∧ ⟪A f, f⟫ < ε ∧
      ∀ {c : ℝ}, |c| ≤ C → ∀ {v : H3}, Solenoidal v → ‖toH0 v‖ ≤ B →
        ⟪A (rhs ν c v), toH0 v⟫ + ⟪A (toH0 v), rhs ν c v⟫
          ≤ ε * (1 + gradSq (toH1 v)) := by
  obtain ⟨δ, hδ, cost⟩ := slope ν C (B + 1) hν hε
  obtain ⟨R, hR, χ, A, slow, h, out, low⟩ := select f hδ hε
  refine ⟨_, hR, _, out, low, fun {c} hc {v} hs hv => ?_⟩

  -- Apply the bound along compact solenoidal approximants and pass to the limit.
  obtain ⟨u, sol, sm, cp, tend⟩ := approx_compact hs
  have h0 := (toH0.continuous.tendsto v).comp tend
  have hr := ((continuous_rhs ν c).tendsto v).comp tend
  have hd := ((continuous_gradSq.comp toH1.continuous).tendsto v).comp tend
  have onA {g : ℕ → H0} {x} (hg : Tendsto g atTop (𝓝 x)) :
      Tendsto (fun n => A (g n)) atTop (𝓝 (A x)) :=
    (A.continuous.tendsto _).comp hg
  apply le_of_tendsto_of_tendsto
    (((onA hr).inner h0).add ((onA h0).inner hr))
    (tendsto_const_nhds.mul (tendsto_const_nhds.add hd))
  have hb := h0.norm.eventually (gt_mem_nhds (show ‖toH0 v‖ < B + 1 from hv.trans_lt (by simp)))
  exact hb.mono fun n hn => cost slow h hc (sm n) (cp n) (sol n) (le_of_lt hn)

end TailProof

end LerayHopf

end

end OAI.MathematicalPhysics.NavierStokes
