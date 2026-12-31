module

public import OAI.Analysis.HeatKernel.KernelOperators.Decay
public import OAI.Analysis.VectorCalculus.SmoothIntegrand.Integral
public import OAI.Analysis.HeatKernel.YoungInequality
public import OAI.Analysis.Calculus.JetBounds.Basic


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.Analysis

@[expose] public noncomputable section

open _root_.MeasureTheory Filter Set
open scoped Topology ContDiff ENNReal Real

namespace HeatKernel.KernelOperators

open RCLike (re)
open scoped FastNormed FastVector FastLp

variable {d : ℕ} {𝕜 K E F : Type} [RCLike 𝕜]
variable [NormedAddCommGroup K] [NormedSpace ℝ K] [NormedSpace 𝕜 K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F]
variable {n : ℕ} {m : ℝ} {p q r : ℝ≥0∞} {z : 𝕜}
variable {T : 𝕜 → (V d → E) → V d → F}
variable {k : 𝕜 → V d → K} {L : CBilin 𝕜 K E F}
variable {f : V d → E}

section

/-! ## Smoothing the convolution -/

theorem bound_iteratedPartialDeriv (is : List (Fin d)) (hf : BoundedContDiff is.length f) :
    ∃ C : ℝ, ∀ x, ‖iteratedPartialDeriv is f x‖ ≤ C := by
  obtain ⟨C, h⟩ := (bcOn_iff.mp hf).2 _ le_rfl
  exact ⟨C, fun x => (norm_iteratedPartialDeriv_le is hf.contDiff.contDiffAt).trans (h x trivial)⟩

theorem memLp_iteratedPartialDeriv (is : List (Fin d)) (hf : BoundedContDiff is.length f) :
    MemLp (iteratedPartialDeriv is f) ⊤ volume := by
  obtain ⟨C, h⟩ := bound_iteratedPartialDeriv is hf
  exact memLp_top_of_bound
    (continuous_iteratedPartialDeriv_of_contDiff hf.contDiff).aestronglyMeasurable C
    (Eventually.of_forall h)

theorem bc_memLp (hf : BoundedContDiff n f) : MemLp f ⊤ volume :=
  memLp_iteratedPartialDeriv [] (hf.order (Nat.zero_le n))

theorem smooth_bc (hf : ContDiff ℝ ∞ f) (hb : ∀ is, MemLp (iteratedPartialDeriv is f) ⊤ volume)
    (n : ℕ) : BoundedContDiff n f := by
  rw [BoundedContDiff, bcOn_iff]
  refine ⟨fun _ _ => hf.contDiffAt.of_le (nat_le_infty n), fun i _ => ?_⟩
  refine ⟨∑ is ∈ pdLists d i, ‖(hb is).toLp _‖, fun x _ => ?_⟩
  exact (norm_iteratedFDeriv_le_sum_iteratedPartialDeriv i
    (hf.contDiffAt.of_le (nat_le_infty _))).trans
    (Finset.sum_le_sum fun is _ =>
      norm_le_lpTop (hb is).coeFn_toLp
        (continuous_iteratedPartialDeriv_of_contDiff (hf.of_le (nat_le_infty _))) x)

section Shift

omit [NormedSpace ℝ K]

variable {g : V d → K} {l : ℕ∞ω}

theorem iteratedPartialDeriv_integrand (L : CBilin 𝕜 K E F) (is : List (Fin d))
    (hf : ContDiff ℝ is.length f) (u : K) (y x : V d) :
    iteratedPartialDeriv is (fun v => L u (f (v - y))) x =
      L u (iteratedPartialDeriv is f (x - y)) := by
  simp only [sub_eq_add_neg]
  rw [iteratedPartialDeriv_clm is (L u), iteratedPartialDeriv_comp_add_right]
  exact (hf.comp (contDiff_id.add contDiff_const)).contDiffAt

theorem smooth_convolution (L : CBilin 𝕜 K E F) (hl : l ≤ (∞ : ℕ∞ω))
    (hg : AEStronglyMeasurable g volume) (hf : ContDiff ℝ l f)
    (hb : ∀ is : List (Fin d), is.length ≤ l → ∀ x : V d,
      ∃ U ∈ 𝓝 x, ∃ B : V d → ℝ, Integrable B ∧
      ∀ v ∈ U, ∀ y, ‖g y‖ * ‖iteratedPartialDeriv is f (v - y)‖ ≤ B y) :
    SmoothIntegrand l (fun y x => L (g y) (f (x - y))) volume univ := by
  refine SmoothIntegrand.of_iteratedPartialDeriv hl isOpen_univ
    (Eventually.of_forall fun y x _ => ?_) ?_
  · exact (((L (g y)).restrictScalars ℝ).contDiff.comp
      (hf.comp (contDiff_id.sub contDiff_const))).contDiffAt
  intro is hi
  simp_rw [fun y => funext (iteratedPartialDeriv_integrand L is (hf.of_le hi) (g y) y)]
  refine ⟨fun x _ => hg.convolution_integrand_snd L
    (continuous_iteratedPartialDeriv_of_contDiff (hf.of_le hi)).aestronglyMeasurable x, fun x _ => ?_⟩
  obtain ⟨U, hU, B, hB, h⟩ := hb is hi x
  refine ⟨U, nhdsWithin_le_nhds hU, _, hB.const_mul ‖L‖,
    Eventually.of_forall fun y v hv => (L.le_opNorm₂ ..).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h v hv y) (norm_nonneg L)

theorem iteratedPartialDeriv_convolution (hs : SmoothIntegrand l
    (fun y x => L (g y) (f (x - y))) volume univ)
    (hf : ContDiff ℝ l f) (is : List (Fin d)) (hi : is.length ≤ l) :
    iteratedPartialDeriv is (convolution g f L volume) =
      convolution g (iteratedPartialDeriv is f) L volume := by
  funext x
  refine (SmoothIntegrand.iteratedPartialDeriv_integral hs (mem_univ x) is hi).trans ?_
  simp_rw [iteratedPartialDeriv_integrand L is (hf.of_le hi)]
  rfl

theorem smooth_convolution_bc (L : CBilin 𝕜 K E F) (hg : Integrable g)
    (hf : BoundedContDiff n f) :
    SmoothIntegrand n (fun y x => L (g y) (f (x - y))) volume univ := by
  refine smooth_convolution L (nat_le_infty _) hg.1 hf.contDiff ?_
  intro js hj x
  obtain ⟨B, hB⟩ := bound_iteratedPartialDeriv js (hf.order (by exact_mod_cast hj))
  exact ⟨_, univ_mem, _, hg.norm.mul_const B, fun _ _ _ =>
    mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)⟩

end Shift

/-! ## Operators of solution type -/

def act (L : CBilin 𝕜 K E F) (k : 𝕜 → V d → K)
    (z : 𝕜) (f : V d → E) : V d → F :=
  convolution (k z) f L volume

/-- Solution operator given by convolution with the kernel at positive times. -/
structure EvolutionOperator (m : ℝ) (T : 𝕜 → (V d → E) → V d → F)
    (k : 𝕜 → V d → K) (L : CBilin 𝕜 K E F) : Prop where
  sol : IntegrableProfile m k
  eq {z : 𝕜} (hz : 0 < re z) (f) : T z f = convolution (k z) f L volume

omit [NormedSpace ℝ E] in
theorem Profile.evol (h : IntegrableProfile m k) (L : CBilin 𝕜 K E F) :
    EvolutionOperator m (act L k) k L :=
  ⟨h, fun _ _ => rfl⟩

namespace EvolutionOperator

omit [NormedSpace ℝ E] in
theorem congr (h : EvolutionOperator m T k L) (hz : 0 < re z)
    {g : V d → E} (hfg : f =ᵐ[volume] g) : T z f = T z g := by
  rw [h.eq hz, h.eq hz]
  exact convolution_congr L (EventuallyEq.refl ..) hfg

theorem iteratedPartialDeriv_comm (h : EvolutionOperator m T k L) (hz : 0 < re z)
    (is : List (Fin d)) (hf : BoundedContDiff is.length f) :
    iteratedPartialDeriv is (T z f) = T z (iteratedPartialDeriv is f) := by
  rw [h.eq hz, h.eq hz]
  have hi := memLp_one_iff_integrable.mp (h.sol.memLp hz le_rfl)
  exact iteratedPartialDeriv_convolution (smooth_convolution_bc L hi hf) hf.contDiff is le_rfl

omit [NormedSpace ℝ E]

theorem memLp (h : EvolutionOperator m T k L) (hz : 0 < re z)
    (hp : 1 ≤ p) (hf : MemLp f p volume) (hpq : p ≤ q) :
    MemLp (T z f) q volume := by
  obtain ⟨_, hr⟩ := YoungTriple.exists_left hp hpq
  rw [h.eq hz]
  exact memLp_convolution L hr (h.sol.memLp hz hr.le_left) hf

theorem integ (h : EvolutionOperator m T k L) (hz : 0 < re z)
    (hp : 1 ≤ p) (hf : MemLp f p volume) :
    ConvolutionExists (k z) f L volume := by
  obtain ⟨_, hr⟩ := YoungTriple.exists_left hp le_top
  exact convolution_exists_holder L hr.holder (h.sol.memLp hz hr.le_left) hf

theorem integ_iteratedPartialDeriv (h : EvolutionOperator m T k L) (hz : 0 < re z)
    (hp : 1 ≤ p) (hf : MemLp f p volume) (is : List (Fin d)) :
    ConvolutionExists (iteratedPartialDeriv is (k z)) f L volume :=
  ((h.sol.solution_diff is).evol L).integ hz hp hf

theorem eq_flip (h : EvolutionOperator m T k L) (hz : 0 < re z) (f : V d → E) :
    T z f = convolution f (k z) L.flip volume := by
  rw [h.eq hz, convolution_flip]

theorem smoothIntegrand (h : EvolutionOperator m T k L) (hz : 0 < re z)
    (hp : 1 ≤ p) (hf : MemLp f p volume) :
    SmoothIntegrand ∞ (fun y x => L (k z (x - y)) (f y)) volume univ := by
  obtain ⟨r, hr⟩ := YoungTriple.exists_left hp le_top
  have := hr.symm.holder
  have hw := memLp_weight (decay_exp d hr.le_left)
  refine smooth_convolution L.flip le_rfl hf.aestronglyMeasurable (h.sol.smooth hz) ?_
  intro is _ x
  obtain ⟨C, hb⟩ := (h.sol.solution_diff is).eventually_weight hz
  obtain ⟨D, hD⟩ := exists_gt ((1 + ‖x‖) ^ ((d : ℝ) + 1))
  have hU : ∀ᶠ v in 𝓝 x, (1 + ‖v‖) ^ ((d : ℝ) + 1) < D :=
    ((continuous_const.add continuous_norm).rpow_const (fun _ => .inr (by positivity))
      ).continuousAt.eventually (gt_mem_nhds hD)
  refine ⟨_, hU, _, (hf.norm.integrable_mul hw).const_mul (|C| * D), fun v hv y => ?_⟩
  dsimp only [Pi.mul_apply]
  rw [mul_left_comm (|C| * D), mul_assoc |C|]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (hb.self_of_nhds _).trans (mul_le_mul (le_abs_self C)
    ((weight_sub (by positivity) v y).trans
      (mul_le_mul_of_nonneg_right (le_of_lt hv) (weight_pos ..).le))
    (weight_pos ..).le (abs_nonneg _))

theorem smooth (h : EvolutionOperator m T k L) (hz : 0 < re z)
    (hp : 1 ≤ p) (hf : MemLp f p volume) : ContDiff ℝ ∞ (T z f) := by
  rw [h.eq_flip hz]
  exact contDiff_iff_contDiffAt.mpr fun x => (h.smoothIntegrand hz hp hf).contDiffAt (mem_univ x)

theorem iteratedPartialDeriv_eq (h : EvolutionOperator m T k L) (hz : 0 < re z)
    (hp : 1 ≤ p) (hf : MemLp f p volume) (is : List (Fin d)) :
    iteratedPartialDeriv is (T z f) = convolution (iteratedPartialDeriv is (k z)) f L volume := by
  rw [h.eq_flip hz]
  exact (iteratedPartialDeriv_convolution (L := L.flip)
    (f := k z) (g := f) (h.smoothIntegrand hz hp hf)
    (h.sol.smooth hz) is (nat_le_infty _)).trans (convolution_flip L)

theorem memLp_iteratedPartialDeriv (h : EvolutionOperator m T k L) (hz : 0 < re z)
    (hp : 1 ≤ p) (hf : MemLp f p volume) (hpq : p ≤ q) (is : List (Fin d)) :
    MemLp (iteratedPartialDeriv is (T z f)) q volume := by
  rw [h.iteratedPartialDeriv_eq hz hp hf]
  exact ((h.sol.solution_diff is).evol L).memLp hz hp hf hpq

theorem bc (h : EvolutionOperator m T k L) (hz : 0 < re z)
    (hp : 1 ≤ p) (hf : MemLp f p volume) (n : ℕ) : BoundedContDiff n (T z f) :=
  smooth_bc (h.smooth hz hp hf) (h.memLp_iteratedPartialDeriv hz hp hf le_top) n

theorem coordLaplacian_eq (h : EvolutionOperator m T k L) (hz : 0 < re z)
    (hp : 1 ≤ p) (hf : MemLp f p volume) :
    coordLaplacian (T z f) = convolution (coordLaplacian (k z)) f L volume := by
  funext x
  simp_rw [coordLaplacian_eq_sum_iteratedPartialDeriv,
    h.iteratedPartialDeriv_eq hz hp hf, convolution_def,
    coordLaplacian_eq_sum_iteratedPartialDeriv, map_sum, sum_apply]
  exact (integral_finsetSum _ (fun i _ => h.integ_iteratedPartialDeriv hz hp hf [i, i] x)).symm

theorem memLp_coordLaplacian (h : EvolutionOperator m T k L) (hz : 0 < re z)
    (hp : 1 ≤ p) (hf : MemLp f p volume) (hpq : p ≤ q) :
    MemLp (coordLaplacian (T z f)) q volume := by
  rw [h.coordLaplacian_eq hz hp hf]
  exact (h.sol.solution_coordLaplacian.evol L).memLp hz hp hf hpq

end EvolutionOperator

theorem EvolutionOperator.coordLaplacian_comm (h : EvolutionOperator m T k L)
    (hz : 0 < re z) (hf : BoundedContDiff 2 f) :
    coordLaplacian (T z f) = T z (coordLaplacian f) := by
  funext x
  simp_rw [coordLaplacian_eq_sum_iteratedPartialDeriv,
    fun i => h.iteratedPartialDeriv_comm hz [i, i] hf, h.eq hz, convolution_def,
    coordLaplacian_eq_sum_iteratedPartialDeriv, map_sum]
  exact (integral_finsetSum _
    (fun i _ => h.integ hz le_top (KernelOperators.memLp_iteratedPartialDeriv [i, i] hf) x)).symm

omit [NormedSpace ℝ E]

omit [NormedSpace ℝ K] in
theorem eval_eq [Fact (1 ≤ r)] [Fact (1 ≤ p)] {g : V d → K}
    (L : CBilin 𝕜 K E F) (he : r.HolderConjugate p)
    {G : Space d r K} (hG : G =ᵐ[volume] g)
    {X : Space d p E} (hX : X =ᵐ[volume] f) (x : V d) :
    convolutionPointLp L he x G X = convolution g f L volume x := by
  rw [convolutionPointLp_apply, convolution_congr L hG hX]

omit [NormedSpace ℝ K] in
theorem op_ae [Fact (1 ≤ r)] [Fact (1 ≤ p)] [Fact (1 ≤ q)] {g : V d → K}
    (L : CBilin 𝕜 K E F) (he : YoungTriple r p q)
    {G : Space d r K} (hG : G =ᵐ[volume] g)
    {X : Space d p E} (hX : X =ᵐ[volume] f) :
    convolutionLp L he G X =ᵐ[volume] convolution g f L volume := by
  rw [← convolution_congr L hG hX]
  exact convolutionLp_ae L he G X

/-! ## Time derivative, pointwise and in Lᵖ -/

theorem EvolutionOperator.deriv (h : EvolutionOperator m T k L) (hz : 0 < re z)
    (hp : 1 ≤ p) (hf : MemLp f p volume) (x : V d) :
    HasDerivAt (fun w => T w f x) (coordLaplacian (T z f) x) z := by
  obtain ⟨r, hr⟩ := YoungTriple.exists_left hp le_top
  have : Fact (1 ≤ p) := ⟨hp⟩
  have : Fact (1 ≤ r) := ⟨hr.le_left⟩
  rw [h.coordLaplacian_eq hz hp hf, ← eval_eq L hr.holder
    (h.sol.solution_coordLaplacian.lp_ae hz) hf.coeFn_toLp]
  have hd := ((convolutionPointLp L hr.holder x).flip (hf.toLp f)).hasFDerivAt.comp_hasDerivAt
    z (h.sol.deriv_lp hz)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [eventually_re_pos hz] with w hw
  rw [h.eq hw]
  exact (eval_eq L hr.holder (h.sol.lp_ae hw) hf.coeFn_toLp x).symm

theorem EvolutionOperator.deriv_iteratedPartialDeriv (h : EvolutionOperator m T k L) (hz : 0 < re z)
    (hp : 1 ≤ p) (hf : MemLp f p volume) (is : List (Fin d)) (x : V d) :
    HasDerivAt (fun w => iteratedPartialDeriv is (T w f) x)
      (coordLaplacian (iteratedPartialDeriv is (T z f)) x) z := by
  rw [h.iteratedPartialDeriv_eq hz hp hf]
  exact (((h.sol.solution_diff is).evol L).deriv hz hp hf x).congr_of_eventuallyEq
    ((eventually_re_pos hz).mono fun _ hw => congrFun (h.iteratedPartialDeriv_eq hw hp hf is) x)

theorem EvolutionOperator.deriv_lp [Fact (1 ≤ q)] (h : EvolutionOperator m T k L) (hz : 0 < re z)
    (hp : 1 ≤ p) (hf : MemLp f p volume) (hpq : p ≤ q) :
    HasDerivAt (fun w => asLp q (T w f)) (asLp q (coordLaplacian (T z f))) z := by
  obtain ⟨r, hr⟩ := YoungTriple.exists_left hp hpq
  have : Fact (1 ≤ p) := ⟨hp⟩
  have : Fact (1 ≤ r) := ⟨hr.le_left⟩
  let A := (convolutionLp L hr).flip (hf.toLp f)
  have hd := A.hasFDerivAt.comp_hasDerivAt z (h.sol.deriv_lp hz)
  refine (hd.congr_deriv ?_).congr_of_eventuallyEq ?_
  · refine Lp.ext (EventuallyEq.trans ?_ (asLp_ae (h.memLp_coordLaplacian hz hp hf hpq)).symm)
    rw [h.coordLaplacian_eq hz hp hf]
    exact op_ae L hr (h.sol.solution_coordLaplacian.lp_ae hz) hf.coeFn_toLp
  · filter_upwards [eventually_re_pos hz] with w hw
    refine Lp.ext ((asLp_ae (h.memLp hw hp hf hpq)).trans ?_)
    rw [h.eq hw]
    exact (op_ae L hr (h.sol.lp_ae hw) hf.coeFn_toLp).symm

end

/-! ## Heat kernel case -/

abbrev scale (𝕜 : Type) [RCLike 𝕜] (E : Type) [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    CBilin 𝕜 𝕜 E E := ContinuousLinearMap.lsmul 𝕜 𝕜

theorem evolutionOperator_heat : EvolutionOperator 0 (heat (d := d)) gaussianKernel (scale 𝕜 E) where
  sol := solution_gaussianKernel d
  eq hz _ := ite_eq_right (ne_of_re_pos hz)

theorem heat_eq (hz : 0 < re z) (f : V d → E) (x : V d) :
    heat z f x = ∫ y, gaussianKernel z y • f (x - y) :=
  congrFun (evolutionOperator_heat.eq hz f) x

theorem norm_heat_le {t : ℝ} (ht : 0 ≤ t) {M : ℝ}
    (h : ∀ x, ‖f x‖ ≤ M) (x : V d) : ‖heat t f x‖ ≤ M := by
  rcases ht.eq_or_lt with rfl | ht
  · simpa using h x
  rw [heat_eq ht]
  refine (norm_integral_le_of_norm_le
    ((integrable_gaussianKernel (d := d) ht).mul_const M) ?_).trans ?_
  · refine Eventually.of_forall fun y => ?_
    rw [norm_smul, Real.norm_of_nonneg (gaussianKernel_nonneg ..)]
    exact mul_le_mul_of_nonneg_left (h _) (gaussianKernel_nonneg ..)
  · rw [integral_mul_const, integral_gaussianKernel ht, one_mul]

theorem heat_ofReal {t : ℝ} (ht : 0 < t) (f : V d → E) :
    heat (t : 𝕜) f = heat t f := by
  funext x
  rw [heat_eq (by simpa), heat_eq ht]
  simp_rw [gaussianKernel_ofReal ht, ← RCLike.algebraMap_eq_ofReal, algebraMap_smul]

/-! ## Operators

Commute constant-coefficient differential operators through a
superposition. This lets us promote kernel identities to identities
of the evolved fields.
-/

theorem succ_infty : (∞ : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω) := by decide

section Differentiation

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {g : α → V d → E}
variable {D : (V d → E) → V d → F} {A : Fin d → E →L[𝕜] F} {C : ℝ}

theorem iteratedPartialDeriv_op (h : IsDiffOp D A C) (hf : ContDiff ℝ ∞ f)
    (is : List (Fin d)) (x : V d) :
    iteratedPartialDeriv is (D f) x = ∑ i, A i (iteratedPartialDeriv (is ++ [i]) f x) := by
  have hx := hf.contDiffAt (x := x) |>.of_le (nat_add_le_infty is.length 1)
  rw [h.iteratedPartialDeriv_comm is hx, h.apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedPartialDeriv_append, ← iteratedPartialDeriv_partialDeriv is i hx]
  rfl

theorem smooth_op (h : IsDiffOp D A C) (hg : SmoothIntegrand ∞ g μ univ) :
    SmoothIntegrand ∞ (fun a => D (g a)) μ univ := by
  refine SmoothIntegrand.of_iteratedPartialDeriv le_rfl isOpen_univ
    (hg.smooth.mono fun _ ha x hx => contDiffAt_diffOp (hf := (ha x hx)) h succ_infty) ?_
  intro is _
  refine (DominatedOn.sum Finset.univ (fun i _ =>
    (SmoothIntegrand.dom_iteratedPartialDeriv hg (is ++ [i])
      (nat_le_infty _)).comp_clm (A i))).ae_congr ?_
  filter_upwards [hg.smooth] with a ha x hx
  exact (iteratedPartialDeriv_op h (contDiff_iff_contDiffAt.mpr fun y => ha y trivial) is x).symm

variable [CompleteSpace E] [CompleteSpace F]

theorem op_integral (h : IsDiffOp D A C) {k : ℕ∞ω} (hg : SmoothIntegrand k g μ univ)
    (hk : 1 ≤ k) (x : V d) :
    D (fun y => ∫ a, g a y ∂μ) x = ∫ a, D (g a) x ∂μ := by
  have hi (i) : Integrable (fun a => partialDeriv i (g a) x) μ :=
    (SmoothIntegrand.dom_iteratedPartialDeriv hg [i] (by simpa)).integrable (mem_univ x)
  have he (i) : partialDeriv i (fun y => ∫ a, g a y ∂μ) x = ∫ a, partialDeriv i (g a) x ∂μ :=
    SmoothIntegrand.iteratedPartialDeriv_integral hg (mem_univ x) [i] (by simpa)
  simp_rw [h.apply, he]
  rw [integral_finsetSum _ (fun i _ => (A i).integrable_comp (hi i))]
  exact Finset.sum_congr rfl fun i _ => ((A i).integral_comp_comm (hi i)).symm

structure Superposition (f : V d → E) (G : V d → V d → E) : Prop where
  smooth : SmoothIntegrand ∞ (fun y x => G y (x - y)) volume univ
  eq (x) : f x = ∫ y, G y (x - y)

theorem Superposition.op {G : V d → V d → E} (hs : Superposition f G)
    (h : IsDiffOp D A C) :
    Superposition (D f) (fun y => D (G y)) := by
  have he (y) : D (fun x => G y (x - y)) = fun x => D (G y) (x - y) := by
    simp_rw [sub_eq_add_neg]
    exact funext (h.comp_add_right _ _)
  constructor
  · rw [← funext he]
    exact smooth_op h hs.smooth
  · intro x
    rw [funext hs.eq, op_integral h hs.smooth (by decide)]
    simp_rw [he]

end Differentiation

omit [NormedSpace ℝ E] in
theorem EvolutionOperator.superposition (h : EvolutionOperator m T k L) (hz : 0 < re z)
    (hp : 1 ≤ p) (hf : MemLp f p volume) :
    Superposition (T z f) (fun y x => L (k z x) (f y)) where
  smooth := h.smoothIntegrand hz hp hf
  eq x := congrFun (h.eq_flip hz f) x

theorem superposition_heat (hz : 0 < re z)
    (hp : 1 ≤ p) (hf : MemLp f p volume) :
    Superposition (heat z f) (fun y x => gaussianKernel z x • f y) :=
  evolutionOperator_heat.superposition hz hp hf

/-! ## Approximate identity -/

section

variable [CompleteSpace E] {a : E} {b c M : ℝ}

theorem approx_dist (hz : 0 < re z) (hf : Continuous f) (hb : ∀ y, ‖f y‖ ≤ M)
    (h : ∀ y, dist (f y) a ≤ b + c * ‖y‖)
    (h' : Integrable (fun y : V d => ‖y‖ * ‖gaussianKernel z y‖)) :
    dist (∫ y, gaussianKernel z y • f y) a ≤
      b * (∫ y : V d, ‖gaussianKernel z y‖) + c * ∫ y : V d, ‖y‖ * ‖gaussianKernel z y‖ := by
  have he : ∫ y : V d, gaussianKernel z y • a = a := by
    rw [integral_smul_const, integral_gaussianKernel hz, one_smul]
  have hi := integrable_gaussianKernel (d := d) hz
  have hf' : Integrable (fun y => gaussianKernel z y • f y) :=
    hi.smul_bdd M hf.aestronglyMeasurable (Eventually.of_forall hb)
  rw [← he, dist_eq_norm, ← integral_sub hf' (hi.smul_const a),
    ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hi.norm.const_mul b) (h'.const_mul c)]
  refine norm_integral_le_of_norm_le ((hi.norm.const_mul b).add (h'.const_mul c))
    (Eventually.of_forall fun y => ?_)
  rw [← smul_sub, norm_smul, ← dist_eq_norm, mul_comm]
  rw [← mul_assoc, ← add_mul]
  exact mul_le_mul_of_nonneg_right (h y) (norm_nonneg _)

theorem approx {α : Type*} {l : Filter α} {Z : α → 𝕜} {F : α → V d → E}
    (hz : Tendsto Z l (𝓝 0))
    {A : ℝ} (hs : ∀ᶠ i in l, 0 < re (Z i) ∧ Z i ∈ heatSector A)
    (hb : ∀ᶠ i in l, Continuous (F i) ∧ ∀ y, ‖F i y‖ ≤ M)
    (hf : Tendsto (Function.uncurry F) (l ×ˢ 𝓝 0) (𝓝 a)) :
    Tendsto (fun i => ∫ y, gaussianKernel (Z i) y • F i y) l (𝓝 a) := by
  obtain ⟨B, hB, hB'⟩ :=
    integral_norm_iteratedPartialDeriv_gaussianKernel_le (𝕜 := 𝕜) (d := d) [] (le_refl 0) A
  obtain ⟨C, -, hC'⟩ :=
    integral_norm_iteratedPartialDeriv_gaussianKernel_le (𝕜 := 𝕜) (d := d) [] zero_le_one A
  simp only [iteratedPartialDeriv_nil, Real.rpow_zero, one_mul, Real.rpow_one, List.length_nil,
    Nat.cast_zero, sub_zero, zero_div, mul_one, ← Real.sqrt_eq_rpow] at hB' hC'
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let b := ε / 2 / B
  have hb' : 0 < b := by unfold b; positivity
  obtain ⟨_, hU, _, hV, hh⟩ := mem_prod_iff.mp (Metric.tendsto_nhds.mp hf b hb')
  obtain ⟨δ, hδ, hh'⟩ := Metric.mem_nhds_iff.mp hV
  let c := (|M| + ‖a‖) / δ
  have hc : 0 ≤ c := by unfold c; positivity
  have ht : ∀ᶠ i in l, b * B + c * (C * √(re (Z i))) < ε := by
    have ht := (RCLike.continuous_re.continuousAt.tendsto.comp hz).sqrt
    refine (tendsto_const_nhds.add ((ht.const_mul C).const_mul c)).eventually (gt_mem_nhds ?_)
    rw [map_zero, Real.sqrt_zero, mul_zero, mul_zero, add_zero,
      div_mul_cancel₀ _ hB.ne']
    exact half_lt_self hε
  filter_upwards [hs, hb, hU, ht] with i hs hb hU ht
  refine lt_of_le_of_lt ((approx_dist hs.1 hb.1 hb.2 (b := b) (c := c) ?_
    (hC' hs.1 hs.2).1).trans ?_) ht
  · intro y
    rcases lt_or_ge ‖y‖ δ with hy | hy
    · exact le_add_of_le_of_nonneg
        (le_of_lt (hh (a := (i, y)) ⟨hU, hh' (by simpa)⟩)) (by positivity)
    · refine (dist_le_norm_add_norm ..).trans
        (le_add_of_nonneg_of_le hb'.le (le_trans ?_ (mul_le_mul_of_nonneg_left hy hc)))
      rw [div_mul_cancel₀ _ hδ.ne']
      exact add_le_add_left ((hb.2 y).trans (le_abs_self M)) _
  · exact add_le_add (mul_le_mul_of_nonneg_left (hB' hs.1 hs.2).2 hb'.le)
      (mul_le_mul_of_nonneg_left (hC' hs.1 hs.2).2 hc)

theorem approx_const {α : Type*} {l : Filter α} {Z : α → 𝕜}
    (hz : Tendsto Z l (𝓝 0))
    {A : ℝ} (hs : ∀ᶠ i in l, 0 < re (Z i) ∧ Z i ∈ heatSector A)
    (hf : Continuous f) (hb : ∀ y, ‖f y‖ ≤ M) :
    Tendsto (fun i => ∫ y, gaussianKernel (Z i) y • f y) l (𝓝 (f 0)) :=
  approx hz hs (Eventually.of_forall fun _ => ⟨hf, hb⟩)
    (hf.continuousAt.tendsto.comp tendsto_snd)

end

/-! ## Representation formula -/

theorem bound_bc (hf : BoundedContDiff n f) : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C :=
  bound_iteratedPartialDeriv [] (hf.order (Nat.zero_le n))

theorem memLp_coordLaplacian (hf : BoundedContDiff 2 f) : MemLp (coordLaplacian f) ⊤ volume :=
  memLp_finsetSum _ fun i _ => memLp_iteratedPartialDeriv [i, i] hf

def evalTop (𝕜 E : Type) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace 𝕜 E] (x : V d) :
    CBilin 𝕜 (Space d 1 𝕜) (Space d ⊤ E) E :=
  convolutionPointLp (scale 𝕜 E) .one_top x

theorem evalTop_heat (hz : 0 < re z) (hf : MemLp f ⊤ volume) (x : V d) :
    evalTop 𝕜 E x (asLp 1 (gaussianKernel z)) (asLp ⊤ f) = heat z f x := by
  rw [evolutionOperator_heat.eq hz]
  exact eval_eq _ .one_top ((solution_gaussianKernel d).lp_ae hz) (asLp_ae hf) x

private theorem evalTop_coordLaplacian (hz : 0 < re z) (hf : BoundedContDiff 2 f) (x : V d) :
    evalTop 𝕜 E x (asLp 1 (coordLaplacian (gaussianKernel z))) (asLp ⊤ f) =
      evalTop 𝕜 E x (asLp 1 (gaussianKernel z)) (asLp ⊤ (coordLaplacian f)) := by
  have hf' := bc_memLp hf
  rw [evalTop_heat hz (memLp_coordLaplacian hf), ← evolutionOperator_heat.coordLaplacian_comm hz hf,
    evolutionOperator_heat.coordLaplacian_eq hz le_top hf']
  exact eval_eq _ .one_top
    ((solution_gaussianKernel d).solution_coordLaplacian.lp_ae hz) (asLp_ae hf') x

theorem norm_gaussianKernel_lp {t : ℝ} (ht : 0 < t) :
    ‖asLp 1 (gaussianKernel (d := d) (t : 𝕜))‖ = 1 := by
  rw [L1.norm_eq_integral_norm]
  refine Eq.trans ?_ (integral_gaussianKernel (d := d) (z := t) ht)
  have hz : 0 < re (t : 𝕜) := by simpa
  refine integral_congr_ae (((solution_gaussianKernel d).lp_ae (p := 1) hz).mono fun x hx => ?_)
  dsimp only
  rw [hx, gaussianKernel_ofReal ht, RCLike.norm_ofReal, abs_of_nonneg (gaussianKernel_nonneg ..)]

variable {w : 𝕜}

theorem pos_re_add (hz : 0 < re z) (hw : 0 < re w) : 0 < re (z + w) := by
  rw [map_add]
  exact add_pos hz hw

-- On the connecting strip the pairing is constant, since the derivatives cancel.
-- At its left edge use positive real times: Gaussian has L¹ norm 1 and
-- we can use the approximate identity for the resulting pointwise limit.
omit [NormedSpace ℝ K] [NormedSpace ℝ E] [NormedSpace ℝ F] in
private theorem pair_shift (L : CBilin 𝕜 K E F) (g g' : 𝕜 → K) (u u' : 𝕜 → E)
    (hg : ∀ z, 0 < re z → HasDerivAt g (g' z) z)
    (hu : ∀ z, 0 < re z → HasDerivAt u (u' z) z)
    (he : ∀ z w, 0 < re z → 0 < re w → L (g' z) (u w) = L (g z) (u' w))
    (hb : ∀ t : ℝ, 0 < t → ‖g t‖ ≤ 1)
    (hz : 0 < re z) (hw : 0 < re w) {a : F}
    (ha : Tendsto (fun t : ℝ => L (g t) (u (z + w))) (𝓝[>] 0) (𝓝 a)) :
    L (g z) (u w) = a := by
  let S : Set 𝕜 := re ⁻¹' Ioo 0 (re (z + w))
  have sc : Convex ℝ S := (convex_Ioo ..).linear_preimage RCLike.reCLM.toLinearMap
  have hd (s : 𝕜) (hs : s ∈ S) :
      HasDerivAt (fun t => L (g t) (u (z + w - t))) 0 s := by
    have hr : 0 < re (z + w - s) := by rw [map_sub]; exact sub_pos.mpr hs.2
    have h := (hu _ hr).scomp s ((hasDerivAt_id' s).const_sub (z + w))
    refine ((L.hasFDerivAt.comp_hasDerivAt s (hg s hs.1)).clm_apply h).congr_deriv ?_
    simp [he _ _ hs.1 hr]
  have hs : z ∈ S := ⟨hz, by rw [map_add]; exact lt_add_of_pos_right _ hw⟩
  have hz' := hz.trans hs.2
  have ht : Tendsto (fun t : ℝ => u (z + w - t)) (𝓝[>] 0) (𝓝 (u (z + w))) := by
    apply (hu _ hz').continuousAt.tendsto.comp
    simpa using (tendsto_const_nhds (x := z + w)).sub
      ((RCLike.continuous_ofReal (K := 𝕜)).continuousWithinAt (x := 0) (s := Ioi 0))
  have h := (tendsto_iff_norm_sub_tendsto_zero.mp ht).const_mul (‖L‖ * 1)
  rw [mul_zero] at h
  have te : Tendsto (fun t : ℝ => L (g t) (u (z + w - t))) (𝓝[>] 0) (𝓝 a) := by
    refine ha.congr_dist (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h)
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [dist_comm, dist_eq_norm, ← map_sub]
    exact (L.le_opNorm₂ ..).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hb t ht) (norm_nonneg L)) (norm_nonneg _))
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) te
  filter_upwards [Ioo_mem_nhdsGT hz'] with t ht
  have ht' : (t : 𝕜) ∈ S := by
    change re (t : 𝕜) ∈ Ioo 0 (re (z + w))
    rwa [RCLike.ofReal_re]
  have so : IsOpen S := isOpen_Ioo.preimage RCLike.continuous_re
  have d := so.is_const_of_deriv_eq_zero sc.isPreconnected
    (fun s h => (hd s h).differentiableAt.differentiableWithinAt)
    (fun s h => (hd s h).deriv) hs ht'
  rwa [add_sub_cancel_left] at d

/-- Positive-time heat representation for a solution in the half-plane. -/
theorem representation_shift [CompleteSpace E] (U : 𝕜 → V d → E)
    (hb : ∀ v, 0 < re v → BoundedContDiff 2 (U v))
    (hd : ∀ v, 0 < re v →
      HasDerivAt (fun t => asLp ⊤ (U t)) (asLp ⊤ (coordLaplacian (U v))) v)
    (hz : 0 < re z) (hw : 0 < re w) :
    heat z (U w) = U (z + w) := by
  funext x
  rw [← evalTop_heat hz (bc_memLp (hb w hw))]
  refine pair_shift (evalTop 𝕜 E x)
    _ _ _ _ (fun _ => (solution_gaussianKernel d).deriv_lp) hd
    (fun a b hp hq => evalTop_coordLaplacian hp (hb _ hq) x)
    (fun _ ht => (norm_gaussianKernel_lp ht).le) hz hw ?_
  have h := hb _ (pos_re_add hz hw)
  obtain ⟨_, hh⟩ := bound_bc h
  have ht : Tendsto (fun t : ℝ => (t : 𝕜)) (𝓝[>] 0) (𝓝 0) :=
    by simpa [ContinuousWithinAt] using (RCLike.continuous_ofReal
      (K := 𝕜)).continuousWithinAt (x := 0) (s := Ioi 0)
  have ht' := approx_const ht (A := 1)
    (eventually_mem_nhdsWithin.mono fun s hs => ⟨by simpa using hs, sector_ofReal (le_of_lt hs)⟩)
    (f := fun y => U (z + w) (x - y))
    (h.contDiff.continuous.comp (continuous_const.sub continuous_id')) (fun _ => hh _)
  rw [sub_zero] at ht'
  refine ht'.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : 0 < re (s : 𝕜) := by simpa using hs
  rw [evalTop_heat hs' (bc_memLp h), heat_eq hs']

omit [NormedSpace ℝ E] in
theorem EvolutionOperator.shift [CompleteSpace F] (h : EvolutionOperator m T k L)
    (hz : 0 < re z) (hw : 0 < re w) (hp : 1 ≤ p) (hf : MemLp f p volume) :
    heat z (T w f) = T (z + w) f :=
  representation_shift (fun v => T v f) (fun _ hv => h.bc hv hp hf 2)
    (fun _ hv => h.deriv_lp hv hp hf le_top) hz hw

variable [CompleteSpace E]

theorem continuousOn_sector {U : 𝕜 → E}
    (hd : ∀ z, 0 < re z → ContinuousAt U z) {M : ℝ}
    (hf : Continuous f) (hb : ∀ y, ‖f y‖ ≤ M)
    (hz : U 0 = f 0) (he : ∀ z, 0 < re z → U z = ∫ y, gaussianKernel z y • f y)
    (A : ℝ) : ContinuousOn U (heatSector A) := by
  intro z hs
  rcases ne_or_eq z 0 with h | rfl
  · exact (hd z (sector_re_pos hs h)).continuousWithinAt
  rw [← continuousWithinAt_sdiff_self, ContinuousWithinAt, hz]
  have ha : ∀ᶠ w in 𝓝[heatSector A \ {0}] (0 : 𝕜), 0 < re w ∧ w ∈ heatSector A :=
    eventually_mem_nhdsWithin.mono fun _ hw => ⟨sector_re_pos hw.1 hw.2, hw.1⟩
  exact (approx_const (tendsto_id.mono_left nhdsWithin_le_nhds) ha hf hb).congr'
    (ha.mono fun _ hw => (he _ hw.1).symm)

end HeatKernel.KernelOperators

namespace HeatKernel

open RCLike (re)
open scoped FastNormed FastVector

/-! ## Heat API -/

export KernelOperators (norm_heat_le heat_ofReal)

open KernelOperators

section

variable {d : ℕ} {𝕜 : Type} [RCLike 𝕜] {z : 𝕜}

theorem IsDiffOp.heat_comm {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [CompleteSpace F]
    {D : (V d → E) → V d → F} {A : Fin d → E →L[𝕜] F} {C : ℝ}
    (h : IsDiffOp D A C) (hz : 0 < re z) {f : V d → E} (hf : BoundedContDiff 1 f) :
    D (heat z f) = heat z (D f) := by
  funext x
  rw [funext (heat_eq hz f), heat_eq hz]
  refine (op_integral h (smooth_convolution_bc (ContinuousLinearMap.lsmul 𝕜 𝕜)
    (integrable_gaussianKernel hz) hf) (by simp) x).trans ?_
  simp only [ContinuousLinearMap.lsmul_apply, h.const_smul, sub_eq_add_neg, h.comp_add_right]

theorem curl_heat_comm (hz : 0 < re z) {f : R3 → V 3 𝕜} (hf : BoundedContDiff 1 f) :
    curl (heat z f) = heat z (curl f) :=
  IsDiffOp.heat_comm curl_op hz hf

end

variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : V d → E}

section

variable {𝕜 : Type} [RCLike 𝕜] [NormedSpace 𝕜 E]
  {z : 𝕜} (hz : 0 < re z) {p : ℝ≥0∞} (hp : 1 ≤ p) (hf : MemLp f p volume)

include hz

theorem heat_congr (h : f =ᵐ[volume] g) : heat z f = heat z g :=
  evolutionOperator_heat.congr hz h

theorem iteratedPartialDeriv_heat_comm (is : List (Fin d)) (hf : BoundedContDiff is.length f) :
    iteratedPartialDeriv is (heat z f) = heat z (iteratedPartialDeriv is f) :=
  evolutionOperator_heat.iteratedPartialDeriv_comm hz is hf

include hp hf

theorem integrable_heat (is : List (Fin d)) (x : V d) :
    Integrable (fun y => iteratedPartialDeriv is (gaussianKernel z) y • f (x - y)) :=
  evolutionOperator_heat.integ_iteratedPartialDeriv hz hp hf is x

theorem contDiff_heat : ContDiff ℝ ∞ (heat z f) :=
  evolutionOperator_heat.smooth hz hp hf

theorem iteratedPartialDeriv_heat (is : List (Fin d)) (x : V d) :
    iteratedPartialDeriv is (heat z f) x = ∫ y,
      iteratedPartialDeriv is (gaussianKernel z) y • f (x - y) :=
  congrFun (evolutionOperator_heat.iteratedPartialDeriv_eq hz hp hf is) x

theorem bc_heat (k : ℕ) : BoundedContDiff k (heat z f) :=
  evolutionOperator_heat.bc hz hp hf k

theorem hasDerivAt_iteratedPartialDeriv_heat (is : List (Fin d)) (x : V d) :
    HasDerivAt (fun w => iteratedPartialDeriv is (heat w f) x)
      (coordLaplacian (iteratedPartialDeriv is (heat z f)) x) z :=
  evolutionOperator_heat.deriv_iteratedPartialDeriv hz hp hf is x

end

theorem heat_sub_of_memLp {𝕜 : Type} [RCLike 𝕜] [NormedSpace 𝕜 E]
    {z : 𝕜} (hz : 0 < re z) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hf : MemLp f p volume) (hg : MemLp g p volume) :
    heat z (f - g) = heat z f - heat z g := by
  have hn : z ≠ 0 := by rintro rfl; simp at hz
  funext x
  simp only [heat, ite_eq_right hn, convolution, Pi.sub_apply,
    ContinuousLinearMap.lsmul_apply, smul_sub]
  exact integral_sub (integrable_heat hz hp hf [] x) (integrable_heat hz hp hg [] x)

theorem heat_sub_of_bound {t A B : ℝ} (ht : 0 < t)
    (hf : Continuous f) (bf : ∀ x, ‖f x‖ ≤ A)
    (hg : Continuous g) (bg : ∀ x, ‖g x‖ ≤ B) :
    heat t (f - g) = heat t f - heat t g :=
  heat_sub_of_memLp ht le_top
    (memLp_top_of_bound hf.aestronglyMeasurable A (ae_of_all _ bf))
    (memLp_top_of_bound hg.aestronglyMeasurable B (ae_of_all _ bg))

end HeatKernel

end

end OAI.Analysis
