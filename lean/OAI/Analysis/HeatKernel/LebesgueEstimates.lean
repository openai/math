module

public import OAI.Analysis.HeatKernel.Vector

/-! # Heat and Stokes bounds in Lebesgue spaces

The time variable can be complex (`re z > 0`);
bounds are uniform on every `heatSector A`. The exponent
`heatGain d p q = -(d:ℝ)/2 * (1/p - 1/q)` uses the convention 1/∞ = 0.

* Low-level physical-space kernel estimates are in `HeatKernel.Kernel`.
* `heatShiftLp`, `stokesShiftLp` allow a complex spatial shift for
  analytic smoothing estimates.
-/

open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.Analysis

@[expose] public noncomputable section

open _root_.MeasureTheory Filter Set
open scoped Topology ENNReal Real

namespace HeatKernel

open scoped FastNormed FastVector FastLp
open RCLike (re)

def heatGain (d : ℕ) (p q : ℝ≥0∞) : ℝ :=
  -(d : ℝ) / 2 * (p.toReal⁻¹ - q.toReal⁻¹)

@[simp] theorem heatGain_self (d : ℕ) (p : ℝ≥0∞) : heatGain d p p = 0 := by
  simp [heatGain]

/-! ## Lifting to Lebesgue spaces -/

namespace KernelOperators

section

variable {d : ℕ} {𝕜 K E F : Type} [RCLike 𝕜]
variable [NormedAddCommGroup K] [NormedSpace ℝ K] [NormedSpace 𝕜 K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F]
variable {m : ℝ} {p q r : ℝ≥0∞} {z : 𝕜}
variable {T : 𝕜 → (V d → E) → V d → F}
variable {k : 𝕜 → V d → K} {L : CBilin 𝕜 K E F}
variable {f : V d → E}
variable {w : 𝕜}
variable [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]

variable {S : (V d → E) → V d → F}

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem liftLp_eq {A : Space d p E →L[𝕜] Space d q F}
    (h : ∀ v, A v =ᵐ[volume] S v) : liftLp 𝕜 p q S = A := by
  unfold liftLp
  split
  · rename_i H
    exact ContinuousLinearMap.ext fun v => Lp.ext ((H.choose_spec v).trans (h v).symm)
  · rename_i H
    exact (H ⟨A, h⟩).elim

structure Conv (S : (V d → E) → V d → F)
    (g : V d → K) (L : CBilin 𝕜 K E F) : Prop where
  mem {r : ℝ≥0∞} (hr : 1 ≤ r) : MemLp g r volume
  eq (f : V d → E) : S f = convolution g f L volume

namespace Conv

variable {g : V d → K}

omit [NormedSpace ℝ K] [NormedSpace ℝ E]

theorem op_ae_conv (h : Conv S g L) (hr : YoungTriple r p q)
    {v : Space d p E} (hv : v =ᵐ[volume] f) :
    convolutionLp L hr (asLp r g) v =ᵐ[volume] S f := by
  rw [h.eq f]
  exact op_ae L hr (asLp_ae (h.mem Fact.out)) hv

theorem op_eq (h : Conv S g L) (hr : YoungTriple r p q) :
    liftLp 𝕜 p q S = convolutionLp L hr (asLp r g) :=
  liftLp_eq fun _ => h.op_ae_conv hr EventuallyEq.rfl

theorem op_ae (h : Conv S g L) (hpq : p ≤ q)
    {v : Space d p E} (hv : v =ᵐ[volume] f) :
    liftLp 𝕜 p q S v =ᵐ[volume] S f := by
  obtain ⟨r, hr⟩ := YoungTriple.exists_left Fact.out hpq
  have : Fact (1 ≤ r) := ⟨hr.le_left⟩
  rw [h.op_eq hr]
  exact h.op_ae_conv hr hv

theorem op_norm_le (h : Conv S g L) (hr : YoungTriple r p q) :
    ‖liftLp 𝕜 p q S‖ ≤ ‖L‖ * ‖asLp r g‖ := by
  rw [h.op_eq hr]
  exact ((convolutionLp L hr).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (norm_convolutionLp_le L hr) (norm_nonneg _))

theorem op_diff {X : Type} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {U : X → (V d → E) → V d → F} {l : X → V d → K} {x : X} (hpq : p ≤ q)
    (h : ∀ᶠ y in 𝓝 x, Conv (U y) (l y) L)
    (hd : ∀ r : ℝ≥0∞, ∀ [Fact (1 ≤ r)], DifferentiableAt 𝕜 (fun y => asLp r (l y)) x) :
    DifferentiableAt 𝕜 (fun y => liftLp 𝕜 p q (U y)) x := by
  obtain ⟨r, hr⟩ := YoungTriple.exists_left Fact.out hpq
  have : Fact (1 ≤ r) := ⟨hr.le_left⟩
  exact ((convolutionLp L hr).differentiableAt.comp x (hd r)).congr_of_eventuallyEq
    (h.mono fun _ hy => hy.op_eq hr)

theorem translate_ae (h : Conv S g L) (hpq : p ≤ q) (a : V d) (v : Space d p E) :
    translateLp 𝕜 a (liftLp 𝕜 p q S v) =ᵐ[volume] fun x => S v (x + a) :=
  (translateLp_ae ..).trans
    ((h.op_ae hpq EventuallyEq.rfl).comp_tendsto
      (measurePreserving_add_right volume a).quasiMeasurePreserving.tendsto_ae)

theorem convolution_shift (L : CBilin 𝕜 K E F) (a : V d) (x : V d) :
    convolution g (fun y => f (y + a)) L volume x =
    convolution g f L volume (x + a) := by
  simp_rw [convolution_def, sub_add_eq_add_sub]

theorem translate (h : Conv S g L) (hpq : p ≤ q) (a : V d) (v : Space d p E) :
    liftLp 𝕜 p q S (translateLp 𝕜 a v) = translateLp 𝕜 a (liftLp 𝕜 p q S v) := by
  refine Lp.ext ((h.op_ae hpq (translateLp_ae 𝕜 a v)).trans
    (EventuallyEq.trans ?_ (h.translate_ae hpq a v).symm))
  rw [h.eq _, h.eq _]
  exact Eventually.of_forall (convolution_shift L a)

theorem shifted {S' : (V d → E) → V d → F} {g' : V d → K}
    (h' : Conv S' g' L) (h : Conv S g L) (hpq : p ≤ q)
    {a : V d} (he : ∀ y, g' y = g (y + a)) (v : Space d p E) :
    liftLp 𝕜 p q S' v = translateLp 𝕜 a (liftLp 𝕜 p q S v) := by
  refine Lp.ext ((h'.op_ae hpq EventuallyEq.rfl).trans
    (EventuallyEq.trans ?_ (h.translate_ae hpq a v).symm))
  rw [h'.eq _, h.eq _, funext he, ← convolution_flip, ← convolution_flip L]
  exact Eventually.of_forall (convolution_shift L.flip a)

end Conv

omit [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)] in
theorem decayPower_eq (d : ℕ) (m : ℝ) (hr : YoungTriple r p q) :
    decayPower d m r = heatGain d p q - m / 2 := by
  unfold decayPower heatGain
  rw [eq_sub_of_add_eq hr.real_add]
  ring

namespace EvolutionOperator

omit [NormedSpace ℝ E]

theorem conv (h : EvolutionOperator m T k L) (hz : 0 < re z) :
    Conv (T z) (k z) L :=
  ⟨h.sol.memLp hz, h.eq hz⟩

theorem op_ae (h : EvolutionOperator m T k L) (hpq : p ≤ q) (hz : 0 < re z) (v : Space d p E) :
    liftLp 𝕜 p q (T z) v =ᵐ[volume] T z v :=
  (h.conv hz).op_ae hpq EventuallyEq.rfl

theorem op_diff (h : EvolutionOperator m T k L) (hpq : p ≤ q) (hz : 0 < re z) :
    DifferentiableAt 𝕜 (fun z => liftLp 𝕜 p q (T z)) z :=
  Conv.op_diff hpq ((eventually_re_pos hz).mono fun _ => h.conv)
    (fun _ _ => (h.sol.deriv_lp hz).differentiableAt)

theorem op_bound (h : EvolutionOperator m T k L) (hpq : p ≤ q) (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {z : 𝕜}, 0 < re z → z ∈ heatSector A →
      ‖liftLp 𝕜 p q (T z)‖ ≤ C * re z ^ (heatGain d p q - m / 2) := by
  obtain ⟨r, hr⟩ := YoungTriple.exists_left Fact.out hpq
  have : Fact (1 ≤ r) := ⟨hr.le_left⟩
  obtain ⟨B, hB, hb⟩ := h.sol.lp_le r A
  refine ⟨(‖L‖ + 1) * B, by positivity, fun hz hs => ?_⟩
  rw [← decayPower_eq d m hr, mul_assoc]
  exact ((h.conv hz).op_norm_le hr).trans (mul_le_mul
    (le_add_of_nonneg_right zero_le_one) (hb hz hs) (norm_nonneg _) (by positivity))

theorem op_shift [CompleteSpace F] (h : EvolutionOperator m T k L)
    (hpq : p ≤ q) (hqr : q ≤ r) (hz : 0 < re z) (hw : 0 < re w) (v : Space d p E) :
    heatLp q r z (liftLp 𝕜 p q (T w) v) = liftLp 𝕜 p r (T (z + w)) v := by
  refine Lp.ext (((evolutionOperator_heat.conv hz).op_ae hqr (h.op_ae hpq hw v)).trans ?_)
  rw [h.shift hz hw Fact.out (Lp.memLp v)]
  exact (h.op_ae (hpq.trans hqr) (pos_re_add hz hw) v).symm

end EvolutionOperator

omit [NormedSpace ℝ E] in
theorem EvolutionOperator.op_ofReal {K₀ E₀ F₀ : Type}
    [NormedAddCommGroup K₀] [NormedSpace ℝ K₀]
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [CompleteSpace F₀] [CompleteSpace F]
    {k₀ : ℝ → V d → K₀} {T₀ : ℝ → (V d → E₀) → V d → F₀} {L₀ : CBilin ℝ K₀ E₀ F₀}
    (h : EvolutionOperator m T k L) (h₀ : EvolutionOperator m T₀ k₀ L₀)
    (hpq : p ≤ q) {t : ℝ} (ht : 0 < t)
    (ι : E₀ → E) (j : F₀ →L[ℝ] F)
    (hc : ∀ x v, L (k (t : 𝕜) x) (ι v) = j (L₀ (k₀ t x) v))
    {u : Space d p E} {u₀ : Space d p E₀} (he : u =ᵐ[volume] fun x => ι (u₀ x)) :
    liftLp 𝕜 p q (T (t : 𝕜)) u =ᵐ[volume] fun x => j (liftLp ℝ p q (T₀ t) u₀ x) := by
  have hz : 0 < re (t : 𝕜) := by simpa
  refine ((h.conv hz).op_ae hpq he).trans ?_
  filter_upwards [h₀.op_ae hpq ht u₀] with x hx
  rw [hx, h.eq hz, h₀.eq ht, convolution_def, convolution_def,
    ← j.integral_comp_comm (h₀.integ ht Fact.out (Lp.memLp u₀) x)]
  simp_rw [hc]

/-! ## Strong continuity -/

theorem heatLp_zero (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    heatLp (d := d) (E := E) p p (0 : 𝕜) = ContinuousLinearMap.id 𝕜 _ :=
  liftLp_eq fun v => by rw [heat_zero]; exact EventuallyEq.rfl

theorem norm_heatLp_real_le (p : ℝ≥0∞) [Fact (1 ≤ p)] {t : ℝ} (ht : 0 ≤ t) :
    ‖heatLp (d := d) (E := E) p p (t : 𝕜)‖ ≤ 1 := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [RCLike.ofReal_zero, heatLp_zero]
    exact ContinuousLinearMap.norm_id_le
  refine ((evolutionOperator_heat.conv (by simpa)).op_norm_le (.one Fact.out)).trans ?_
  rw [norm_gaussianKernel_lp ht, mul_one]
  exact ContinuousLinearMap.opNorm_lsmul_le

variable [CompleteSpace E]

theorem continuousOn_heatLp_apply (hp : p ≠ ⊤) (A : ℝ) (v : Space d p E) :
    ContinuousOn (fun z : 𝕜 => heatLp p p z v) (heatSector A) := by
  let F (y : V d) := translateLp 𝕜 (-y) v
  have hF : Continuous F := (continuous_translateLp_apply 𝕜 hp v).comp continuous_neg
  have hb (y) : ‖F y‖ ≤ ‖v‖ := (LinearIsometry.norm_map _ _).le
  refine continuousOn_sector (U := fun z => heatLp p p z v) ?_ hF hb ?_ ?_ A
  · intro z hz
    have h := (evolutionOperator_heat (E := E) (d := d)).op_diff (p := p) le_rfl hz
    exact h.continuousAt.clm_apply continuousAt_const
  · rw [heatLp_zero]
    exact Lp.ext (((translateLp_ae 𝕜 (-0) v).trans (by simp)).symm)
  · intro z hz
    have hi := integrable_gaussianKernel (d := d) hz
    refine Lp.ext ((evolutionOperator_heat.op_ae le_rfl hz v).trans ?_)
    rw [evolutionOperator_heat.eq hz]
    refine (lp_integral_eval (f := fun y x => gaussianKernel z y • v (x - y))
      (hi.smul_bdd ‖v‖ hF.aestronglyMeasurable (Eventually.of_forall hb))
      ((hi.1.convolution_integrand (scale 𝕜 E) (Lp.memLp v).aestronglyMeasurable).prod_swap)
      (Eventually.of_forall fun y => ?_)).symm
    simp_rw [sub_eq_add_neg]
    exact (Lp.coeFn_smul _ _).trans ((translateLp_ae 𝕜 (-y) v).const_smul _)

end

/-! ## Complex shifts

We also need spatial shifts of the evolution for analytic smoothing.
Specifically, we show the operator costs are as before up to an extra
exponential factor controlling the cost of the shift, by absorbing an
exponential into part of the Gaussian decay.
-/

section

variable {z : ℂ}

private theorem coord_cost (hz : 0 < z.re) (x : ℝ) (b : ℂ) :
    (-((((x : ℂ) + b) ^ 2 - ((x : ℂ) / 2) ^ 2) / (4 * z))).re ≤ ‖b‖ ^ 2 / z.re := by
  have hn : 0 < ‖z‖ := hz.trans_le (Complex.re_le_norm z)
  have h : (-((2 * (x : ℂ) * b + b ^ 2) / z)).re ≤ (2 * |x| * ‖b‖ + ‖b‖ ^ 2) / ‖z‖ := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_neg, norm_div]
    gcongr
    exact (norm_add_le ..).trans_eq (by simp)
  have he : (-((((x : ℂ) + b) ^ 2 - ((x : ℂ) / 2) ^ 2) / (4 * z))).re =
      (-((2 * (x : ℂ) * b + b ^ 2) / z)).re / 4 - 3 * |x| ^ 2 * z.re / (16 * ‖z‖ ^ 2) := by
    rw [show -((((x : ℂ) + b) ^ 2 - ((x : ℂ) / 2) ^ 2) / (4 * z)) =
        -((2 * (x : ℂ) * b + b ^ 2) / z) / 4 - (3 * x ^ 2 / 16 : ℂ) / z by ring,
      Complex.sub_re, Complex.div_ofNat_re, Complex.div_re _ z, sq_abs]
    congr 1
    simp [sq, Complex.normSq_eq_norm_sq]
    ring
  rw [he]
  refine (sub_le_sub_right (div_le_div_of_nonneg_right h (by norm_num : (0 : ℝ) ≤ 4)) _).trans ?_
  field_simp
  nlinarith only [sq_nonneg (|x| * z.re - 2 * ‖b‖ * ‖z‖),
    sq_nonneg (|x| * z.re), sq_nonneg (‖b‖ * ‖z‖),
    mul_le_mul_of_nonneg_left (Complex.re_le_norm z)
      (by positivity : 0 ≤ ‖b‖ ^ 2 * ‖z‖)]

theorem shift_formula (z : ℂ) (b : C3) (x : R3) :
    gaussShift z b x = pref 3 z * Complex.exp (-(∑ i, ((x i : ℂ) + b i) ^ 2) / (4 * z)) := by
  rw [gaussShift, pref, RCLike.sqrt_complex]
  rfl

private theorem gaussianKernel_formula (z : ℂ) (x : R3) :
    gaussianKernel z x = pref 3 z * Complex.exp (-(∑ i, (x i : ℂ) ^ 2) / (4 * z)) := by
  have h : (‖x‖ : ℂ) ^ 2 = ∑ i, (x i : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, EuclideanSpace.norm_sq_eq]
    simp
  rw [gaussianKernel, pref, Complex.exp_eq_exp_ℂ, ← h]
  rfl

theorem gaussShift_real (z : ℂ) {b : C3} {a : R3} (hb : ∀ i, b i = a i) (x : R3) :
    gaussShift z b x = gaussianKernel z (x + a) := by
  simp_rw [shift_formula, hb, gaussianKernel_formula, PiLp.add_apply, Complex.ofReal_add]

private theorem shift_cost (hz : 0 < z.re) (b : C3) (x : R3) :
    ‖gaussShift z b x‖ ≤
      Real.exp (‖b‖ ^ 2 / z.re) * ‖gaussianKernel z ((1 / 2 : ℝ) • x)‖ := by
  have he (i) : ((((1 / 2 : ℝ) • x) i) : ℂ) = x i / (2 : ℂ) := by simp; ring
  simp_rw [shift_formula, gaussianKernel_formula, he, norm_mul, Complex.norm_exp]
  rw [mul_left_comm _ ‖pref 3 z‖, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
  rw [← sub_le_iff_le_add, ← Complex.sub_re, neg_div, neg_div,
    neg_sub_neg, ← neg_sub, ← sub_div, ← Finset.sum_sub_distrib,
    EuclideanSpace.norm_sq_eq b, Finset.sum_div, Finset.sum_div, ← Finset.sum_neg_distrib,
    Complex.re_sum]
  exact Finset.sum_le_sum fun _ _ => coord_cost hz _ _

private theorem continuous_shift (z : ℂ) (b : C3) : Continuous (gaussShift z b) := by
  unfold gaussShift
  fun_prop

private theorem diff_shift {P : ℂ × C3} (hz : 0 < P.1.re) (x : R3) :
    DifferentiableAt ℂ (fun Q : ℂ × C3 => gaussShift Q.1 Q.2 x) P := by
  change 0 < re P.1 at hz
  have hn := ne_of_re_pos hz
  simp_rw [shift_formula]
  refine (((hasDerivAt_pref 3 hz).differentiableAt).comp P differentiableAt_fst).mul ?_
  apply DifferentiableAt.cexp
  simp_rw [div_eq_mul_inv]
  fun_prop (disch := simp [hn])

private theorem half_weight {d : ℕ} (a : ℝ) (x : V d) {n : ℝ} (hn : 0 ≤ n) :
    weight n (a • ((1 / 2 : ℝ) • x)) ≤ 2 ^ n * weight n (a • x) := by
  apply weight_compare hn (by norm_num)
  rw [smul_comm a, norm_smul (1 / 2 : ℝ), Real.norm_of_nonneg (by norm_num)]
  linarith

private theorem envelope_shift (A : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ {z : ℂ},
    0 < re z → z ∈ heatSector A → ∀ b : C3,
    Envelope (re z) 0 ((3 : ℕ) + 1) (gaussShift z b) (C * Real.exp (‖b‖ ^ 2 / re z)) := by
  obtain ⟨B, hB, h⟩ := (solution_gaussianKernel (𝕜 := ℂ) 3).envelope A
  refine ⟨B * 2 ^ (((3 : ℕ) : ℝ) + 1), by positivity, fun {z} hz hs b => ⟨hz,
    by positivity, fun x => (shift_cost hz b x).trans ?_⟩⟩
  refine (mul_le_mul_of_nonneg_left (((h hz hs).bound _).trans
    (mul_le_mul_of_nonneg_left (half_weight _ x (by positivity)) (by positivity)))
    (Real.exp_pos _).le).trans_eq ?_
  change Real.exp (‖b‖ ^ 2 / re z) * _ = _
  ring

variable {r : ℝ≥0∞}

theorem memLp_shift (hz : 0 < re z) (b : C3) (hr : 1 ≤ r) :
    MemLp (gaussShift z b) r volume := by
  obtain ⟨A, -, ha⟩ := eventually_sector hz
  obtain ⟨_, -, h⟩ := envelope_shift A
  exact (h hz ha.self_of_nhds b).memLp (decay_exp 3 hr) (continuous_shift z b)

private theorem Envelope.increase {d : ℕ} {E : Type} [NormedAddCommGroup E]
    {f : V d → E} {t m n C D : ℝ} (h : Envelope t m n f C) (hle : C ≤ D) :
    Envelope t m n f D :=
  ⟨h.pos, h.nonneg.trans hle, fun x => (h.bound x).trans <|
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (by positivity)) (weight_pos ..).le⟩

theorem diff_shift_lp [Fact (1 ≤ r)] (hz : 0 < re z) (b : C3) :
    DifferentiableAt ℂ (fun P : ℂ × C3 => asLp r (gaussShift P.1 P.2)) (z, b) := by
  obtain ⟨A, -, ha⟩ := eventually_sector hz
  obtain ⟨C, -, h⟩ := envelope_shift A
  obtain ⟨D, hD⟩ := exists_gt (C * Real.exp (‖b‖ ^ 2 / re z))
  have hr : ContinuousAt (fun P : ℂ × C3 => re P.1) (z, b) :=
    (RCLike.continuous_re.comp continuous_fst).continuousAt
  have hz' := (continuous_fst.tendsto (z, b)).eventually (eventually_re_pos hz)
  have he : ∀ᶠ P : ℂ × C3 in 𝓝 (z, b),
      Envelope (re P.1) 0 ((3 : ℕ) + 1) (gaussShift P.1 P.2) D := by
    have hc : ContinuousAt (fun P : ℂ × C3 => C * Real.exp (‖P.2‖ ^ 2 / re P.1)) (z, b) :=
      continuousAt_const.mul (((continuous_snd.norm.continuousAt.pow _).div
        hr hz.ne').rexp)
    filter_upwards [hz', (continuous_fst.tendsto _).eventually ha, hc.eventually
      (gt_mem_nhds hD)] with P hz hs hd
    exact (h hz hs P.2).increase (le_of_lt hd)
  obtain ⟨B, hb⟩ := eventually_weight_of_envelope (by positivity) hz
    hr he
  refine differentiableAt_lp (f := fun P => gaussShift P.1 P.2)
    ((memLp_weight (decay_exp 3 Fact.out)).const_mul B) ?_
  filter_upwards [hz', hb] with P hz hb
  exact ⟨asLp_ae (memLp_shift hz P.2 Fact.out), fun x => ⟨diff_shift hz x, hb x⟩⟩

/-! ## The shifted operators -/

variable {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem shiftConv (hz : 0 < re z) (b : C3) :
    Conv (fun f => convolution (gaussShift z b) f (scale ℂ E) volume)
      (gaussShift z b) (scale ℂ E) :=
  ⟨memLp_shift hz b, fun _ => rfl⟩

theorem norm_heatShiftLp_le (hpq : p ≤ q) (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {z : ℂ}, 0 < re z → z ∈ heatSector A → ∀ b,
      ‖heatShiftLp (E := E) p q z b‖ ≤ C * Real.exp (C * ‖b‖ ^ 2 / re z)
        * re z ^ heatGain 3 p q := by
  obtain ⟨r, hr⟩ := YoungTriple.exists_left Fact.out hpq
  have : Fact (1 ≤ r) := ⟨hr.le_left⟩
  obtain ⟨B, hB, hb⟩ := envelope_shift A
  let D := B * decayCost 3 ((3 : ℕ) + 1) r
  have hD : 0 < D := mul_pos hB (decayCost_pos ..)
  refine ⟨D + 1, by positivity, fun {z} hz hs b => ?_⟩
  refine ((shiftConv hz b).op_norm_le hr).trans ((mul_le_of_le_one_left
    (norm_nonneg _) ContinuousLinearMap.opNorm_lsmul_le).trans ?_)
  refine ((hb hz hs b).lp_le (continuous_shift z b)).trans ?_
  rw [mul_right_comm B, decayPower_eq 3 0 hr, zero_div, sub_zero]
  change D * _ * _ ≤ _
  gcongr
  · exact le_add_of_nonneg_right zero_le_one
  · exact le_mul_of_one_le_left (sq_nonneg _) (le_add_of_nonneg_left hD.le)

theorem differentiableAt_heatShiftLp (hpq : p ≤ q) (hz : 0 < re z) (b : C3) :
    DifferentiableAt ℂ (Function.uncurry (heatShiftLp (E := E) p q)) (z, b) :=
  Conv.op_diff hpq
    (((continuous_fst.tendsto _).eventually (eventually_re_pos hz)).mono
      fun P h => shiftConv (E := E) h P.2)
    (fun _ _ => diff_shift_lp hz b)

theorem heatShiftLp_real (hpq : p ≤ q) (hz : 0 < re z) (a : R3)
    {b : C3} (hb : ∀ i, b i = a i) (v : Leb p E) :
    heatShiftLp p q z b v = translateLp ℂ a (heatLp p q z v) :=
  (shiftConv hz b).shifted (evolutionOperator_heat.conv hz) hpq (gaussShift_real z hb) v

end

end KernelOperators

open KernelOperators
open scoped FastOseen

/-! ## Heat and Stokes API -/

export KernelOperators (heatLp_zero norm_heatLp_real_le continuousOn_heatLp_apply
  norm_heatShiftLp_le differentiableAt_heatShiftLp heatShiftLp_real)

variable {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]

section

variable (hpq : p ≤ q)

variable {d : ℕ} {𝕜 E : Type} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
  {z w : 𝕜}

include hpq

theorem heatLp_ae (hz : 0 < re z) (f : Space d p E) :
    heatLp p q z f =ᵐ[(volume : Measure (V d))] heat z f :=
  evolutionOperator_heat.op_ae hpq hz f

theorem solenoidal_heatLp (hz : 0 < re z) {f : Space d p (V d 𝕜)} (hf : Solenoidal f) :
    Solenoidal (heatLp p q z f) :=
  (Solenoidal.heat hf hz Fact.out (Lp.memLp f)).congr (heatLp_ae hpq hz f).symm

theorem norm_heatLp_le (A : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ {z : 𝕜}, 0 < re z → z ∈ heatSector A →
      ‖heatLp (d := d) (E := E) p q z‖ ≤ C * re z ^ heatGain d p q := by
  simpa only [zero_div, sub_zero] using!
    (evolutionOperator_heat (d := d) (𝕜 := 𝕜) (E := E)).op_bound hpq A

theorem differentiableAt_heatLp (hz : 0 < re z) :
    DifferentiableAt 𝕜 (heatLp (d := d) (E := E) p q) z :=
  evolutionOperator_heat.op_diff hpq hz

theorem heatLp_heatLp [CompleteSpace E] (hqr : q ≤ r)
    (hz : 0 < re z) (hw : 0 < re w) (f : Space d p E) :
    heatLp q r z (heatLp p q w f) = heatLp p r (z + w) f :=
  evolutionOperator_heat.op_shift hpq hqr hz hw f

theorem stokesLp_ae (hz : 0 < re z) (f : Leb p (Mat 3 3 𝕜)) :
    stokesLp p q z f =ᵐ[volume] stokes z f :=
  (evolutionOperator_stokes 𝕜).op_ae hpq hz f

theorem solenoidal_stokesLp (hz : 0 < re z) (f : Leb p (Mat 3 3 𝕜)) :
    Solenoidal (stokesLp p q z f) := by
  refine Solenoidal.congr ?_ (stokesLp_ae hpq hz f).symm
  have hd := contDiff_stokes hz Fact.out (Lp.memLp f)
  exact (solenoidal_iff_coordDivergence (hd.of_le (by simp))).mpr (KernelOperators.coordDivergence_stokes hz Fact.out (Lp.memLp f))

theorem norm_stokesLp_le (A : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ {z : 𝕜}, 0 < re z → z ∈ heatSector A →
      ‖stokesLp p q z‖ ≤ C * re z ^ (heatGain 3 p q - 1 / 2) :=
  (evolutionOperator_stokes 𝕜).op_bound hpq A

theorem differentiableAt_stokesLp (hz : 0 < re z) :
    DifferentiableAt 𝕜 (stokesLp p q) z :=
  (evolutionOperator_stokes 𝕜).op_diff hpq hz

theorem heatLp_stokesLp (hqr : q ≤ r)
    (hz : 0 < re z) (hw : 0 < re w) (f : Leb p (Mat 3 3 𝕜)) :
    heatLp q r z (stokesLp p q w f) = stokesLp p r (z + w) f :=
  (evolutionOperator_stokes 𝕜).op_shift hpq hqr hz hw f

theorem stokesLp_translate (hz : 0 < re z) (a : R3) (f : Leb p (Mat 3 3 𝕜)) :
    stokesLp p q z (translateLp 𝕜 a f) = translateLp 𝕜 a (stokesLp p q z f) :=
  ((evolutionOperator_stokes 𝕜).conv hz).translate hpq a f

theorem heatLp_ofReal {t : ℝ} (ht : 0 < t)
    {f : Leb p R3} {g : Leb p (V 3 𝕜)}
    (h : g =ᵐ[volume] fun x => ofRealVec 𝕜 (f x)) :
    heatLp p q (t : 𝕜) g =ᵐ[volume] fun x => ofRealVec 𝕜 (heatLp p q t f x) := by
  refine evolutionOperator_heat.op_ofReal evolutionOperator_heat hpq ht
    (ofRealVec 𝕜) (ofRealVec 𝕜) ?_ h
  intro x v
  change gaussianKernel (t : 𝕜) x • _ = ofRealVec 𝕜 (gaussianKernel t x • v)
  rw [gaussianKernel_ofReal ht, ← RCLike.algebraMap_eq_ofReal, algebraMap_smul, map_smul]

theorem stokesLp_ofReal {t : ℝ} (ht : 0 < t)
    {f : Leb p (Mat 3 3)} {g : Leb p (Mat 3 3 𝕜)}
    (h : g =ᵐ[volume] fun x => ofRealMat 𝕜 (f x)) :
    stokesLp p q (t : 𝕜) g =ᵐ[volume] fun x => ofRealVec 𝕜 (stokesLp p q t f x) :=
  (evolutionOperator_stokes 𝕜).op_ofReal
    (evolutionOperator_stokes ℝ) hpq ht (ofRealMat 𝕜) (ofRealVec 𝕜)
    (oseen_ofReal ht) h

end

/-! ## Shifted Stokes -/

variable {z : ℂ}

private theorem re_half (z : ℂ) : re (z / 2) = re z / 2 :=
  Complex.div_ofNat_re ..

private theorem pos_half (hz : 0 < re z) : 0 < re (z / 2) := by
  rw [re_half]
  exact half_pos hz

theorem stokesShiftLp_real (hpq : p ≤ q) (hz : 0 < re z) (a : R3)
    {b : C3} (hb : ∀ i, b i = a i) (v : Leb p (Mat 3 3 ℂ)) :
    stokesShiftLp p q z b v = translateLp ℂ a (stokesLp p q z v) := by
  rw [stokesShiftLp, ContinuousLinearMap.comp_apply, heatShiftLp_real le_rfl (pos_half hz) a hb,
    heatLp_stokesLp hpq le_rfl (pos_half hz) (pos_half hz), add_halves]

theorem differentiableAt_stokesShiftLp (hpq : p ≤ q) (hz : 0 < re z) (b : C3) :
    DifferentiableAt ℂ (Function.uncurry (stokesShiftLp p q)) (z, b) := by
  have d : DifferentiableAt ℂ (fun P : ℂ × C3 => P.1 / 2) (z, b) := by fun_prop
  have h₁ := (differentiableAt_heatShiftLp (E := C3) (le_refl q) (pos_half hz) b).comp
    (z, b) (d.prodMk differentiableAt_snd)
  have h₂ := (differentiableAt_stokesLp hpq (pos_half hz)).comp (z, b) d
  exact h₁.clm_comp h₂

private theorem stokesShiftCost {t B D s r : ℝ} (ht : 0 < t) (hB : 0 < B) (hD : 0 < D) :
    let C := 2 * B + B * D * 2 ^ (-s)
    B * Real.exp (B * r ^ 2 / (t / 2)) * (D * (t / 2) ^ s) ≤
      C * Real.exp (C * r ^ 2 / t) * t ^ s := by
  intro C
  calc
    _ = B * D * 2 ^ (-s) * Real.exp (2 * B * r ^ 2 / t) * t ^ s := by
      rw [Real.div_rpow ht.le (by norm_num), Real.rpow_neg (by norm_num)]
      ring_nf
    _ ≤ _ := by
      gcongr
      · exact le_add_of_nonneg_left (by positivity)
      · exact le_add_of_nonneg_right (by positivity)

theorem norm_stokesShiftLp_le (hpq : p ≤ q) (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {z : ℂ}, 0 < re z → z ∈ heatSector A → ∀ b,
      ‖stokesShiftLp p q z b‖ ≤ C * Real.exp (C * ‖b‖ ^ 2 / re z)
        * re z ^ (heatGain 3 p q - 1 / 2) := by
  obtain ⟨B, hB, hb⟩ := norm_heatShiftLp_le (E := C3) (le_refl q) A
  obtain ⟨D, hD, hd⟩ := norm_stokesLp_le (𝕜 := ℂ) hpq A
  refine ⟨2 * B + B * D * 2 ^ (-(heatGain 3 p q - 1 / 2)), by positivity, fun {z} hz hs b => ?_⟩
  have hs' : z / 2 ∈ heatSector A := by
    rw [show z / 2 = (1 / 2 : ℝ) • z by simp [Complex.real_smul]; ring]
    exact sector_smul (by norm_num) hs
  simp only [heatGain_self, Real.rpow_zero, mul_one] at hb
  refine (ContinuousLinearMap.opNorm_comp_le ..).trans
    ((mul_le_mul (hb (pos_half hz) hs' b) (hd (pos_half hz) hs')
      (norm_nonneg _) (by positivity)).trans ?_)
  rw [re_half]
  exact stokesShiftCost hz hB hD

end HeatKernel

end

end OAI.Analysis
