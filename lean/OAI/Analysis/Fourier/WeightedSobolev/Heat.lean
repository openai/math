module

public import OAI.Analysis.Fourier.WeightedSobolev.Derivative

/-!
# Heat semigroup

Gaussian symbol estimates, continuity and derivatives. For strong
continuity use dominated convergence; for derivatives use the pointwise
criterion on the frequency side.
-/

open OAI.Analysis.HeatKernel OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.Analysis.Fourier

@[expose] public noncomputable section
open _root_.MeasureTheory Filter
open scoped Real RealInnerProductSpace Topology

namespace WeightedSobolev.HartleySpace

open scoped FastNormed FastVector FastLp FastSob
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {w v : Weight} {s t : ℝ}

namespace Growth

private theorem poly (n : ℕ) (ht : 0 < t) :
    ∀ᶠ x : ℝ in atTop, Real.sqrt (1 + x ^ 2) ^ n ≤ Real.exp (t * x) := by
  filter_upwards [eventually_ge_atTop 2,
    (isLittleO_rpow_exp_pos_mul_atTop ((2 * n : ℕ) : ℝ) ht).bound one_pos] with x hx h
  rw [one_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.rpow_natCast, pow_mul] at h
  refine le_trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) ?_ n) ((Real.le_norm_self _).trans h)
  exact Real.sqrt_le_iff.mpr ⟨sq_nonneg _, by nlinarith [sq_nonneg (x ^ 2 - 2)]⟩

private theorem power (ht : 0 < t) {a b r : ℝ} (h : a < b ∨ r = 0) :
    ∀ᶠ x : ℝ in atTop, r * x ^ a ≤ t * x ^ b := by
  rcases h with h | rfl
  · filter_upwards [eventually_gt_atTop 0,
      (tendsto_rpow_atTop (sub_pos.mpr h)).eventually (eventually_ge_atTop (r / t))] with x hx h
    rwa [Real.rpow_sub hx, div_le_div_iff₀ ht (by positivity), mul_comm _ t] at h
  · filter_upwards [eventually_ge_atTop 0] with x hx
    rw [zero_mul]
    positivity

/-- Any superlinear exponential dominates all the weights; a linear
exponential suffices when the Gevrey power is sublinear. -/
theorem weight (w : Weight) (ht : 0 < t) {d : ℝ} (hd : 1 ≤ d)
    (h : w.sigma < d ∨ w.rho = 0) :
    ∃ C, 0 ≤ C ∧ ∀ ξ, w ξ ≤ C * Real.exp (t * angularFrequency ξ ^ d) := by
  let f (x : ℝ) := Real.sqrt (1 + x ^ 2) ^ w.order * Real.exp (w.rho * x ^ w.sigma)
  let g (x : ℝ) := Real.exp (t * x ^ d)
  have he : ∀ᶠ x in atTop, f x ≤ g x := by
    filter_upwards [poly w.order (half_pos ht), power (half_pos ht) h, eventually_ge_atTop 1]
      with x hp he hx
    refine (mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hx' : x ≤ x ^ d := (Real.rpow_one x).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hx hd)
    linarith [mul_le_mul_of_nonneg_left hx' (half_pos ht).le]
  obtain ⟨R, hR⟩ := eventually_atTop.mp he
  have hσ := w.sigma_pos.le
  have hc : Continuous f := by unfold f; fun_prop (disch := aesop)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := R)).bddAbove_image hc.continuousOn
  refine ⟨max C 1, zero_le_one.trans (le_max_right ..), fun ξ => ?_⟩
  have hg := angularFrequency_nn ξ
  rcases le_total R (angularFrequency ξ) with hr | hr
  · exact (hR _ hr).trans (le_mul_of_one_le_left (Real.exp_pos _).le (le_max_right ..))
  · exact (hC ⟨_, ⟨hg, hr⟩, rfl⟩).trans ((le_max_left ..).trans (le_mul_of_one_le_right
      (zero_le_one.trans (le_max_right ..)) (Real.one_le_exp (by positivity))))

end Growth

theorem ae_ne_zero : ∀ᵐ ξ : R3, ξ ≠ 0 := by simp [ae_iff]

namespace Diffusion

/-! ## Heat estimates and laws -/

theorem symbol (t) (ξ) : heatSymbol t ξ = Real.exp (-(t * angularFrequency ξ ^ 2)) := by
  rw [← neg_mul]
  rfl

theorem meas (t) : AEStronglyMeasurable (heatSymbol t) volume :=
  Continuous.aestronglyMeasurable (by unfold heatSymbol; fun_prop)

theorem nonneg (t) (ξ) : 0 ≤ heatSymbol t ξ := (Real.exp_pos _).le

theorem abs_symbol (t) (ξ) : |heatSymbol t ξ| = heatSymbol t ξ :=
  abs_of_nonneg (nonneg ..)

theorem unit (ξ) : heatSymbol 0 ξ = 1 := by simp [symbol]

theorem add (s t) (ξ) : heatSymbol (s + t) ξ = heatSymbol s ξ * heatSymbol t ξ := by
  rw [symbol, symbol, symbol, add_mul, neg_add, Real.exp_add]

theorem neg (t) (ξ) : heatSymbol t (-ξ) = heatSymbol t ξ := by
  rw [symbol, symbol, angularFrequency_neg]

theorem scale {r : ℝ} (hr : 0 ≤ r) (t) (ξ) :
    heatSymbol t (r • ξ) = heatSymbol (t * r ^ 2) ξ := by
  rw [symbol, symbol, angularFrequency_smul hr, mul_pow, mul_assoc]

theorem mono (h : s ≤ t) (ξ) : heatSymbol t ξ ≤ heatSymbol s ξ := by
  rw [symbol, symbol, Real.exp_le_exp, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_right h (sq_nonneg _)

theorem contract (ht : 0 ≤ t) (ξ) : heatSymbol t ξ ≤ 1 :=
  (mono ht ξ).trans_eq (unit ξ)

theorem contract_bound (h : v ≤ w) (ht : 0 ≤ t) :
    SBound w v (heatSymbol t) 1 := by
  refine ⟨meas t, fun ξ => ?_⟩
  rw [one_mul, abs_symbol]
  exact (mul_le_of_le_one_right (v.pos ξ).le (contract ht ξ)).trans (Weight.le_def.mp h ξ)

theorem smooth_bound (v : Weight) (ht : 0 < t) :
    ∃ C, 0 ≤ C ∧ ∀ ξ, v ξ * heatSymbol t ξ ≤ C := by
  obtain ⟨C, hC, h⟩ := Growth.weight v ht (d := 2) (by norm_num)
    (.inl (v.sigma_le_one.trans_lt (by norm_num)))
  refine ⟨_, hC, fun ξ => ?_⟩
  rw [symbol, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  simpa only [Real.rpow_two] using h ξ

/-- Smoothing into *arbitrary* weight strictly after time zero. -/
theorem bound (ht : 0 ≤ t) (h : t = 0 → v ≤ w) :
    ∃ C, SBound w v (heatSymbol t) C := by
  rcases ht.eq_or_lt with rfl | ht
  · exact ⟨_, contract_bound (h rfl) le_rfl⟩
  obtain ⟨C, hC, hb⟩ := smooth_bound v ht
  refine ⟨C, meas t, fun ξ => ?_⟩
  rw [abs_symbol]
  exact (hb ξ).trans (le_mul_of_one_le_right hC (w.one_le ξ))

theorem deriv (t) (ξ) :
    HasDerivAt (fun s => heatSymbol s ξ)
      (Derivative.lapSym ξ * heatSymbol t ξ) t := by
  simp only [symbol, Derivative.lapSym]
  rw [mul_comm]
  simpa only [one_mul, Pi.neg_apply] using ((hasDerivAt_id' t).mul_const
    (angularFrequency ξ ^ 2)).neg.exp

theorem coordLaplacian_bound (ht : 0 < t) (ξ) :
    angularFrequency ξ ^ 2 * heatSymbol t ξ ≤ t⁻¹ := by
  rw [← one_div, le_div_iff₀ ht, mul_comm _ t, ← mul_assoc, symbol]
  exact (Real.mul_exp_neg_le_exp_neg_one _).trans
    (Real.exp_le_one_iff.mpr (by norm_num))


/-- Explicit constant for later Stokes bound. -/
theorem grad_bound (ht : 0 < t) (ξ) :
    heatSymbol t ξ * angularFrequency ξ ≤ (Real.sqrt t)⁻¹ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [inv_pow, Real.sq_sqrt ht.le, mul_pow, mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) (coordLaplacian_bound ht ξ)
  exact pow_le_of_le_one (nonneg ..) (contract ht.le ξ) two_ne_zero

theorem diff {a} (hs : a ≤ s) (ht : a ≤ t) (ξ) :
    |heatSymbol t ξ - heatSymbol s ξ| ≤ |t - s| * (angularFrequency ξ ^ 2 * heatSymbol a ξ) := by
  rw [mul_comm]
  refine (convex_Ici a).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r _ => (deriv r ξ).hasDerivWithinAt) (fun r hr => ?_) hs ht
  rw [Real.norm_eq_abs, abs_mul, abs_symbol, Derivative.lapSym, abs_neg, abs_sq]
  exact mul_le_mul_of_nonneg_left (mono hr ξ) (sq_nonneg _)

theorem loss_sqrt (ht : 0 ≤ t) (ξ) :
    |heatSymbol t ξ - 1| ≤ Real.sqrt t * angularFrequency ξ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (angularFrequency_nn ξ))
  rw [mul_pow, Real.sq_sqrt ht]
  refine le_trans (pow_le_of_le_one (abs_nonneg _) ?_ two_ne_zero) ?_
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (contract ht ξ))]
    exact sub_le_self _ (nonneg ..)
  · simpa only [unit, sub_zero, mul_one, abs_of_nonneg ht] using diff le_rfl ht ξ

theorem diff_norm {m n : R3 → ℝ} {f : HartleySpace w E} {g g' : HartleySpace v E} {C : ℝ}
    (hg : HasHartleyTransform g (fun ξ => m ξ • f.hartleyTransform ξ))
    (hg' : HasHartleyTransform g' (fun ξ => n ξ • f.hartleyTransform ξ))
    (h : ∀ ξ, v ξ * |m ξ - n ξ| ≤ C * w ξ) :
    ‖g - g'‖ ≤ C * ‖f‖ := by
  refine (hg.sub hg').norm_le f.hasHart (fun ξ => ?_)
  rw [← sub_smul, norm_smul, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h ξ) (norm_nonneg _)

end Diffusion

open Diffusion

namespace HasHartleyTransform
variable {f : HartleySpace w E} {φ : R3 → E}

theorem heatTo (hf : HasHartleyTransform f φ) (ht : 0 ≤ t) (h : t = 0 → v ≤ w) :
    HasHartleyTransform (heatTo v t f) (fun ξ => heatSymbol t ξ • φ ξ) := by
  obtain ⟨_, hb⟩ := bound ht h
  exact hb.has hf

theorem heat (hf : HasHartleyTransform f φ) (ht : 0 ≤ t) :
    HasHartleyTransform (HartleySpace.heat t f) (fun ξ => heatSymbol t ξ • φ ξ) :=
  hf.heatTo ht (fun _ => le_rfl)

end HasHartleyTransform

theorem norm_heat_le (ht : 0 ≤ t) (f : HartleySpace w E) : ‖HartleySpace.heat t f‖ ≤ ‖f‖ :=
  (contract_bound le_rfl ht).norm_le f

/-- `1/2` Hölder at time zero, losing just one derivative. -/
theorem norm_heatTo_sub_le (w : Weight) (ht : 0 ≤ t) (f : HartleySpace (w.up 1) E) :
    ‖heatTo w t f - toWeight w f‖ ≤ Real.sqrt t * ‖f‖ := by
  refine diff_norm (n := fun _ => 1) (f.hasHart.heatTo ht (fun _ => w.le_up 1))
    ((f.hasHart.toWeight (w.le_up 1)).congr fun _ => (one_smul ..).symm) (fun ξ => ?_)
  refine (mul_le_mul_of_nonneg_left (loss_sqrt ht ξ) (w.pos ξ).le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (weight_angularFrequency le_rfl ξ) (Real.sqrt_nonneg _)

theorem heatTo_smul (ht : 0 ≤ t) (h : t = 0 → v ≤ w)
    {𝕜 : Type} [RCLike 𝕜] [NormedSpace 𝕜 E] (c : 𝕜) (f : HartleySpace w E) :
    heatTo v t (c • f) = c • heatTo v t f := by
  obtain ⟨_, hb⟩ := bound ht h
  exact hb.smul c f

theorem heatTo_zero (h : v ≤ w) (f : HartleySpace w E) : heatTo v 0 f = toWeight v f :=
  (f.hasHart.heatTo le_rfl (fun _ => h)).eq (f.hasHart.toWeight h)
    fun ξ => by rw [unit, one_smul]

theorem heatTo_add {u : Weight} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h : s = 0 → u ≤ v) (h' : t = 0 → v ≤ w) (f : HartleySpace w E) :
    heatTo u (s + t) f = heatTo u s (heatTo v t f) := by
  have he : s + t = 0 → u ≤ w := by
    rw [add_eq_zero_iff_of_nonneg hs ht]
    exact fun e => (h e.1).trans (h' e.2)
  exact (f.hasHart.heatTo (add_nonneg hs ht) he).eq ((f.hasHart.heatTo ht h').heatTo hs h)
    fun ξ => by rw [Diffusion.add, mul_smul]

theorem heat_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (f : HartleySpace w E) :
    HartleySpace.heat (s + t) f = HartleySpace.heat s (HartleySpace.heat t f) :=
  heatTo_add hs ht (fun _ => le_rfl) (fun _ => le_rfl) f

theorem heat_zero (f : HartleySpace w E) : HartleySpace.heat 0 f = f :=
  (f.hasHart.heat le_rfl).eq f.hasHart fun ξ => by rw [unit, one_smul]

namespace Diffusion

/-! ## Lipschitz away from zero -/

variable {a C : ℝ}

theorem heat_lip (ha : 0 < a)
    (h : ∀ ξ, v ξ * (angularFrequency ξ ^ 2 * heatSymbol a ξ) ≤ C * w ξ)
    (hs : a ≤ s) (ht : a ≤ t) (f : HartleySpace w E) :
    ‖heatTo v t f - heatTo v s f‖ ≤ (|t - s| * C) * ‖f‖ := by
  have hrep {r} (hr : a ≤ r) := f.hasHart.heatTo (v := v) (ha.trans_le hr).le
    (fun e => ((ha.trans_le hr).ne' e).elim)
  refine diff_norm (hrep ht) (hrep hs) (fun ξ => ?_)
  refine (mul_le_mul_of_nonneg_left (diff hs ht ξ) (v.pos ξ).le).trans ?_
  rw [mul_left_comm, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h ξ) (abs_nonneg _)

end Diffusion

theorem norm_heat_lipschitz (hs : 0 < s) (ht : s ≤ t) (f : HartleySpace w E) :
    ‖HartleySpace.heat t f - HartleySpace.heat s f‖ ≤ (t - s) / s * ‖f‖ := by
  rw [div_eq_mul_inv, ← abs_of_nonneg (sub_nonneg.mpr ht)]
  exact heat_lip hs (fun ξ => (mul_le_mul_of_nonneg_left (coordLaplacian_bound hs ξ)
    (w.pos ξ).le).trans_eq (mul_comm ..)) le_rfl ht f

/-- Between any pair of weights, **operator norm** continuity on positive times. -/
theorem continuousOn_heatTo (v w : Weight) :
    ContinuousOn (fun t => heatTo (w := w) (E := E) v t) (Set.Ioi 0) := by
  intro s hs
  obtain ⟨a, ha, has⟩ := exists_between (show 0 < s from hs)
  obtain ⟨C, hC, hb⟩ := smooth_bound (v.up 2) ha
  have h (ξ) : v ξ * (angularFrequency ξ ^ 2 * heatSymbol a ξ) ≤ C * w ξ := by
    rw [← mul_assoc]
    exact ((mul_le_mul_of_nonneg_right (weight_angularFrequency_pow le_rfl ξ) (nonneg ..)).trans
      (hb ξ)).trans (le_mul_of_one_le_right hC (w.one_le ξ))
  suffices hl : LipschitzOnWith ⟨C, hC⟩ (fun t => heatTo (w := w) (E := E) v t) (Set.Ici a) from
    (hl.continuousOn.continuousAt (Ici_mem_nhds has)).continuousWithinAt
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [dist_eq_norm, Real.dist_eq, mul_comm]
  exact ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (abs_nonneg _) hC)
    (heat_lip ha h hy hx)

/-! ## Strong continuity and decay -/

namespace Diffusion

private theorem limit {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {T : ι → ℝ}
    (h : v ≤ w) (hT : ∀ᶠ i in l, 0 ≤ T i)
    {f : HartleySpace w E}
    {m : R3 → ℝ} (hm : ∀ ξ, ξ ≠ 0 → Tendsto (fun i => heatSymbol (T i) ξ) l (𝓝 (m ξ)))
    {g : HartleySpace v E} (hg : HasHartleyTransform g (fun ξ => m ξ • f.hartleyTransform ξ)) :
    Tendsto (fun i => heatTo v (T i) f) l (𝓝 g) := by
  refine tendsto_of_hartleyTransform _ (fun ξ => ‖f.hartleyTransform ξ‖)
    (hT.mono fun _ ht => f.hasHart.heatTo ht (fun _ => h)) ?_ ?_ ?_
  · simpa only [norm_weight] using (f.hasHart.toWeight h).memLp.norm
  · exact hT.mono fun i ht => Eventually.of_forall fun ξ => by
      rw [norm_smul, Real.norm_eq_abs, abs_symbol]
      exact mul_le_of_le_one_left (norm_nonneg _) (contract ht ξ)
  · filter_upwards [hg.ae, ae_ne_zero] with ξ e h
    rw [e]
    exact (hm ξ h).smul tendsto_const_nhds

end Diffusion

set_option backward.isDefEq.respectTransparency false in
/-- Strong continuity (in fact jointly in `t,f`) including time zero. -/
theorem continuousOn_heatTo_apply (h : v ≤ w) :
    ContinuousOn (fun p : ℝ × HartleySpace w E => heatTo v p.1 p.2) {p | 0 ≤ p.1} := by
  intro p hp
  refine tendsto_clm_dense 1 (eventually_mem_nhdsWithin.mono fun _ ht => (contract_bound h ht).norm)
    dense_univ (fun f _ => ?_) continuous_snd.continuousWithinAt
  refine limit h eventually_mem_nhdsWithin
    (m := heatSymbol p.1) (fun ξ _ => ?_) (f.hasHart.heatTo hp (fun _ => h))
  exact (Diffusion.deriv p.1 ξ).continuousAt.tendsto.comp continuous_fst.continuousWithinAt

theorem continuousOn_heat {α : Type*} [TopologicalSpace α] {S : Set α} {r : α → ℝ}
    {f : α → HartleySpace w E} (hr : ContinuousOn r S) (hf : ContinuousOn f S)
    (hr₀ : ∀ a ∈ S, 0 ≤ r a) :
    ContinuousOn (fun a => HartleySpace.heat (r a) (f a)) S :=
  (continuousOn_heatTo_apply le_rfl).comp
    (f := fun a => (r a, f a)) (hr.prodMk hf) fun a => hr₀ a

theorem continuousOn_heat_const (f : HartleySpace w E) :
    ContinuousOn (fun t => HartleySpace.heat t f) (Set.Ici 0) :=
  continuousOn_heat continuousOn_id continuousOn_const (fun _ h => h)

theorem heat_limit (f : HartleySpace w E) :
    Tendsto (fun t => HartleySpace.heat t f) (𝓝[>] 0) (𝓝 f) := by
  have := continuousOn_heat_const f (x := 0) Set.self_mem_Ici
  rw [ContinuousWithinAt, heat_zero] at this
  exact this.mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)

/-- Strong decay as `t → ∞` (no uniform rate). -/
theorem tendsto_heat_zero (f : HartleySpace w E) :
    Tendsto (fun t => HartleySpace.heat t f) atTop (𝓝 0) := by
  refine limit le_rfl (eventually_ge_atTop 0) (m := fun _ => 0)
    (fun ξ h => ?_) (HasHartleyTransform.zero.congr fun _ => (zero_smul ..).symm)
  have hr : 0 < angularFrequency ξ := mul_pos (by positivity) (norm_pos_iff.mpr h)
  simp only [symbol]
  exact Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const (pow_pos hr 2)))

theorem heat_coe_eq (u v : Weight) (ht : 0 < t) (f : HartleySpace w E) :
    (heatTo u t f : R3 → E) = heatTo v t f :=
  (f.hasHart.heatTo ht.le (fun e => (ht.ne' e).elim)).coe_eq
    (f.hasHart.heatTo ht.le (fun e => (ht.ne' e).elim))

open scoped ContDiff in
theorem smooth_heat [FiniteDimensional ℝ E] (ht : 0 < t) (f : HartleySpace w E) :
    ContDiff ℝ ∞ (HartleySpace.heat t f) := by
  refine contDiff_infty.mpr fun n => ?_
  rw [HartleySpace.heat, heat_coe_eq w (.polynomial (n + 2)) ht]
  exact HartleySpace.contDiff le_rfl _

/-! ## Heat equation -/

variable [CompleteSpace E]

private theorem derivative_within_heat (f : HartleySpace w E)
    {I : Set ℝ} (hi : I.OrdConnected) (hi' : ∀ s ∈ I, 0 ≤ s)
    (h : 0 ∈ I → v ≤ w) {g : ℝ → HartleySpace v E} (hc : ContinuousOn g I)
    (hg : ∀ s ∈ I, HasHartleyTransform (g s)
      (fun ξ => (Derivative.lapSym ξ * heatSymbol s ξ) • f.hartleyTransform ξ))
    (ht : t ∈ I) :
    HasDerivWithinAt (fun s => heatTo v s f) (g t) I t := by
  refine Pointwise.hasDerivWithinAt hartleyTransform hartleyTransform_injective hi hc
    (fun s hs => (f.hasHart.heatTo (hi' s hs) (by rintro rfl; exact h hs)).ae)
    (fun s hs => (hg s hs).ae) (Eventually.of_forall fun ξ => ?_)
    (Eventually.of_forall fun ξ s _ => (Diffusion.deriv s ξ).smul_const _) ht
  exact fun s _ =>
    ((continuousAt_const.mul (Diffusion.deriv s ξ).continuousAt).smul
      continuousAt_const).continuousWithinAt

theorem hasDerivAt_heatTo (v : Weight) (ht : 0 < t) (f : HartleySpace w E) :
    HasDerivAt (fun s => heatTo v s f)
      (HartleySpace.coordLaplacian v (heatTo (v.up 2) t f)) t := by
  refine (derivative_within_heat f (I := Set.Ioi 0) Set.ordConnected_Ioi
    (fun _ h => le_of_lt h) (fun h => False.elim (lt_irrefl (0 : ℝ) h))
    (g := fun s => HartleySpace.coordLaplacian v (heatTo (v.up 2) s f)) ?_ ?_ ht).hasDerivAt
      (lt_mem_nhds ht)
  · exact (HartleySpace.coordLaplacian v).continuous.comp_continuousOn
      ((continuousOn_heatTo _ _).clm_apply continuousOn_const)
  · intro s (hs : 0 < s)
    exact ((f.hasHart.heatTo hs.le (fun e => (hs.ne' e).elim)).coordLaplacian le_rfl).congr
      fun ξ => (mul_smul (Derivative.lapSym ξ) _ _).symm

/-- Heat equation up to zero, given two spare orders on the input. -/
theorem hasDerivWithinAt_heatTo (h : v.up 2 ≤ w) (ht : 0 ≤ t) (f : HartleySpace w E) :
    HasDerivWithinAt (fun s => heatTo v s f)
      (HartleySpace.heat t (HartleySpace.coordLaplacian v f)) (Set.Ici 0) t := by
  refine derivative_within_heat f Set.ordConnected_Ici (fun _ h => h)
    (fun _ => (v.le_up 2).trans h)
    (g := fun s => HartleySpace.heat s (HartleySpace.coordLaplacian v f)) ?_ ?_ ht
  · exact continuousOn_heat_const _
  · intro s hs
    exact ((f.hasHart.coordLaplacian h).heat hs).congr fun ξ => by
      rw [smul_smul, mul_comm]
      rfl

/-- The range of the Laplacian (losing two orders) is dense. Indeed, it
contains differences of heat regularizations; use large- and small-time
limits. This substitutes for cutting frequencies to a growing annulus. -/
theorem coordLaplacian_dense :
    DenseRange (HartleySpace.coordLaplacian (w := w.up 2) (E := E) w) := by
  intro f
  refine isClosed_closure.mem_of_tendsto (heat_limit f)
    (eventually_mem_nhdsWithin.mono fun a (ha : 0 < a) => ?_)
  have ht : Tendsto (fun b => HartleySpace.heat a f - HartleySpace.heat b f) atTop
    (𝓝 (HartleySpace.heat a f)) := by
    simpa only [sub_zero] using tendsto_const_nhds
      (x := HartleySpace.heat a f) |>.sub (tendsto_heat_zero f)
  refine isClosed_closure.mem_of_tendsto ht ((eventually_gt_atTop 0).mono fun b hb =>
    subset_closure ⟨∫ t in b..a, heatTo (w.up 2) t f, ?_⟩)
  have hs : Set.uIcc b a ⊆ Set.Ioi 0 := fun _ hx => (lt_min hb ha).trans_le hx.1
  have hc : ContinuousOn (fun t => heatTo (w.up 2) t f) (Set.uIcc b a) :=
    ((continuousOn_heatTo _ _).clm_apply continuousOn_const).mono hs
  rw [← (HartleySpace.coordLaplacian w).intervalIntegral_comp_comm hc.intervalIntegrable]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hasDerivAt_heatTo w (hs ht) f)
    ((HartleySpace.coordLaplacian w).continuous.comp_continuousOn hc).intervalIntegrable

end WeightedSobolev.HartleySpace

end

end OAI.Analysis.Fourier
