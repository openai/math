module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr.Regularization
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Fourier splitting

For estimating pullbacks and nonlinear oscillatory pairings.

For a smooth localized hyper-function pulled back by a continuous map and
evaluated against a continuous localized test, the pairing is bounded in
terms of Fourier amplitudes **at one frequency**. We apply standard Fourier
inversion and then bound the integral by a constant times one sample of the
integrand (weighted by polynomial growth).

Using this splitting argument:

* Oscillatory testing on a pullback (smooth input). Resonance condition.
* Pullback bounds (smooth input).
* Empty wave front.
* Pullbacks on distributions (fields of `Calculus`).
* Oscillatory testing on a distribution (one field of `Operations`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology ContDiff FastInstances FastInstances.Normed

open Ultra Stab.Laser
open scoped FastComplex

section
open Ultra.Extensions
open scoped Ultra.Grow

variable {F : Type} [NormedAddCommGroup F]

/-! ## Estimate an integral with a single sample -/

section

variable {X : Type} [Nonempty X] [MeasurableSpace X] {μ : Measure X}
  [NormedSpace ℝ F]

theorem peak_integral {w : X → ℝ} (hw : ∀ x, 0 < w x)
    (hi : Integrable (fun x => (w x)⁻¹) μ)
    (f : Hy (X → F)) :
    ∃ x : Hy X, ‖∫ y, f y ∂μ‖ ≲ w x * ‖f x‖ := by
  let C := (∫ x, (w x)⁻¹ ∂μ) + 1
  have hC : 0 ≤ C := add_nonneg
    (integral_nonneg fun x => (inv_pos.mpr (hw x)).le) zero_le_one
  have peak : Ev (∃ x, ‖∫ y, f y ∂μ‖ ≤ C * (w x * ‖f x‖)) := by
    filter_upwards with _
    let I := ‖∫ y, f y ∂μ‖
    by_contra! h
    obtain ⟨x⟩ := ‹Nonempty X›
    have hI : 0 < I := lt_of_le_of_lt
      (mul_nonneg hC (mul_nonneg (hw x).le (norm_nonneg _))) (h x)
    have hb (y : X) : ‖C • f y‖ ≤ (w y)⁻¹ * I := by
      rw [norm_smul, Real.norm_of_nonneg hC, le_inv_mul_iff₀ (hw y), mul_left_comm]
      exact (h y).le
    have g := norm_integral_le_of_norm_le (hi.mul_const I) (.of_forall hb)
    rw [integral_smul, norm_smul, Real.norm_of_nonneg hC, integral_mul_const] at g
    exact not_le_of_gt (mul_lt_mul_of_pos_right (lt_add_one _) hI) g
  obtain ⟨x, hx⟩ := ev_exists.mp peak
  exact ⟨x, (Bound.of_le (.of_forall (norm_nonneg _)) hx).trans (by ugrow [])⟩

end

variable {E D : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ D]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  [MeasureSpace D] [BorelSpace D] [Measure.IsAddHaarMeasure (volume : Measure D)]

theorem peak_integral_poly [NormedSpace ℝ F] (f : Hy (E → F)) :
    ∃ x : Hy E, ‖∫ y, f y‖ ≲ (1 + ‖x‖) ^ (Module.finrank ℝ E + 1) * ‖f x‖ := by
  apply peak_integral (w := fun x => (1 + ‖x‖) ^ (Module.finrank ℝ E + 1))
    (fun x => pow_pos (add_pos_of_pos_of_nonneg one_pos (norm_nonneg x)) _)
  have h : (Module.finrank ℝ E : ℝ) < ((Module.finrank ℝ E + 1 : ℕ) : ℝ) :=
    Nat.cast_lt.mpr (Nat.lt_succ_self _)
  simpa only [Real.rpow_neg_natCast, zpow_neg, zpow_natCast] using
    integrable_one_add_norm (μ := volume) h

/-! ## Inversion and splitting at one frequency -/

section Euclidean

open scoped RealInnerProductSpace FourierTransform

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

private theorem split_euclidean {f : E → V} {u : V → ℂ} {a : E → ℂ}
    (ha : Continuous a) (hc : HasCompactSupport a)
    (hf : ∀ x ∈ tsupport a, ContinuousAt f x)
    (hu : Test u univ) :
    ∫ x, a x * u (f x) =
      ∫ w, (∫ z, wave 1 (2 * Real.pi * ⟪w, z⟫) * u z) *
        ∫ x, wave 1 (-(2 * Real.pi * ⟪w, f x⟫)) * a x := by
  let ρ := 𝓕⁻ u
  obtain ⟨cont, int⟩ : Continuous ρ ∧ Integrable ρ := by
    let U := hu.compact.toSchwartzMap hu.cd
    change Continuous (𝓕⁻ (U : V → ℂ)) ∧ Integrable (𝓕⁻ (U : V → ℂ))
    rw [← SchwartzMap.fourierInv_coe]
    exact ⟨SchwartzMap.continuous _, SchwartzMap.integrable _⟩
  have int' : Integrable (𝓕 u) := by
    let U := hu.compact.toSchwartzMap hu.cd
    change Integrable (𝓕 (U : V → ℂ))
    rw [← SchwartzMap.fourier_coe]
    exact SchwartzMap.integrable _
  have hinv := hu.cd.continuous.fourier_fourierInv_eq
    (hu.cd.continuous.integrable_of_hasCompactSupport hu.compact) int'
  have w1 (t) : wave 1 t = Complex.exp ((t : ℂ) * Complex.I) := by
    unfold wave
    rw [Complex.ofReal_one, mul_one, mul_comm]
  have ρeq (w) : ∫ z, wave 1 (2 * Real.pi * ⟪w, z⟫) * u z = ρ w := by
    unfold ρ
    rw [Real.fourierInv_eq']
    simp only [w1, real_inner_comm w, smul_eq_mul]
  let W x w := wave 1 (-(2 * Real.pi * ⟪w, f x⟫))
  have swap : Integrable (Function.uncurry (fun x w => ρ w * (W x w * a x)))
      (volume.prod volume) := by
    refine ((ha.integrable_of_hasCompactSupport hc).mul_prod int).mono
      (Continuous.aestronglyMeasurable (continuous_iff_continuousAt.mpr fun p => ?_))
      (.of_forall fun p => ?_)
    · refine ((cont.comp continuous_snd).continuousAt).mul ?_
      by_cases h : p.1 ∈ tsupport a
      · refine ContinuousAt.mul ?_ (ha.comp continuous_fst).continuousAt
        unfold W wave
        have i := (hf p.1 h).comp continuousAt_fst
        fun_prop
      · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
        filter_upwards [continuousAt_fst.eventually (notMem_tsupport_iff_eventuallyEq.mp h)]
          with q (hq : a q.1 = 0)
        rw [hq, mul_zero]
    · simp [Function.uncurry, W, norm_wave, mul_comm]
  simp_rw [ρeq, ← integral_const_mul]
  rw [← integral_integral_swap swap]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have eq : u (f x) = 𝓕 ρ (f x) := congrFun hinv.symm _
  dsimp only
  rw [eq, Real.fourier_eq', ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun w => ?_)
  simp only [W, w1, neg_mul, smul_eq_mul]
  ac_rfl

omit [FiniteDimensional ℝ E] in
theorem integral_change (e : E ≃L[ℝ] D) :
    ∃ c : ℝ, 0 < c ∧ ∀ (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G] (f : D → G),
      ∫ x, f (e x) = c • ∫ y, f y := by
  have := e.isAddHaarMeasure_map volume
  let c := (volume.map e).addHaarScalarFactor volume
  refine ⟨c, NNReal.coe_pos.mpr
    (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure ..), fun G _ _ f => ?_⟩
  calc
    _ = ∫ y, f y ∂volume.map e :=
      (integral_map_equiv e.toHomeomorph.toMeasurableEquiv f).symm
    _ = _ := by
      rw [Measure.isAddLeftInvariant_eq_smul (volume.map e) volume, integral_smul_nnreal_measure]
      rfl

private theorem split_scalar (e : D ≃L[ℝ] V) {f : Hy (E → D)}
    {u : Hy (D → ℂ)} {a : Hy (E → ℂ)}
    (ha : Ev (Continuous a)) (hc : Ev (HasCompactSupport a))
    (hf : Ev (∀ x ∈ tsupport a, ContinuousAt f x))
    (hu : Ev (Test u univ)) :
    ∃ ζ : Hy (D →L[ℝ] ℝ), ‖∫ x, a x * u (f x)‖ ≲
      (1 + ‖ζ‖) ^ (Module.finrank ℝ D + 1) *
        (‖∫ y, wave 1 (ζ y) * u y‖ * ‖∫ x, wave 1 (-ζ (f x)) * a x‖) := by
  let ξ (w : V) := ((2 * Real.pi) • innerSL ℝ w).comp e.toContinuousLinearMap
  obtain ⟨c, -, jac⟩ := integral_change e.symm
  let ρ : Hy (V → ℂ) := fun w => c • ∫ y, wave 1 (ξ w y) * u y
  let A : Hy (V → ℂ) := fun w => ∫ x, wave 1 (-(ξ w (f x))) * a x
  have eq : Ev (∫ x, a x * u (f x) = ∫ w, ρ w * A w) := by
    filter_upwards [ha, hc, hf, hu] with _ ha hc hf hu
    have hf' (x) hx := e.continuous.continuousAt.comp (hf x hx)
    have hu' : Test (u ∘ e.symm) univ :=
      ⟨hu.cd.comp e.symm.contDiff, hu.compact.comp_homeomorph e.symm.toHomeomorph,
        subset_univ _⟩
    have g := split_euclidean ha hc hf' hu'
    simp only [Function.comp_apply, e.symm_apply_apply] at g
    refine g.trans (integral_congr_ae (.of_forall fun w => congrArg (· * A w) ?_))
    dsimp only [ρ]
    rw [← jac]
    simp only [ξ, ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearEquiv.coe_coe, e.apply_symm_apply, innerSL_apply_apply, smul_eq_mul]
  obtain ⟨w, hw⟩ := peak_integral_poly (fun w => ρ w * A w)
  rw [← e.finrank_eq] at hw
  refine ⟨ξ w, (Bound.of_le (.of_forall (norm_nonneg _))
    (eq.mono fun h => (congrArg norm h).le)).trans (hw.trans ?_)⟩
  have hξ : ‖w‖ ≲ ‖ξ w‖ := by
    let d := e.symm.toContinuousLinearMap
    have h : ‖w‖ ≲ ‖ξ w‖ * ‖d‖ := by
      refine Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall ?_)
      intro
      have eq : (ξ w).comp d = (2 * Real.pi) • innerSL ℝ w := by
        ext v
        simp [ξ, d]
      have g := (ξ w).opNorm_comp_le d
      rw [eq, norm_smul, innerSL_apply_norm, Real.norm_of_nonneg
        (mul_nonneg zero_le_two Real.pi_pos.le)] at g
      have h2 : 1 ≤ 2 * Real.pi := one_le_mul_of_one_le_of_one_le one_le_two
        (one_le_two.trans Real.two_le_pi)
      exact (le_mul_of_one_le_left (norm_nonneg _) h2).trans g
    exact h.trans (by ugrow [])
  refine Bound.mul (Bound.pow ?_ _) ?_
  · ugrow [hξ]
  · simp only [ρ, A, norm_mul, norm_smul]
    ugrow []

end Euclidean

theorem peak_sum {ι X : Type} [Nonempty X] (s : Finset ι) (f : Hy (X → F)) (x : ι → X) :
    ∃ y, ‖∑ i ∈ s, f (x i)‖ ≲ ‖f y‖ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨y⟩ := ‹Nonempty X›
    refine ⟨y, ?_⟩
    simp only [Finset.sum_empty, norm_zero]
    exact Bound.zero
  | @insert i s hi ih =>
    obtain ⟨y, h⟩ := ih
    simp only [Finset.sum_insert hi]
    refine (Exists.imp (fun _ => (Bound.of_le (.of_forall (norm_nonneg _))
      (.of_forall (norm_add_le _ _))).trans)) ?_
    have g : Ev (‖f (x i)‖ ≤ ‖f y‖ ∨ ‖f y‖ ≤ ‖f (x i)‖) :=
      .of_forall (le_total _ _)
    rcases ev_or.mp g with g | g
    · exact ⟨y, by ugrow [Bound.of_le (.of_forall (norm_nonneg _)) g, h]⟩
    · exact ⟨x i, by ugrow [Bound.of_le (.of_forall (norm_nonneg _)) g, h]⟩

variable [NormedSpace ℝ F]

theorem split_frequency [FiniteDimensional ℝ F] {f : Hy (E → D)}
    {u : Hy (D → F)} {a : Hy (E → F →L[ℝ] ℂ)}
    (ha : Ev (Continuous a)) (hc : Ev (HasCompactSupport a))
    (hf : Ev (∀ x ∈ tsupport a, ContinuousAt f x))
    (hu : Ev (Test u univ)) :
    ∃ (L : F →L[ℝ] ℂ) (v : F) (ζ : Hy (D →L[ℝ] ℝ)),
      ‖eval (u ∘ f) a‖ ≲ (1 + ‖ζ‖) ^ (Module.finrank ℝ D + 1) *
        (‖∫ y, wave 1 (ζ y) * L (u y)‖ * ‖∫ x, wave 1 (-ζ (f x)) * a x v‖) := by
  obtain ⟨n, e, l, frame⟩ := exists_frame F
  let p i := (Complex.ofRealCLM.comp (l i), e i)
  let g : Hy ((F →L[ℝ] ℂ) × F → E → ℂ) :=
    fun q x => (a x q.2) * q.1 (u (f x))
  have supp [UIdx] (v) : tsupport (fun x => a x v) ⊆ tsupport a :=
    tsupport_comp_subset (g := fun m : F →L[ℝ] ℂ => m v) rfl a
  have compact [UIdx] (h : HasCompactSupport a) (v) :
      HasCompactSupport (fun x => a x v) :=
    h.comp_left (g := fun m : F →L[ℝ] ℂ => m v) rfl
  have eq : Ev (eval (u ∘ f) a = ∑ i, ∫ x, g (p i) x) := by
    filter_upwards [ha, hc, hf, hu] with _ ha hc hf hu
    rw [← integral_finsetSum]
    · refine integral_congr_ae (.of_forall fun x => ?_)
      calc
        _ = a x (∑ i, l i (u (f x)) • e i) := by rw [frame]; rfl
        _ = _ := by simp [p, g, map_sum, Complex.real_smul, mul_comm]
    · intro i _
      refine Continuous.integrable_of_hasCompactSupport
        (continuous_of_tsupport fun x hx => ?_) ((compact hc _).mul_right)
      exact (ha.continuousAt.clm_apply continuousAt_const).mul
        ((p i).1.continuous.continuousAt.comp (hu.cd.continuous.continuousAt.comp
          (hf x (supp _ (tsupport_mul_subset_left hx)))))
  obtain ⟨⟨L, v⟩, h⟩ := peak_sum Finset.univ (fun q => ∫ x, g q x) p
  obtain ⟨e'⟩ : Nonempty (D ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ D))) :=
    FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq (by simp)
  obtain ⟨ζ, hζ⟩ := split_scalar e' (f := f) (a := fun x => a x v)
    (ha.mono fun h => h.clm_apply continuous_const)
    (hc.mono fun h => compact h v)
    (hf.mono fun h x hx => h x (supp v hx))
    (hu.mono fun h => h.clm L)
  exact ⟨L, v, ζ, (Bound.of_le (.of_forall (norm_nonneg _))
    (eq.mono fun h => (congrArg norm h).le)).trans (h.trans hζ)⟩

/-! ## Bounds on waves -/

variable {b : Budget} {r : Hy ℝ}

theorem jet_wave (t : Hy ℝ) : AllJetAt b 1 (wave 1) t := by
  have h : AllJetAt b 1 (fun y => wave 1 (-t + y)) t :=
    AllJetAt.comp_add_left (f := wave 1) (-t)
      (.of_near (y := 0) (wave_cd 1 contDiffAt_id) (by
        simp only [neg_add_cancel]; exact tendsto_const_nhds))
  have g : AllJetAt b 1 (fun _ => wave 1 t) t :=
    .const (by simp only [norm_wave]; exact .refl _)
  simpa only [one_mul, ← wave_add, add_neg_cancel_left] using g.mul h

omit [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)] in
theorem CB.waving {x : E} {ψ : Hy (E → ℝ)} (h : CB b ψ x 1) :
    CB b (fun y => wave 1 (ψ y)) x 1 := by
  refine .of_jet (.of_cd fun _ hy => (h.hsm.cd hy).mono (wave_cd 1)) ?_
  exact h.eventually.mono fun _ h _ hy => (h.jet hy).comp_left (jet_wave _)

section
omit [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

theorem CB.modulate [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    {x : E} {ψ : Hy (E → ℝ)} {a : Hy (E → F)} (ha : CB b a x r) (hp : CB b ψ x 1) :
    CB b (modu 1 ψ a) x r :=
  (hp.waving.bilinear (.lsmul ℝ ℂ) ha).mono (by ugrow [])

theorem CB.ident (x : E) : CB b id x 1 :=
  (Sm.cb (.of_forall fun _ => contDiffAt_id)).mono_budget (Budget.base_le b)

theorem cb_clm (x : E) {L : Hy (E →L[ℝ] F)} (h : ‖L‖ ≲[b] r) :
    CB b L x r :=
  ((CB.const h).clm_apply (.ident x)).mono (by ugrow [])

end

/-! ## Localized splitting -/

/-- Fourier coefficient of a localized distribution. -/
def freq (u : Sq (D → F)) (χ : D → ℝ) (ζ : D →L[ℝ] ℝ) (L : F →L[ℝ] ℂ) : ℂ :=
  pair u (modu 1 ζ fun y => χ y • L)

/-- The other amplitude: Fourier coefficient of a pushforward. -/
def amp (f : E → D) (a : E → F →L[ℝ] ℂ) (ζ : D →L[ℝ] ℝ) (v : F) : ℂ :=
  ∫ x, wave 1 (-ζ (f x)) * a x v

omit [BorelSpace D] [FiniteDimensional ℝ D]
  [Measure.IsAddHaarMeasure (volume : Measure D)] in
theorem freq_const (u : D → F) (χ : D → ℝ) (ζ) (L) :
    freq u χ ζ L = ∫ y, wave 1 (ζ y) * L (χ y • u y) := by
  rw [freq, pair_const]
  exact integral_congr_ae (.of_forall fun y => by dsimp only; rw [map_smul]; rfl)

variable {K : Set D} {χ : Hy (D → ℝ)} {ζ : Hy (D →L[ℝ] ℝ)}

theorem split_loc [FiniteDimensional ℝ F] {f : Hy (E → D)}
    {u : Hy (D → F)} {a : Hy (E → F →L[ℝ] ℂ)}
    (ha : Ev (Continuous a)) (hc : Ev (HasCompactSupport a))
    (hf : Ev (∀ x ∈ tsupport a, ContinuousAt f x))
    (hu : Ev (∀ y ∈ K, Sm u y))
    (hχ : Ev (Test χ K))
    (h1 : Ev (∀ x, a x ≠ 0 → χ (f x) = 1)) :
    ∃ (L : F →L[ℝ] ℂ) (v : F) (ζ : Hy (D →L[ℝ] ℝ)),
      ‖eval (u ∘ f) a‖ ≲ (1 + ‖ζ‖) ^ (Module.finrank ℝ D + 1) *
        (‖freq u χ ζ L‖ * ‖amp f a ζ v‖) := by
  obtain ⟨L, v, ζ, g⟩ := split_frequency (u := fun y => χ y • u y) ha hc hf
    ((hχ.and hu).mono fun ⟨p, q⟩ => (p.smul_right q).mono (subset_univ _))
  simp only [freq_const]
  refine ⟨L, v, ζ, (Bound.of_le (.of_forall (norm_nonneg _)) ?_).trans g⟩
  filter_upwards [h1] with _ h
  refine (congrArg norm (integral_congr_ae (.of_forall fun x => ?_))).le
  dsimp only [Function.comp_apply]
  by_cases e : a x = 0
  · rw [e]; rfl
  rw [h x e, one_smul]

section

variable {u : Hy (Sq (D → F))}

/-- Growth estimate: if a budget can afford the frequency, it can
also pay for the localized Fourier coefficient (of a bounded distribution). -/
theorem DB.freq_bound (hK : IsCompact K) (hu : ∀ y ∈ K, DB b u y r)
    (hs : Ev (Test χ K)) (hχ : ∀ y ∈ K, CB b χ y 1)
    (hζ : ‖ζ‖ ≲[b] 1) (L : F →L[ℝ] ℂ) :
    ‖freq u χ ζ L‖ ≲[b] r := by
  simp only [freq]
  refine (DB.pair_cb (R := 1) hK hu ?_ ?_).trans (by ugrow [])
  · filter_upwards [hs] with _ hh
    intro y hn
    apply hh.support
    apply subset_tsupport
    exact fun e => hn (by rw [modu, e, zero_smul, smul_zero])
  · intro y hy
    exact ((hχ y hy).clm ((ContinuousLinearMap.id ℝ ℝ).smulRight L)).modulate (cb_clm y hζ)

theorem PClean.freq_btest (σ : Scale) {ξ}
    (hu : ∀ y ∈ K, PClean u y ξ)
    (hχ : BTest χ K) (hn : Near (𝓝 ξ) (σ.K⁻¹ • ζ)) (L : F →L[ℝ] ℂ) :
    Rapid σ (freq u χ ζ L) := by
  refine Rapid.of_eq ?_ (PClean.btest hu σ hn
    (hχ.clm ((ContinuousLinearMap.id ℝ ℝ).smulRight L)))
  filter_upwards [σ.K_pos] with _ h
  refine congrArg (pair u) (funext fun y => ?_)
  rw [modu, modu, smul_apply, smul_eq_mul, wave_mul, mul_inv_cancel₀ h.ne']
  rfl

end

/-! ## Resonance

`Packet R b a f ψ`: an amplitude, phase and pullback map, with jets
bounded in budget b on amplitude support. At each point, R holds of the
shadows of the linearizations of f and ψ.

Estimate `amp f (modu k ψ a) ζ v`: at large frequencies (large k or ζ),
if b is subpower, this is rapid unless resonant. Namely for some derivative
shadows, ζ composed with map derivative must equal k times phase derivative
(in shadow, after scaling down).

Ultimately control the pullback pairing if the localized Fourier coefficient
is rapid at all such resonances.
-/

def Packet (R : (E →L[ℝ] D) → (E →L[ℝ] ℝ) → Prop) (b : Budget)
    (a : Hy (E → F →L[ℝ] ℂ)) (f : Hy (E → D)) (ψ : Hy (E → ℝ)) : Prop :=
  (∃ s, IsCompact s ∧ Ev (tsupport a ⊆ s)) ∧
  ∀ y : Hy E, Ev (y ∈ tsupport a) →
    AllJetAt b 1 a y ∧ AllJetAt b 1 f y ∧ AllJetAt b 1 ψ y ∧
    ∃ M ξ, Near (𝓝 M) (fderiv ℝ f y) ∧ Near (𝓝 ξ) (fderiv ℝ ψ y) ∧ R M ξ

variable {R : (E →L[ℝ] D) → (E →L[ℝ] ℝ) → Prop}
  {a : Hy (E → F →L[ℝ] ℂ)} {f : Hy (E → D)} {ψ : Hy (E → ℝ)}
  {σ : Scale} {k : Hy ℝ}

theorem bound_integral {g : Hy (E → F)} {s}
    (hc : IsCompact s)
    (h : ∀ y : Hy E, Ev (g y ≠ 0) → Ev (y ∈ s) ∧ ‖g y‖ ≲[b] r) :
    ‖∫ x, g x‖ ≲[b] r := by
  obtain ⟨y, hy⟩ := peak_integral_poly g
  refine (b.of_bound hy).trans ?_
  by_cases e : Ev (g y = 0)
  · have z : ‖g y‖ ≲ 0 := Bound.of_le (.of_forall (norm_nonneg _))
      (e.mono fun q => (norm_eq_zero.mpr q).le)
    ugrow [z]
  · obtain ⟨m, h⟩ := h y (ev_not.mpr e)
    obtain ⟨x, -, near⟩ := hc.exists_near m
    simpa only [one_pow, one_mul] using
      (((Budget.Bound.rfl (x := 1)).add (b.of_bound (bound_near near.norm))).pow
        (Module.finrank ℝ E + 1)).mul h

section
omit [MeasureSpace D] [BorelSpace D] [Measure.IsAddHaarMeasure (volume : Measure D)]
  [FiniteDimensional ℝ D]

theorem Packet.amp_bound (h : Packet R b a f ψ) (k : Hy ℝ) (ζ : Hy (D →L[ℝ] ℝ))
    (v : F) :
    ‖amp f (modu k ψ a) ζ v‖ ≲[b] 1 := by
  obtain ⟨s, hc, hs⟩ := h.1
  refine bound_integral hc (fun y hy => ?_)
  have hy' : Ev (y ∈ tsupport a) := hy.mono fun ne => subset_tsupport _ fun e =>
    ne (by rw [modu, e, smul_zero]; exact mul_zero _)
  refine ⟨(hs.and hy').mono fun ⟨p, q⟩ => p q, ?_⟩
  simpa only [modu, smul_apply, norm_mul, norm_smul, norm_wave, one_mul] using
    ((h.2 y hy').1.clm_apply_const (c := v) (.const _)).val

omit [NormedSpace ℝ F] in
theorem Rapid.of_abs_pow_sub {w : Hy F}
    (h : ∀ n : ℕ, ‖w‖ * |σ.K| ^ n ≲[σ.sub] 1) : Rapid σ w := by
  refine .of_abs_pow fun n => ?_
  specialize h (n+1)
  simp only [pow_succ, ← mul_assoc] at h
  ugrow [h, σ.K_sub]

theorem Packet.amp_rapid (h : Packet R b a f ψ) {q η}
    (hb : b ≤ σ.sub)
    (hq : Near (𝓝 q) (σ.K⁻¹ * k))
    (hη : Near (𝓝 η) (σ.K⁻¹ • ζ))
    (hn : ∀ M ξ, R M ξ → q • ξ ≠ η.comp M)
    (v : F) :
    Rapid σ (amp f (modu k ψ a) ζ v) := by
  let B : Hy (E → ℂ) := fun x => a x v
  let c : Hy ℝ := σ.K⁻¹ * k
  let L : Hy (D →L[ℝ] ℝ) := σ.K⁻¹ • ζ
  let φ : Hy (E → ℝ) := fun x => c • ψ x - L (f x)
  have eq : Ev (amp f (modu k ψ a) ζ v = ∫ x, wave σ.K (φ x) • B x) := by
    filter_upwards [σ.K_pos] with _ hp
    refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only [modu, φ, c, L, B]
    rw [smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      sub_eq_add_neg, wave_add, wave_mul, mul_inv_cancel_left₀ hp.ne', smul_apply,
      smul_eq_mul, ← mul_neg, wave_mul, mul_inv_cancel₀ hp.ne']
    ac_rfl
  have sub [UIdx] : tsupport B ⊆ tsupport a :=
    tsupport_comp_subset (g := fun m : F →L[ℝ] ℂ => m v) rfl a
  obtain ⟨s, hc, hs⟩ := h.1
  refine .of_eq eq (.of_abs_pow_sub fun k =>
    nonstationary volume σ.K k hc
      (hs.mono fun p => (subset_tsupport B).trans (sub.trans p)) fun y hy => ?_)
  obtain ⟨ja, jf, jp, M, ξ, hM, hξ, hR⟩ := h.2 y (hy.mono fun p => sub p)
  refine ⟨?_, ?_, ?_⟩
  · simpa only [one_mul] using ((jp.const_smul (b.of_bound (bound_near hq))).sub
      (jf.clm_comp (b.of_bound (bound_near hη.norm)))).mono_budget hb
  · have hc' : ContinuousAt (fun p : (D →L[ℝ] ℝ) × (E →L[ℝ] D) => p.1.comp p.2) (η,M) :=
      continuousAt_fst.clm_comp continuousAt_snd
    have hL := (hη.prodMk hM).map hc'
    have hd : Near (𝓝 (q • ξ - η.comp M)) (fderiv ℝ φ y) := by
      refine ((hq.smul hξ).sub hL).congr ?_
      filter_upwards [(jp 1).cd, (jf 1).cd] with _ jp jf
      exact (((jp.differentiableAt (by simp)).hasFDerivAt.const_smul c).sub
        (L.hasFDerivAt.comp _ (jf.differentiableAt (by simp)).hasFDerivAt)).fderiv.symm
    exact σ.sub.of_bound (bound_near_ne hd.norm
      (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hn M ξ hR))))
  · simpa only [one_mul] using (ja.clm_apply_const (c := v) (.const _)).mono_budget hb

end

theorem scale_or_bounded [FiniteDimensional ℝ F] (k : Hy ℝ) (z : Hy F) :
    (k ≲ 1) ∧ (‖z‖ ≲ 1) ∨
    ∃ (σ : Scale) (q : ℝ) (η : F), (q,η) ≠ (0,0) ∧
      Near (𝓝 q) (σ.K⁻¹ * k) ∧ Near (𝓝 η) (σ.K⁻¹ • z) ∧
      (k ≲ σ.K) ∧ (‖z‖ ≲ σ.K) := by
  have hk : k ≲ ‖(k,z)‖ := by
    have g : Ev (|k| ≤ ‖(k,z)‖) := .of_forall (le_max_left _ _)
    ugrow [g]
  have hz : ‖z‖ ≲ ‖(k,z)‖ := Bound.of_le (.of_forall (norm_nonneg _))
    (.of_forall (le_max_right _ _))
  by_cases h : ‖(k,z)‖ ≲ 1
  · exact .inl ⟨hk.trans h, hz.trans h⟩
  have h' : Huge 0 ‖(k,z)‖ := by
    refine huge_zero_iff.mpr (near_atTop.mpr fun y => ?_)
    by_contra g
    exact h ((Bound.of_le (.of_forall (norm_nonneg _))
      ((ev_not.mpr g).mono fun e => (not_le.mp e).le)).trans (.const y))
  let σ : Scale := ⟨_, h'⟩
  have mem : Ev (σ.K⁻¹ • (k,z) ∈ Metric.sphere 0 1) := by
    filter_upwards [σ.K_pos] with _ hp
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
    exact inv_mul_cancel₀ hp.ne'
  obtain ⟨p, hp, near⟩ := (isCompact_sphere ..).exists_near mem
  have ne : p ≠ 0 := by rintro rfl; simp at hp
  exact .inr ⟨σ, p.1, p.2, ne, near.fst, near.snd, hk, hz⟩

/-- Basic estimate for a pullback. Use also with k = 0. -/
theorem Packet.split [FiniteDimensional ℝ F] {u : Hy (D → F)}
    (h : Packet R b a f ψ)
    (k : Hy ℝ) (hb : ∀ σ : Scale, k ≲ σ.K → b ≤ σ.sub)
    (hK : IsCompact K)
    (hus : ∀ y ∈ K, HSm u y)
    (hu : ∀ y ∈ K, DB b u y r)
    (hr : r ≲[b] 1)
    (hs : Ev (Test χ K))
    (hχ : ∀ y ∈ K, CB b χ y 1)
    (hone : Ev (∀ x, a x ≠ 0 → χ (f x) = 1))
    (hres : ∀ (σ : Scale) (ζ : Hy (D →L[ℝ] ℝ)) (q : ℝ) (η : D →L[ℝ] ℝ),
      k ≲ σ.K → Near (𝓝 q) (σ.K⁻¹ * k) → Near (𝓝 η) (σ.K⁻¹ • ζ) → (q,η) ≠ (0,0) →
      ∀ M ξ, R M ξ → q • ξ = η.comp M → ∀ L, Rapid σ (freq u χ ζ L)) :
    ((k ≲ 1) ∧ ‖eval (u ∘ f) (modu k ψ a)‖ ≲[b] r) ∨
    ∃ σ : Scale, (k ≲ σ.K) ∧ Rapid σ (eval (u ∘ f) (modu k ψ a)) := by
  let A : Hy (E → F →L[ℝ] ℂ) := modu k ψ a
  have sub [UIdx] : tsupport A ⊆ tsupport a :=
    closure_mono (fun x hx e => hx (by dsimp [A, modu]; rw [e, smul_zero]))
  have hc : Ev (HasCompactSupport A) := by
    obtain ⟨s, hs, g⟩ := h.1
    exact g.mono fun g => hs.of_isClosed_subset (isClosed_tsupport _) (sub.trans g)
  have hf : Ev (∀ x ∈ tsupport A, ContinuousAt f x) :=
    ev_forall.mpr fun x => ev_imp.mpr fun hx =>
      ((h.2 x (hx.mono fun p => sub p)).2.1 0).cd.mono fun p => p.continuousAt
  have ha : Ev (Continuous A) := by
    suffices Ev (∀ x ∈ tsupport A, ContinuousAt A x) from
      this.mono continuous_of_tsupport
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    obtain ⟨ja, -, jp, -⟩ := h.2 x (hx.mono fun p => sub p)
    filter_upwards [(ja 0).cd, (jp 0).cd] with _ ja jp
    exact ((wave_cd k (x := ψ x) contDiffAt_id).continuousAt.comp jp.continuousAt).smul
      ja.continuousAt
  obtain ⟨L, v, ζ, g⟩ := split_loc ha hc hf (HSm.compact hK hus) hs
    (hone.mono fun h x hx => h x (fun e => hx (by dsimp [A, modu]; rw [e, smul_zero])))
  change ‖eval (u ∘ f) (modu k ψ a)‖ ≲
    _ * (‖freq u χ ζ L‖ * ‖amp f (modu k ψ a) ζ v‖) at g
  have ham := h.amp_bound k ζ v
  let d := Module.finrank ℝ D + 1
  have pow (c : Budget) (hz : ‖ζ‖ ≲[c] 1) : (1 + ‖ζ‖) ^ d ≲[c] 1 := by
    simpa only [one_pow] using ((Budget.Bound.rfl (x := 1)).add hz).pow d
  rcases scale_or_bounded k ζ with ⟨hk, hz⟩ | ⟨σ, q, η, ne, hq, hη, hk, hz⟩
  · refine .inl ⟨hk, (b.of_bound g).trans ?_⟩
    have hfq := DB.freq_bound hK hu hs hχ (b.of_bound hz) L
    simpa only [one_mul, mul_one] using (pow b (b.of_bound hz)).mul (hfq.mul ham)
  refine .inr ⟨σ, hk, Rapid.of_bound ?_ (σ.poly.of_bound g)⟩
  have hbp := (hb σ hk).trans σ.sub_le
  have zp : ‖ζ‖ ≲[σ.poly] 1 := (σ.poly.of_bound hz).trans σ.K_poly.1
  have hp := pow σ.poly zp
  unfold d at hp
  by_cases hn : ∀ M ξ, R M ξ → q • ξ ≠ η.comp M
  · have fq := (DB.freq_bound hK (fun y hy => (hu y hy).mono_budget hbp) hs
      (fun y hy => (hχ y hy).mono_budget hbp) zp L).trans (hr.mono hbp)
    have ra := h.amp_rapid (hb σ hk) hq hη hn v
    unfold Rapid at ra
    ugrow [hp, fq, ra]
  push Not at hn
  obtain ⟨M, ξ, hr, he⟩ := hn
  have ra := hres σ ζ q η hk hq hη ne M ξ hr he L
  unfold Rapid at ra
  ugrow [hp, ra, ham.mono hbp]

/-! ## A cutoff within a halo -/

omit [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)] in
theorem exists_halo_cutoff {x : E} {s : Hy (Set E)}
    (hs : ∀ y : Hy E, Ev (y ∈ s) → Near (𝓝 x) y)
    {c : Hy ℝ} (hc : Huge 0 c) :
    ∃ φ : Hy (E → ℝ), HaloTest φ x ∧ Ev (∀ y ∈ s, c * φ y = 1) := by
  obtain ⟨U, hU⟩ := (𝓝 x).exists_antitone_basis
  let p : Hy (ℕ → (E → ℝ) → Prop) := fun k φ =>
    Test φ (U k) ∧ (∀ y ∈ s, c * φ y = 1) ∧ ∀ y, jnorm k φ y ≤ 1
  have step (n : ℕ) : Ev (∃ φ, ∀ k ≤ n, p k φ) := by
    obtain ⟨f, hf, eq⟩ := exists_cutoff (K := {x}) isCompact_singleton
      (s := U n) (by rintro _ rfl; exact hU.mem_iff.mpr ⟨n, subset_rfl⟩)
    have g : Ev (∀ y ∈ s, f y = 1) :=
      ev_forall.mpr fun y => ev_imp.mpr fun h => (hs y h).ev (eq x rfl)
    have ok (k) (hk : k ≤ n) : Ev (p k (c⁻¹ • f)) := by
      have hj : Ev (∀ y, jnorm k (c⁻¹ • f) y ≤ 1) := by
        refine ev_forall.mpr fun y => ?_
        have g : Ev (jnorm k f y ≤ c) := by
          have ht : ¬ c ≲ 1 := fun h =>
            (Scale.K_sub ⟨c, hc⟩) (Budget.of_bound _ h)
          by_contra ge
          exact ht ((Bound.of_le (hc.pos.mono fun p => p.le)
            ((ev_not.mpr ge).mono fun g => (not_le.mp g).le)).trans (hf.btest.bound y k))
        filter_upwards [g, hc.pos] with _ h hp
        rwa [jnorm_const_smul _ hf.cdAt, norm_inv, Real.norm_of_nonneg hp.le,
          inv_mul_le_iff₀ hp, mul_one]
      filter_upwards [g, hc.pos, hj] with _ g hp hj
      refine ⟨(hf.const_smul _).mono (hU.antitone hk), fun y hy => ?_, hj⟩
      rw [Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hp.ne', g y hy]
    have a : Ev (∀ k ∈ Finset.Iic n, p k (c⁻¹ • f)) :=
      (Finset.Iic n).eventually_all.mpr fun k hk => ok k (Finset.mem_Iic.mp hk)
    exact a.mono fun h => ⟨_, fun k hk => h k (Finset.mem_Iic.mpr hk)⟩
  obtain ⟨φ, hφ⟩ := sat p step
  refine ⟨φ, ⟨?_, fun y k => Bound.of_le (.of_forall (jnorm_nonneg ..))
    ((hφ k).mono fun h => h.2.2 y)⟩, (hφ 0).mono fun h => h.2.1⟩
  intro t ht
  obtain ⟨k, hk⟩ := hU.mem_iff.mp ht
  exact (hφ k).mono fun h => h.1.mono hk

theorem scale_sub_mono {τ : Scale} (h : σ.K ≲ τ.K) : σ.sub ≤ τ.sub :=
  (τ.huge.le_subpow_iff (Budget.subpow_powers ..)).mpr
    (fun g => σ.K_sub ((σ.sub.of_bound h).trans g))

omit [BorelSpace D] [Measure.IsAddHaarMeasure (volume : Measure D)] in
theorem freq_raw_halo {u : Hy (D → F)} {z ξ}
    (hu : PClean u z ξ)
    (hχ : HaloTest χ z)
    (hn : Near (𝓝 ξ) (σ.K⁻¹ • ζ))
    {c : Hy ℝ} (hc : c ≲[σ.poly] 1) (L : F →L[ℝ] ℂ) :
    Rapid σ (freq u (c • χ) ζ L) := by
  have hf : Rapid σ (freq u χ ζ L) := by
    refine Rapid.of_eq ?_ (hu.modulated σ hn
      (hχ.clm ((ContinuousLinearMap.id ℝ ℝ).smulRight L)))
    filter_upwards [σ.K_pos] with _ h
    refine congrArg (pair u) (funext fun y => ?_)
    rw [modu, modu, smul_apply, smul_eq_mul, wave_mul, mul_inv_cancel₀ h.ne']
    rfl
  refine Rapid.of_eq ?_ (hf.smul (c := c) (by ugrow [hc]))
  refine .of_forall ?_
  intro
  rw [freq_const, freq_const, ← integral_smul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only
  rw [Pi.smul_apply, smul_assoc, map_smul, mul_smul_comm]

variable [FiniteDimensional ℝ F] {u : Hy (D → F)}

/-- Oscillatory estimate for the pullback at **one point**.
No openness hypothesis; exact resonances suffice.
Allows even a phase and amplitude with only finite orders of
differentiability internally. -/
theorem Packet.rapid (h : Packet R σ.sub a f ψ)
    {z} (hsupp : ∀ y : Hy E, Ev (a y ≠ 0) → Near (𝓝 z) (f y))
    (hus : HSm u z)
    (hu : DB .base u z 1)
    (hr : ∀ M ξ, R M ξ → ∀ (q : ℝ) (η : D →L[ℝ] ℝ), (q,η) ≠ (0,0) →
      q • ξ = η.comp M → PClean u z η) :
    Rapid σ (eval (u ∘ f) (modu σ.K ψ a)) := by
  obtain ⟨K, ⟨hn, hc⟩, hK⟩ := (compact_basis_nhds z).mem_iff.mp
    (hus.eventually.and hu.eventually)
  let s : Hy (Set D) := f '' (Function.support a)
  have hs : ∀ y : Hy D, Ev (y ∈ s) → Near (𝓝 z) y := by
    intro y hy
    obtain ⟨x, hx⟩ := ev_exists.mp (show Ev (∃ x, a x ≠ 0 ∧ f x = y) from hy)
    exact (hsupp x hx.left).congr hx.right
  obtain ⟨χ, hχ, he⟩ := exists_halo_cutoff hs σ.L_huge
  have cb (y) : CB σ.sub (σ.L • χ) y 1 := by
    simpa only [one_mul] using!
      (CB.const (c := σ.L) (r := 1) (by ugrow [σ.L_sub.1])).smul
        ((hχ.cb y).mono_budget (Budget.base_le σ.sub))
  rcases h.split σ.K (fun _ => scale_sub_mono) hc
    (fun _ hy => (hK hy).1)
    (fun _ hy => (hK hy).2.mono_budget (Budget.base_le _))
    .rfl ((hχ.support K hn).mono fun p => p.const_smul σ.L) (fun y _ => cb y)
    (he.mono fun p x hx => p _ ⟨x, hx, rfl⟩)
    (fun τ _ q η hk _ hη ne M ξ rel eq =>
      freq_raw_halo (hr M ξ rel q η ne eq) hχ hη
        (σ.L_sub.1.mono ((scale_sub_mono hk).trans τ.sub_le))) with
    ⟨hk, -⟩ | ⟨τ, hk, p⟩
  · exact (σ.K_sub (σ.sub.of_bound hk)).elim
  · exact p.mono ((τ.poly.of_bound hk).trans τ.K_poly.1)

/-! ## Pullbacks for smooth hyper-functions -/

variable {x : E} {f₀ : E → D}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)] [FiniteDimensional ℝ F] in
theorem norm_eval_complex (g : E → F) (a : E → F →L[ℝ] ℝ) :
    ‖eval g (fun y => Complex.ofRealCLM.comp (a y))‖ = ‖eval g a‖ :=
  (congrArg norm (integral_complex_ofReal (f := fun y => a y (g y)))).trans
    (Complex.norm_real _)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ D] [FiniteDimensional ℝ F] [MeasureSpace E] [MeasureSpace D]
  [BorelSpace E] [BorelSpace D] [Measure.IsAddHaarMeasure (volume : Measure E)]
  [Measure.IsAddHaarMeasure (volume : Measure D)] in
theorem HSm.comp (h : HSm u (f₀ x)) (hf : CNear f f₀ x) :
    HSm (u ∘ f) x :=
  .of_ev fun _ hy =>
    ((h.ev (hf.near hy)).and (hf.hsm.ev hy)).mono fun ⟨h, g⟩ => h.comp g

/-- Smooth case of pullback. -/
structure RawTransverse (u : Hy (D → F)) (f : Hy (E → D)) (f₀ : E → D) (x : E) :
    Prop where
  hsm : HSm u (f₀ x)
  cnear : CNear f f₀ x
  db : DB .base u (f₀ x) 1
  vertical : ∀ η : D →L[ℝ] ℝ, η ≠ 0 → η.comp (fderiv ℝ f₀ x) = 0 →
    HClean u (f₀ x) η

namespace RawTransverse

variable (h : RawTransverse u f f₀ x)
include h

private theorem estimate (hu : DB .base u (f₀ x) r) (hr : r ≲ 1) :
    ∃ U ∈ 𝓝 x, ∀ a : Hy (E → F →L[ℝ] ℝ), BTest a U →
      (‖eval (u ∘ f) a‖ ≲ r) ∨ (‖eval (u ∘ f) a‖ ≺ 1) := by
  have v := hclean_conic.vertical_open h.vertical
  rw [nhds_prod_eq] at v
  obtain ⟨S, hS, T, hT, sub⟩ := mem_prod_iff.mp v
  obtain ⟨K, ⟨hn, hc⟩, hK⟩ := (compact_basis_nhds (f₀ x)).mem_iff.mp
    (inter_mem hS (hu.eventually.and h.hsm.eventually))
  obtain ⟨χ, hχ, eq⟩ := exists_cutoff (K := {f₀ x}) (s := K) isCompact_singleton
    (by rintro _ rfl; exact hn)
  have e : ∀ᶠ z in 𝓝 x, CNear f f₀ z ∧ fderiv ℝ f₀ z ∈ T ∧ χ =ᶠ[𝓝 (f₀ z)] 1 :=
    h.cnear.eventually.and ((h.cnear.fderiv.sm.cd.continuousAt.eventually hT).and
      (h.cnear.sm.cd.continuousAt.eventually (eq _ rfl).eventually_nhds))
  refine ⟨_, e, fun a ha => ?_⟩
  let A : Hy (E → F →L[ℝ] ℂ) := fun y => Complex.ofRealCLM.comp (a y)
  obtain ⟨J, hJ, hs, hA⟩ := (ha.clm (.compL _ _ _ _ Complex.ofRealCLM)).compact
  change BTest A J at hA
  have supp : Ev (tsupport A ⊆ J) := hA.ev.mono Test.support
  have pack : Packet (fun M _ => M ∈ T) .base A f (fun _ => 0) := by
    refine ⟨⟨_, hJ, supp⟩, fun y hy => ?_⟩
    obtain ⟨z, hz, hy⟩ := hJ.exists_near ((supp.and hy).mono fun ⟨g, p⟩ => g p)
    obtain ⟨hf, ht, -⟩ := hs hz
    refine ⟨(hA.cb z).jet hy, hf.cb.jet hy, .const (.const _), _, 0,
      hf.fderiv.near hy, ?_, ht⟩
    simp only [fderiv_fun_const]
    exact tendsto_const_nhds
  have he : Ev (∀ y, A y ≠ 0 → χ (f y) = 1) := by
    refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
    obtain ⟨z, hz, hy⟩ := hJ.exists_near
      ((supp.and hy).mono fun ⟨g, p⟩ => g (subset_tsupport _ p))
    obtain ⟨hf, -, he⟩ := hs hz
    exact (hf.near hy).ev he
  have g := pack.split 0 (fun _ _ => Budget.base_le _) hc
    (fun _ hy => (hK hy).2.2) (fun _ hy => (hK hy).2.1) (Budget.bound_base.mpr hr)
    (ev_const.mpr hχ) (fun y _ => hχ.btest.cb y) he
  specialize g (by
    intro σ ζ q η _ hq hη ne M ξ ht eq
    simp only [mul_zero] at hq
    have : q = 0 := tendsto_nhds_unique hq.tendsto tendsto_const_nhds
    subst q
    rw [zero_smul] at eq
    exact PClean.freq_btest σ (fun y hy => (sub (a := (y,M)) ⟨(hK hy).1, ht⟩ η
      (fun e => ne (Prod.ext rfl e)) eq.symm).pclean) hχ.btest hη)
  have en [UIdx] : modu 0 (fun _ => 0) A = A := funext fun _ => by simp [modu, wave]
  simp only [Rapid, en, A, norm_eval_complex] at g
  rcases g with h | ⟨σ, -, h⟩
  · exact .inl (Budget.bound_base.mp h.2)
  · exact .inr fun p => h (σ.poly.of_bound p)

theorem pull_db : DB .base (u ∘ f) x 1 := by
  obtain ⟨S, hs, g⟩ := h.estimate h.db (.refl _)
  refine .of_eval .base (h.hsm.comp h.cnear) fun a ha => Budget.bound_base.mpr ?_
  rcases g a (ha.btest hs) with b | b
  · exact b
  · ugrow [b]

theorem pull_dnear (hu : u ≈ᵈ[.base, f₀ x] 0) :
    u ∘ f ≈ᵈ[.base, x] 0 := by
  obtain ⟨r, hr, hu⟩ := hu
  rw [Budget.strict_base] at hr
  simp only [sub_zero] at hu
  obtain ⟨S, hs, g⟩ := h.estimate hu (by ugrow [hr])
  apply DNear.of_eval (f := u ∘ f) (g := 0) hs
  · simp only [sub_zero]; exact h.pull_db
  intro a ha
  simp only [sub_zero]
  refine near_zero_iff.mpr ?_
  rcases g a ha.btest with b | b
  · ugrow [b, hr]
  · ugrow [b]

theorem pull_pclean {ξ} (hne : ξ ≠ 0)
    (hv : ∀ η : D →L[ℝ] ℝ, η.comp (fderiv ℝ f₀ x) = ξ → HClean u (f₀ x) η) :
    PClean (u ∘ f) x ξ := by
  refine .of_modulated h.pull_db hne fun σ η hη a ha => ?_
  simp only [pair_const]
  have pack : Packet (fun M p => M = fderiv ℝ f₀ x ∧ p = ξ) σ.sub a f η := by
    obtain ⟨s, hs, -, hs'⟩ := (ha.btest univ_mem).compact
    refine ⟨⟨s, hs, hs'.ev.mono Test.support⟩, fun y hy => ?_⟩
    have hy := ha.near_of_mem hy
    have w := Budget.base_le σ.sub
    refine ⟨((ha.cb x).jet hy).mono_budget w, (h.cnear.cb.jet hy).mono_budget w,
      ((cnear_clm hη).cb.jet hy).mono_budget w,
      _, ξ, h.cnear.fderiv.near hy, ?_, rfl, rfl⟩
    simpa only [ContinuousLinearMap.fderiv]
  refine pack.rapid (fun _ hy =>
    h.cnear.near (ha.near_of_mem (hy.mono fun p => subset_tsupport _ p))) h.hsm h.db ?_
  rintro _ _ ⟨rfl, rfl⟩ q ζ ne eq
  exact (hclean_conic.resonance h.vertical hv _ _ (fun z => ne (congrArg Prod.swap z))
    eq.symm).pclean

end RawTransverse

/-! ## Empty wave front -/

theorem exists_test_integral_one {s} (hs : s ∈ 𝓝 x) :
    ∃ a, Test a s ∧ ∫ y, a y = (1 : ℝ) := by
  obtain ⟨a, ha, e⟩ := exists_cutoff (K := {x}) (s := s)
    isCompact_singleton (by rintro _ rfl; exact hs)
  let g y := a y * a y
  have hg : Test g s := ha.smul_left (fun _ _ => .of_forall fun _ => ha.cd.contDiffAt)
  have c := hg.cd.continuous
  have pos : 0 < ∫ y, g y :=
    integral_pos_of_integrable_nonneg_nonzero (x := x)
      c (c.integrable_of_hasCompactSupport hg.compact)
      (fun _ => mul_self_nonneg _) (by simp [g, (e x rfl).eq_of_nhds])
  refine ⟨_, hg.const_smul (∫ y, g y)⁻¹, ?_⟩
  simp only [Pi.smul_apply, integral_const_mul, smul_eq_mul, inv_mul_cancel₀ pos.ne']

theorem bound_of_db_const {v : Hy F} (h : DB b (fun _ => v) x r) :
    ‖v‖ ≲[b] r := by
  obtain ⟨a, ha, e⟩ := exists_test_integral_one h.eventually
  let A y := a y • ContinuousLinearMap.id ℝ F
  have hA : Test A _ := ha.smul_right fun _ _ => .of_forall fun _ => contDiffAt_const
  have ev (v : F) : eval (fun _ => v) A = v := by
    change ∫ y, a y • v = v
    rw [integral_smul_const, e, one_smul]
  simpa only [pair_const, ev] using DB.pair_btest (fun _ h => h) hA.btest

variable {z : D} {y : Hy D}

theorem raw_val (hus : HSm u z) (hu : DB .base u z 1)
    (hc : ∀ ξ, ξ ≠ 0 → HClean u z ξ) (hy : Near (𝓝 z) y) :
    ‖u y‖ ≲[Budget.base] 1 := by
  have h : RawTransverse u (fun _ => y) (fun _ => z) z :=
    ⟨hus, .const hy, hu, fun ξ hn _ => hc ξ hn⟩
  exact bound_of_db_const h.pull_db

omit [MeasureSpace D] [BorelSpace D] [Measure.IsAddHaarMeasure (volume : Measure D)]
  [FiniteDimensional ℝ F] [FiniteDimensional ℝ D] in
theorem HSm.fderiv (hus : HSm u z) :
    HSm (_root_.fderiv ℝ u) z :=
  .of_ev fun _ hy => (hus.ev hy).mono Sm.fderiv

theorem raw_jet (hus : HSm u z) (hu : DB .base u z 1)
    (hc : ∀ ξ, ξ ≠ 0 → HClean u z ξ) (hy : Near (𝓝 z) y) :
    AllJetAt .base 1 u y := by
  intro k
  induction k generalizing F with
  | zero =>
    exact JetAt.of_order_zero ((hus.cd hy).mono fun h => h.of_le (by simp)) (raw_val hus hu hc hy)
  | succ k ih =>
    exact (ih hus.fderiv hu.fderiv (fun ξ hn => (hc ξ hn).fderiv)).of_hasFDerivAt
      (raw_val hus hu hc hy)
      ((hus.ev hy).mono fun h =>
        h.mono fun _ h => (h.differentiableAt (by simp)).hasFDerivAt)

theorem raw_cb (hus : HSm u z) (hu : DB .base u z 1)
    (hc : ∀ ξ, ξ ≠ 0 → HClean u z ξ) :
    CB .base u z 1 := by
  apply CB.of_jet hus
  filter_upwards [hus.eventually, hu.eventually, hclean_conic.eventually_all hc]
    with _ hs h g _ hy using raw_jet hs h g hy

end

/-! ## Transfer to distributions -/

variable {E D : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ D]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  [MeasureSpace D] [BorelSpace D] [Measure.IsAddHaarMeasure (volume : Measure D)]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {x : E} {i : Hy RIdx}

theorem empty_rf {u : Sq (E → F)} (hw : Weak u x)
    (h : ∀ ξ, ξ ≠ 0 → RF u x ξ) :
    Smooth u x ∧ TendsCAt ∞ tail @u (value u) x :=
  hw.tends_of_samples fun i _ =>
    raw_cb (hw.reps.sample_hsm i) (hw.sample_db i)
      (fun ξ hn => (h ξ hn).sample_hclean i)

theorem empty_clean {u : Sq (E → F)} (hw : Weak u x)
    (h : ∀ ξ, ξ ≠ 0 → Clean u x ξ) :
    Smooth u x :=
  hw.moll_same.symm.smooth (empty_rf (hw.moll_same.weak hw)
    (fun ξ hn => (h ξ hn).moll_rf)).1

theorem empty_hclean {u : Hy (Sq (E → F))} (hs : HSmooth u x) (hb : DB .base u x 1)
    (h : ∀ ξ, ξ ≠ 0 → HClean u x ξ) :
    CB .base (value u) x 1 :=
  raw_cb hs.hsm_value (hs.same.symm.db hb)
    (fun ξ hn => hs.same.symm.hclean (h ξ hn))

theorem RawTransverse.compare {u v : Hy (D → F)} {f : Hy (E → D)} {f₀}
    (h : RawTransverse u f f₀ x) (g : RawTransverse v f f₀ x)
    (e : u ≈ᵈ[.base, f₀ x] v) :
    u ∘ f ≈ᵈ[.base, x] v ∘ f := by
  have p : RawTransverse (u - v) f f₀ x :=
    ⟨HSm.of_cd fun _ hy => ((h.hsm.cd hy).and (g.hsm.cd hy)).mono fun p => p.1.sub p.2,
      h.cnear, h.db.sub g.db, fun η hn he => (h.vertical η hn he).sub (g.vertical η hn he)⟩
  have he := p.pull_dnear (by simpa only [DNear, sub_zero] using e)
  simp only [DNear, sub_zero] at he
  exact he

namespace Transverse

variable {u v : Sq (D → F)} {f : E → D}

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)] in
/-- Even allows deforming the map. -/
theorem raw_sample (h : Transverse u f x) {g : Hy (E → D)} (hg : CNear g f x)
    (i : Hy RIdx) :
    RawTransverse (sample u i) g f x :=
  ⟨h.weak.reps.sample_hsm i, hg, h.weak.sample_db i,
    fun η hn he => (h.vertical η hn he).sample_hclean i⟩

theorem pull_weak_aux (h : Transverse u f x) :
    Weak (u ∘ f) x := by
  refine Weak.of_samples ?_ ?_
  · filter_upwards [h.sm, h.sm.cd.continuousAt.eventually h.weak.reps]
      with y hf hu _ using hu.comp y hf
  filter_upwards [h.eventually] with y h i j hi hj
  exact (h.raw_sample h.sm.cnear i).compare (h.raw_sample h.sm.cnear j)
    ((h.weak.sample_dnear hi).trans (h.weak.sample_dnear hj).symm)

theorem pull_same_aux (h : Transverse u f x) (g : Transverse v f x)
    (e : u =ᵈ[f x] v) :
    u ∘ f =ᵈ[x] v ∘ f := by
  apply Same.of_samples (h.pull_weak_aux.reps.sub g.pull_weak_aux.reps)
  filter_upwards [h.eventually, g.eventually, h.sm.cd.continuousAt.eventually e.eventually]
    with y h g e i hi
  exact (h.raw_sample h.sm.cnear i).compare (g.raw_sample h.sm.cnear i)
    (e.sample_dnear hi)

theorem pull_rf_aux {ξ} (h : Transverse u f x) (hne : ξ ≠ 0)
    (g : ∀ η : D →L[ℝ] ℝ, η.comp (fderiv ℝ f x) = ξ → RF u (f x) η) :
    RF (u ∘ f) x ξ := by
  apply RF.of_samples h.pull_weak_aux
  have q := rf_conic.horizontal (x := (x,ξ))
    (h.sm.cd.continuousAt.comp continuousAt_fst)
    (h.sm.fderiv.cd.continuousAt.comp continuousAt_fst)
    continuousAt_snd h.vertical g
  filter_upwards [q, continuousAt_fst.eventually h.eventually,
    continuousAt_snd.eventually_ne hne] with y g h hn i
  exact (h.raw_sample h.sm.cnear i).pull_pclean hn fun η he => (g η he).sample_hclean i

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)] in
theorem moll_transverse (h : Transverse u f x) :
    Transverse (moll u) f x :=
  ⟨h.sm, h.weak.moll_same.weak h.weak, fun η hn he => (h.vertical η hn he).clean.moll_rf⟩

theorem pull_clean_aux {ξ} (h : Transverse u f x) (hne : ξ ≠ 0)
    (g : ∀ η : D →L[ℝ] ℝ, η.comp (fderiv ℝ f x) = ξ → Clean u (f x) η) :
    Clean (u ∘ f) x ξ :=
  (h.pull_same_aux h.moll_transverse h.weak.moll_same.symm).clean
    (h.moll_transverse.pull_rf_aux hne fun η he => (g η he).moll_rf).clean

end Transverse

variable {u : Hy (Sq (D → F))} {f : Hy (E → D)} {f₀ : E → D}

namespace HTransverse

private theorem moll_weak (h : HTransverse u f f₀ x) :
    HWeak (moll u ∘ f) x :=
  .of_ev fun _ hy => (h.ev hy).mono fun h => h.moll_transverse.pull_weak_aux

theorem same_pull_moll (h : HTransverse u f f₀ x) :
    HSame x (u ∘ f) (moll u ∘ f) :=
  .of_ev fun _ hy => (h.ev hy).mono fun h =>
    h.pull_same_aux h.moll_transverse h.weak.moll_same.symm

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)] in
theorem raw_moll (h : HTransverse u f f₀ x) (hi : Near tail i) :
    RawTransverse (sample (moll u) i) f f₀ x :=
  ⟨hsm_moll _, h.cnear, h.db.moll_sample hi,
    fun η hn he => (h.vertical η hn he).moll_sample hi⟩

theorem pull_db_aux (h : HTransverse u f f₀ x) :
    DB .base (u ∘ f) x 1 :=
  h.same_pull_moll.db (DB.of_samples .base h.moll_weak fun _ hi => (h.raw_moll hi).pull_db)

theorem pull_hclean_aux {ξ} (h : HTransverse u f f₀ x) (hne : ξ ≠ 0)
    (g : ∀ η : D →L[ℝ] ℝ, η.comp (fderiv ℝ f₀ x) = ξ → HClean u (f₀ x) η) :
    HClean (u ∘ f) x ξ := by
  apply h.same_pull_moll.hclean
  apply HClean.of_samples h.moll_weak
  have q := hclean_conic.horizontal (x := (x,ξ))
    (h.cnear.sm.cd.continuousAt.comp continuousAt_fst)
    (h.cnear.sm.fderiv.cd.continuousAt.comp continuousAt_fst)
    continuousAt_snd h.vertical g
  filter_upwards [q, continuousAt_fst.eventually h.eventually,
    continuousAt_snd.eventually_ne hne] with y g h hn i hi
  exact (h.raw_moll hi).pull_pclean hn fun η he => (g η he).moll_sample hi

end HTransverse

theorem pull_submersion_aux {b : Budget} {r : Hy ℝ} (h : DB b u (f₀ x) r)
    (hf : CNear f f₀ x)
    (hs : Function.Surjective (fderiv ℝ f₀ x)) :
    DB b (u ∘ f) x r := by
  have hv : ∀ η : D →L[ℝ] ℝ, η ≠ 0 → η.comp (fderiv ℝ f₀ x) = 0 → False := by
    intro η hn he
    apply hn
    ext y
    obtain ⟨z, rfl⟩ := hs y
    exact DFunLike.congr_fun he z
  have nv := Conic.vertical (p := fun (_ : Unit) _ => False)
    ⟨fun _ _ h => h.elim, fun _ _ h => h.elim⟩
    (continuousAt_const (y := ())) continuousAt_id hv
  have t (y : Hy E) (hy : Near (𝓝 x) y) :
      Ev (∀ w : Sq (D → F), Weak w (f y) → Transverse w f y) := by
    filter_upwards [(hf.fderiv.near hy).ev nv, hf.hsm.ev hy] with _ n sm
    exact fun w hw => ⟨sm, hw, fun η hn he => (n η hn he).elim⟩
  obtain ⟨d, hd, g⟩ := h.base
  have ht : HTransverse (d⁻¹ • u) f f₀ x := by
    refine ⟨hf, ?_, g.normalized, fun η hn he => (hv η hn he).elim⟩
    refine exists_set_of_near _ fun y hy => ?_
    filter_upwards [t y hy, g.normalized.hweak.ev (hf.near hy)] with _ t hw
    exact t _ hw
  have e : HSame x (u ∘ f) (d • ((d⁻¹ • u) ∘ f)) := by
    refine .of_ev fun y hy => ?_
    filter_upwards [t y hy, g.hweak.ev (hf.near hy), g.same_normalized.ev (hf.near hy)]
      with _ t hw e
    exact (t _ hw).pull_same_aux (t _ (e.symm.weak hw)) e
  apply e.db
  simpa only [mul_one] using
    (ht.pull_db_aux.mono_budget (Budget.base_le b)).const_smul hd

/-! ## Oscillatory testing -/

variable {ψ : Hy (E → ℝ)} {a : Hy (E → F →L[ℝ] ℂ)}

/-- Point wavefront criterion applied to a possibly rough amplitude
(interpreted only for smooth input). -/
theorem rapid_raw (σ : Scale) {u : Hy (E → F)} {ξ} (hus : HSm u x)
    (hu : PClean u x ξ)
    (h : ∀ y : Hy E, Ev (y ∈ tsupport a) →
      Near (𝓝 x) y ∧ AllJetAt σ.sub 1 a y ∧ AllJetAt σ.sub 1 ψ y ∧
      Near (𝓝 ξ) (fderiv ℝ ψ y)) :
    Rapid σ (eval u (modu σ.K ψ a)) := by
  have p : Packet (fun M η => M = fderiv ℝ id x ∧ η = ξ) σ.sub a id ψ := by
    obtain ⟨s, hc, hn⟩ := exists_compact_mem_nhds x
    have g : Ev (∀ y ∈ tsupport a, y ∈ s) :=
      ev_forall.mpr fun y => ev_imp.mpr fun hy => (h y hy).1.mem hn
    refine ⟨⟨s, hc, g⟩, fun y hy => ?_⟩
    obtain ⟨n, a, b, c⟩ := h y hy
    exact ⟨a, (CB.ident x).jet n, b, _, _, cnear_id.fderiv.near n, c, rfl, rfl⟩
  refine p.rapid (fun y hy => (h y (hy.mono fun p => subset_tsupport _ p)).1) hus hu.db ?_
  rintro _ _ ⟨rfl, rfl⟩ q η ne eq
  simp only [fderiv_id] at eq
  change _ = η at eq
  subst η
  exact hu.scale (by rintro rfl; simp at ne)

theorem rapid_test (σ : Scale) {u : Hy (Sq (E → F))} {ψ₀}
    (hp : CNear ψ ψ₀ x) (ha : HaloTest a x) (hu : PClean u x (fderiv ℝ ψ₀ x)) :
    Rapid σ (pair u (modu σ.K ψ a)) := by
  obtain ⟨S, hs, g⟩ := hp.hsm
  obtain ⟨T, ht, w⟩ := hu.db.hweak
  have hm : Ev (Test (modu σ.K ψ a) (S ∩ T)) := by
    filter_upwards [ha.support _ (inter_mem hs ht), g] with _ ha g
    exact ha.modulate _ fun y hy => g y hy.1
  have we : Ev (∀ y ∈ S ∩ T, Weak (moll u) y) := by
    filter_upwards [w] with _ w y hy
    exact (w y hy.2).moll_same.weak (w y hy.2)
  obtain ⟨j, hj, h⟩ := exists_sample_pair hm we
  refine Rapid.of_eq ?_ (Rapid.of_bound ?_ (σ.poly.of_bound h))
  · filter_upwards [hm, we, w] with _ hm we w using
      pair_congr (fun y hy => (w y hy.2).moll_same.symm) we hm
  · refine rapid_raw σ (hsm_moll j) (hu.moll_sample hj) (fun _ hy => ?_)
    have n := ha.near_of_mem hy
    exact ⟨n, ((ha.cb x).jet n).mono_budget (Budget.base_le _),
      (hp.cb.jet n).mono_budget (Budget.base_le _), hp.fderiv.near n⟩

theorem pair_wave_rapid_aux {u : Hy (Sq (E → F))} {ψ₀} {s} (ha : BTest a s)
    (hp : ∀ x ∈ s, CNear ψ ψ₀ x)
    (hu : ∀ x ∈ s, PClean u x (fderiv ℝ ψ₀ x)) (σ : Scale) :
    Rapid σ (pair u (modu σ.K ψ a)) :=
  rapid_btest ha (fun x hx => (hu x hx).db.hweak)
    (fun x hx => (hp x hx).hsm)
    (fun x hx _ ha => rapid_test σ (hp x hx) ha (hu x hx))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Distr
