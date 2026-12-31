module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.APIDist
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic.ScopedNS

/-!
# Distribution calculus: proofs
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.Dist

set_option autoImplicit false

noncomputable section

section

open Filter Set MeasureTheory
open scoped ContDiff Topology Real FastInstances

variable [SchAPI]

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
variable {U : Set E}

section Volume

variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
variable {p : E → G} {v : E → E} {f : E → F}

/-! ### Integration by parts -/

/-- Write in divergence form using any basis and integrate. -/
theorem integral_zero (hU : IsOpen U) (hf : Test U f) (hv : ContDiffOn ℝ ∞ v U) :
    ∫ x, transD v f x = 0 := by
  let b := Module.finBasis ℝ E
  let L i := (b.coord i).toContinuousLinearMap
  let g i x := L i (v x) • f x
  have hg i : Test U (g i) := hf.smul_left
    (fun _ hx => (L i).contDiff.contDiffAt.comp _ (hv.contDiffAt (hU.mem_nhds hx)))
  have eq x : transD v f x = ∑ i, fderiv ℝ (g i) x (b i) := by
    by_cases hx : x ∈ U
    · have hd := ((hv.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
      have de i : fderiv ℝ (g i) x (b i) =
          fderiv ℝ f x (L i (v x) • b i) + L i (fderiv ℝ v x (b i)) • f x := by
        rw [show fderiv ℝ (g i) x = _ from (((L i).hasFDerivAt.comp x hd).smul
          (hf.differentiable x).hasFDerivAt).fderiv, map_smul]
        rfl
      simp_rw [de]
      rw [Finset.sum_add_distrib, ← map_sum, ← Finset.sum_smul,
        show ∑ i, L i (v x) • b i = _ from b.sum_repr (v x),
        transD, divD, LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
      simp only [Matrix.diag_apply, LinearMap.toMatrix_apply]
      rfl
    · rw [(hf.transD hU hv).out hx]
      exact (Finset.sum_eq_zero (fun i _ => ((hg i).fderiv_apply _).out hx)).symm
  simp_rw [eq]
  rw [integral_finsetSum _ (fun i _ => ((hg i).fderiv_apply (b i)).integrable)]
  exact Finset.sum_eq_zero fun i _ => (hg i).rapid.integral_fderiv _

theorem ibp (hU : IsOpen U) (hf : Test U f) (hv : ContDiffOn ℝ ∞ v U)
    {c : E → ℝ} (hc : ContDiffOn ℝ ∞ c U) :
    (∫ x, c x • transD v f x) = -∫ x, fderiv ℝ c x (v x) • f x := by
  have t := hf.transD hU hv
  have m x (hx : x ∈ U) := hc.contDiffAt (hU.mem_nhds hx)
  have t' := hf.smul_left (fun x hx =>
    ((m x hx).fderiv_right (by simp)).clm_apply (hv.contDiffAt (hU.mem_nhds hx)))
  rw [eq_neg_iff_add_eq_zero, ← integral_add (t.smul_left m).integrable t'.integrable,
    ← integral_zero hU (hf.smul_left m) hv]
  refine integral_congr_ae (.of_forall fun x => ?_)
  by_cases hx : x ∈ U
  · simp only [transD]
    rw [fderiv_fun_smul ((m x hx).differentiableAt (by simp)) (hf.differentiable x),
      smul_add, smul_comm (divD v x), add_right_comm]
    rfl
  · simp [t.out hx, hf.out hx, ((hf.smul_left m).transD hU hv).out hx]

section

variable [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]

/-- Generalized projectability. On tests this is just the chain rule. -/
theorem project (hp : Submerses U p) (hf : Test U f) (hv : ContDiffOn ℝ ∞ v U)
    {w : G → G} (hw : ContDiff ℝ ∞ w) {a : E → ℝ} (ha : ContDiffOn ℝ ∞ a U)
    (e : ∀ x ∈ U, fderiv ℝ p x (v x) = a x • w (p x)) :
    pushD p (transD v f) = transD w (pushD p (fun x => a x • f x)) := by
  have hd := hp.push (hf.smul_left (fun _ hx => ha.contDiffAt (hp.isOpen.mem_nhds hx)))
  refine hp.push_eq (hf.transD hp.isOpen hv)
    (hd.test.transD isOpen_univ hw.contDiffOn).continuous (fun c hc => ?_)
  have hc' : ContDiffOn ℝ ∞ (fun x => c (p x)) U := hc.smooth.comp_contDiffOn hp.smooth
  rw [ibp hp.isOpen hf hv hc', ibp isOpen_univ hd.test hw.contDiffOn hc.smooth.contDiffOn,
    ← hd.dual (fun y => fderiv ℝ c y (w y))
      (hc.fderiv.continuous.clm_apply hw.continuous)]
  refine congrArg Neg.neg (integral_congr_ae (.of_forall fun x => ?_))
  by_cases hx : x ∈ U
  · simp only [show fderiv ℝ (fun x => c (p x)) x = _ from
      fderiv_comp x (hc.differentiable _) ((hp.at_mem hx).differentiableAt (by simp)),
      ContinuousLinearMap.comp_apply, e x hx, map_smul, smul_eq_mul, mul_smul]
    rw [smul_comm]
  · simp [hf.out hx]

theorem push_ibp (hp : Submerses U p) (hf : Test U f) (hv : ContDiffOn ℝ ∞ v U)
    {w : G → G} (hw : ContDiff ℝ ∞ w)
    (e : ∀ x ∈ U, fderiv ℝ p x (v x) = w (p x)) :
    pushD p (transD v f) = transD w (pushD p f) := by
  simpa using project hp hf hv hw (a := fun _ => 1) contDiffOn_const (by simpa using e)

theorem delta_ibp (hp : Submerses U p) (hf : Test U f) (hv : ContDiffOn ℝ ∞ v U)
    {a : E → ℝ} (ha : ContDiffOn ℝ ∞ a U) {u : G}
    (e : ∀ x ∈ U, fderiv ℝ p x (v x) = a x • u) (j : ℕ) :
    deltaD p u j (transD v f) = -deltaD p u (j+1) (fun x => a x • f x) := by
  let g := pushD p (fun x => a x • f x)
  have t : Test univ g :=
    (hp.push (hf.smul_left (fun _ hx => ha.contDiffAt (hp.isOpen.mem_nhds hx)))).test
  have eq : transD (fun _ => u) g = (fun y => fderiv ℝ g y u) := by
    funext y
    simp [transD, divD]
  rw [deltaD_eq, deltaD_eq, project hp hf hv contDiff_const ha e, eq, negDirD_succ]
  change _ = -negDirD u j (-(fun y => fderiv ℝ g y u)) 0
  rw [(rapOp_negDirD u j).neg (t.fderiv_apply u).rapid, Pi.neg_apply, neg_neg]

/-! ### Continuity of the deltas -/

/-- The positive fiber distribution is of order zero after cutoff. -/
theorem obs_push (hp : Submerses U p) {j : E → ℝ} (hj : Test U j)
    (hj0 : ∀ x, 0 ≤ j x) :
    RapObs (fun f : E → F => pushD p (fun x => j x • f x) 0) := by
  have m {f : E → F} (hf : Rapid f) := hj.smul_right (fun _ _ => hf.smooth.contDiffAt)
  refine .of_bound (fun _ _ hf hg => ?_) (fun c f hf => ?_)
    ⟨0, pushD p j 0, fun f hf => ?_⟩
  · simp only [Pi.add_apply, smul_add]
    exact congrFun (hp.push_add (m hf) (m hg)) 0
  · simp_rw [Pi.smul_apply, smul_comm _ c]
    exact congrFun (hp.push_smul (m hf) c) 0
  · obtain ⟨L, hL, e⟩ := exists_dual_vector'' ℝ (pushD p (fun x => j x • f x) 0)
    simp at e
    rw [← e, ← show _ = _ from congrFun (hp.push_post (m hf) L) 0, mul_comm,
      ← smul_eq_mul, ← Pi.smul_apply, ← hp.push_smul hj]
    refine hp.push_le ((m hf).post L) (hj.smul _) (fun x _ => ?_)
    rw [map_smul, smul_eq_mul, Pi.smul_apply, smul_eq_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (hj0 x)
    exact le_trans (le_abs_self _) ((L.le_opNorm (f x)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hL).trans (hf.norm_le 0 x)))

theorem distOn_delta (hp : Submerses U p) (u : G) (n : ℕ) : DistOn U (deltaD p u n) := by
  have lin n (h : ∀ x ∈ U, ∃ A ∈ 𝓝 x, ∃ R, RapObs R ∧
      SameOn (U ∩ A) (deltaD (F := ℂ) p u n) R) : DistOn U (deltaD p u n) := by
    exact ⟨fun _ _ hf hg => hp.delta_add hf hg u n,
      fun c _ hf => hp.delta_post hf u n (ContinuousLinearMap.lsmul ℝ ℂ c), h⟩
  induction n with
  | zero =>
    apply lin
    intro x hx
    obtain ⟨j, hj, j0, e⟩ := test_cutoff isCompact_singleton hp.isOpen (singleton_subset_iff.mpr hx)
    refine ⟨_, e x rfl, _, obs_push hp hj (fun _ => (j0 _).1), fun f hf => ?_⟩
    have ef : (fun x => j x • f x) = f := by
      funext y
      by_cases hy : j y = 1
      · simp [hy]
      · simp [hf.out (x := y) (fun h => hy h.2)]
    rw [ef, deltaD_zero]
  | succ n ih =>
    apply lin
    intro x hx
    obtain ⟨v, h⟩ := hp.local_vector hx u
    obtain ⟨A, hA, ho, ha⟩ := mem_nhds_iff.mp (inter_mem (hp.isOpen.mem_nhds hx) h)
    have sub := hA.trans inter_subset_left
    have hv : ContDiffOn ℝ ∞ v A := fun y hy => (hA hy).2.1.contDiffWithinAt
    -- Locally this delta is minus the previous one applied to transD.
    have hh : DistOn A (deltaD p u (n+1)) :=
      ((ih.mono sub).transD ho hv).op_neg.congr (fun f hf => by
        simpa using congrArg Neg.neg (delta_ibp (hp.mono ho sub) (u := u)
          hf hv (a := fun _ => 1) contDiffOn_const
          (fun y hy => by simp [(hA hy).2.2]) n))
    obtain ⟨B, hb, _, hr, e⟩ := hh.loc x ha
    exact ⟨_, inter_mem (ho.mem_nhds ha) hb, _, hr, e.mono inter_subset_right⟩

end

/-! ### Fourier calculation -/

open scoped CartVolume

variable [MeasureSpace G] [BorelSpace G] [Cartesian G] [CartesianVol G]

omit [SchAPI] [FiniteDimensional ℝ G] [MeasureSpace G] [BorelSpace G] [CartesianVol G] in
theorem neg_pair (x y : G) : pairing x (-y) = - pairing x y :=
  (pairingL x).map_neg y

omit [FiniteDimensional ℝ G] in
theorem fourier_D (u y : G) (j : ℕ) {g : G → ℂ} (hg : Rapid g) :
    iSFT (negDirD u j g) y = (Complex.I * pairing u y)^j * iSFT g y := by
  induction j generalizing g with
  | zero => rw [negDirD_zero, pow_zero, one_mul]
  | succ j ih =>
    let h := fun x => fderiv ℝ g x u
    have e : iSFT (-h) y = (Complex.I * pairing u y) * iSFT g y := by
      have F : SFT (-h) = - SFT h := rapOp_SFT.neg (hg.fderiv_apply u)
      rw [iSFT, F, Pi.neg_apply, hg.SFT_fderiv u]
      simp [iSFT, neg_pair]
    exact (ih (hg.fderiv_apply u).neg).trans (by rw [e, ← mul_assoc, pow_succ])

omit [SchAPI] [FiniteDimensional ℝ G] [BorelSpace G] [CartesianVol G] in
theorem sft_zero (g : G → ℂ) : SFT g 0 = sftConst G * ∫ y, g y := by simp [SFT]

omit [SchAPI] [MeasureSpace G] [BorelSpace G] [Cartesian G] [CartesianVol G]
  [FiniteDimensional ℝ G] in
theorem cnz : (sftConst G : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (by unfold sftConst; positivity)

variable [NormedSpace ℂ F]

theorem wave_coord (hp : Submerses U p) (hf : Test U f) (L : F →L[ℂ] ℂ) (y : G) :
    L (waveD p f y) = (sftConst G : ℂ)⁻¹ * iSFT (fun z => L (pushD p f z)) y := by
  let a (z : G) := Complex.exp (Complex.I * pairing z y)
  have ca : Continuous a := Complex.continuous_exp.comp (continuous_const.mul
    (Complex.continuous_ofReal.comp ((pairingL.flip y).continuous)))
  let M (z : G) : F →L[ℝ] F := ContinuousLinearMap.lsmul ℝ ℂ (a z)
  have cm : Continuous M := (ContinuousLinearMap.lsmul ℝ ℂ).continuous.comp ca
  have hi := (hp.test_push hf).integrable_clm (fun _ _ => cm.continuousAt)
  rw [iSFT, SFT, inv_mul_cancel_left₀ cnz]
  calc
    _ = L (∫ z, M z (pushD p f z)) := congrArg L (hp.dual_clm hf cm)
    _ = ∫ z, L (M z (pushD p f z)) :=
      ((L.restrictScalars ℝ).integral_comp_comm hi).symm
    _ = _ := by
      congr 1
      ext1 z
      change L (a z • _) = _
      rw [L.map_smul, pairing_comm (-y), neg_pair, Complex.ofReal_neg, neg_mul_neg]
      rfl

def mw (p : E → G) (f : E → F) (u : G) (j : ℕ) (y : G) : F :=
  (Complex.I * pairing u y)^j • waveD p f y

theorem mw_coord (hp : Submerses U p) (hf : Test U f) (u : G) (j : ℕ) (L : F →L[ℂ] ℂ) :
    (fun y => L (mw p f u j y)) =
    (sftConst G : ℂ)⁻¹ • iSFT (fun z => L (negDirD u j (pushD p f) z)) := by
  have h := (hp.test_push hf).rapid
  let g := fun z => L (pushD p f z)
  have hg : Rapid g := h.post (L.restrictScalars ℝ)
  rw [show (fun z => L (negDirD u j (pushD p f) z)) = negDirD u j g from
    (negDirD_post u j h (L.restrictScalars ℝ)).symm]
  funext y
  rw [mw, L.map_smul, wave_coord hp hf, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    fourier_D _ _ _ hg, mul_left_comm]

theorem rapid_wave_moment (hp : Submerses U p) (hf : Test U f) (u : G) (j : ℕ) :
    Rapid (mw p f u j) := by
  have h := ((hp.test_push hf).negDirD u j).rapid
  have r (L : F →L[ℂ] ℂ) : Rapid (fun y => L (mw p f u j y)) := by
    rw [mw_coord hp hf]
    exact (h.post (L.restrictScalars ℝ)).isft.smul _
  have : Module.Finite ℂ F := Module.Finite.of_restrictScalars_finite ℝ ℂ F
  let b := Module.finBasis ℂ F
  rw [show mw p f u j = (fun y => ∑ i, b.coord i (mw p f u j y) • b i) from
    funext fun _ => (b.sum_repr _).symm]
  exact rapid_sum' fun i _ => (r (b.coord i).toContinuousLinearMap).post
    ((ContinuousLinearMap.lsmul ℝ ℂ).flip (b i))

omit [FiniteDimensional ℝ G] in
theorem i_integral (g : G → ℂ) (hg : Rapid g) :
    (∫ y, ((sftConst G : ℂ)⁻¹ • iSFT g) y) =
    (2 * π)^(Module.finrank ℝ G) • g 0 := by
  have e : (∫ y, iSFT g y) = (sftConst G : ℂ)⁻¹ * g 0 := by
    rw [eq_inv_mul_iff_mul_eq₀ cnz, ← sft_zero, hg.SFT_iSFT]
  have r : (sftConst G)⁻¹ ^ 2 = (2 * π)^(Module.finrank ℝ G) := by
    rw [sftConst, ← inv_pow, inv_inv, pow_right_comm, Real.sq_sqrt (by positivity)]
  simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul]
  rw [e, ← mul_assoc, ← pow_two, ← Complex.ofReal_inv, ← Complex.ofReal_pow, r,
    Complex.real_smul]

theorem moment_delta (hp : Submerses U p) (hf : Test U f) (u : G) (j : ℕ) :
    (∫ y, mw p f u j y) = (2 * π)^(Module.finrank ℝ G) • deltaD p u j f := by
  have hi : Integrable (mw p f u j) := (rapid_wave_moment hp hf u j).integrable
  suffices h : ∀ L : F →L[ℂ] ℂ, L (∫ y, mw p f u j y) =
      L ((2 * π)^(Module.finrank ℝ G) • deltaD p u j f) by
    have : Module.Finite ℂ F := Module.Finite.of_restrictScalars_finite ℝ ℂ F
    let b := Module.finBasis ℂ F
    apply b.repr.injective
    ext i
    exact h (b.coord i).toContinuousLinearMap
  intro L
  have h := ((hp.test_push hf).negDirD u j).rapid
  let g z := L (negDirD u j (pushD p f) z)
  calc
    _ = ∫ y, L (mw p f u j y) := ((L.restrictScalars ℝ).integral_comp_comm hi).symm
    _ = (2 * π)^(Module.finrank ℝ G) • g 0 := by
      rw [mw_coord hp hf]
      exact i_integral g (h.post (L.restrictScalars ℝ))
    _ = _ := ((L.restrictScalars ℝ).map_smul _ _).symm

end Volume

/-! ### Cutting off around the zero set -/

omit [FiniteDimensional ℝ E] in
theorem growth {g f : E → ℂ} {j : ℂ → ℂ}
    (hg : Rapid g) (hf : Rapid f) (hj : Rapid j) (k : ℕ) :
    ∃ C : ℝ, ∀ r : ℝ, 1 ≤ r → spn k ((j ∘ (r • g)) * f) ≤ C * r ^ k := by
  let M := max 1 (spn k g)
  refine ⟨2^k * (k.factorial * spn k j * M ^ k) * spn k f, fun r hr => ?_⟩
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  have one : 1 ≤ r * M := one_le_mul_of_one_le_of_one_le hr (le_max_left ..)
  have ha := hg.smul r
  have bd (i) (hi : i ≤ k) (x : E) :
      ‖iteratedFDeriv ℝ i (j ∘ (r • g)) x‖ ≤
      k.factorial * spn k j * (r * M)^k * (1+‖x‖)^0 := by
    have hD (m : ℕ) (hm : 1 ≤ m) (hm' : m ≤ i) :
        ‖iteratedFDeriv ℝ m (r • g) x‖ ≤ (r * M)^m := by
      apply (ha.norm_iter_le (hm'.trans hi) x).trans
      rw [hg.spn_smul, Real.norm_of_nonneg hr0]
      exact (mul_le_mul_of_nonneg_left (le_max_right _ _) hr0).trans (le_self_pow₀ one (by omega))

    rw [pow_zero, mul_one]
    refine (norm_iteratedFDeriv_comp_le hj.smooth ha.smooth (WithTop.coe_le_coe.mpr le_top) x
      (fun m hm => hj.norm_iter_le (hm.trans hi) _) hD).trans ?_
    have fac : (i.factorial : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_le hi
    exact mul_le_mul (mul_le_mul_of_nonneg_right fac (spn_nonneg ..))
      (pow_le_pow_right₀ one hi) (by positivity) (by positivity)
  apply (hf.spn_temp_mul (hj.smooth.comp ha.smooth) bd).trans
  rw [mul_pow, Nat.add_zero]
  exact le_of_eq (by ring)

/-- Near support, the factor `j(r g)` is identical to `(r g)^(k+1)`; off
support their difference doesn't contribute. But after applying the
distribution to a test times this factor, the result only grows like
`r^k`, by compactness of the support of `j`. -/
theorem order_zero {T : (E → ℂ) → ℂ} {f : E → ℂ} (h : RapObs T)
    {A : ℝ} {k : ℕ} (hb : ∀ ⦃a⦄, Rapid a → ‖T a‖ ≤ A * spn k a) (hu : IsOpen U)
    {g : E → ℂ} (hz : SameOn (U ∩ {x | g x ≠ 0}) T 0)
    (hg : ContDiffOn ℝ ∞ g U) (hf : Test U f) :
    T (g^(k+1) * f) = 0 := by
  obtain ⟨χ, hχ, _, eh⟩ := test_cutoff hf.compact hu hf.sub
  let l x := χ x • g x
  have sm x (hx : x ∈ U) := hg.contDiffAt (hu.mem_nhds hx)
  have hl : Test U l := hχ.smul_right sm
  obtain ⟨j, hj, ej⟩ : ∃ j : ℂ → ℂ, Rapid j ∧ j =ᶠ[𝓝 0] (fun z => z^(k+1)) := by
    obtain ⟨w, hw, _, ew⟩ := test_cutoff (isCompact_singleton (x := (0 : ℂ)))
      isOpen_univ (subset_univ _)
    refine ⟨_, (hw.smul_right (fun _ _ => contDiffAt_id.pow (k+1))).rapid, ?_⟩
    filter_upwards [ew _ rfl] with z hz' using by simp [hz']
  let y := ‖T (g^(k+1) * f)‖
  obtain ⟨C, hc⟩ := growth hl.rapid hf.rapid hj k
  let D := |A| * C
  suffices step : ∀ r : ℝ, 1 ≤ r → r * y ≤ D by
    refine norm_le_zero_iff.mp (le_of_not_gt (fun hy => ?_))
    exact (div_lt_iff₀ hy |>.mp
      (lt_add_of_le_of_pos (le_max_left (D / y) 1) zero_lt_one)).not_ge
      (step _ ((le_max_right ..).trans (le_add_of_nonneg_right zero_le_one)))
  intro r hr
  let f₁ := (j ∘ (r • l)) * f
  let f₂ := r^(k+1) • (g^(k+1) * f)
  have hm := (hl.rapid.smul r)
  have h₁ : Test (tsupport f) f₁ := hf.on_tsupport.mul_left
    (fun _ _ => (hj.smooth.comp hm.smooth).contDiffAt)
  have h₂' : Test (tsupport f) (g^(k+1) * f) :=
    hf.on_tsupport.mul_left (fun _ hx => (sm _ (hf.sub hx)).pow _)
  have h₂ : Test (tsupport f) f₂ := h₂'.smul _
  have he : T (f₁ - f₂) = 0 := by
    have t := h₁.subtract h₂
    refine hz (t.on_tsupport.mono (fun x hx => ⟨hf.sub (t.sub hx), ?_⟩))
    intro (h0 : g x = 0)
    have e : (r • l) x = 0 := by simp [l, h0]
    rw [← e] at ej
    refine (notMem_tsupport_iff_eventuallyEq (f := f₁-f₂)).mpr ?_ hx
    filter_upwards [ej.comp_tendsto (hm.continuous.continuousAt), eh x (t.sub hx)]
      with z hez hχz
    simp only [Pi.sub_apply, f₁, Pi.mul_apply, hez]
    simp [f₂, l, hχz, Complex.real_smul, mul_pow, mul_assoc]
  rw [h.sub h₁.rapid h₂.rapid, sub_eq_zero] at he
  have hr0 := zero_lt_one.trans_le hr
  refine le_of_mul_le_mul_right ?_ (pow_pos hr0 k)
  calc
    (r*y) * r^k = ‖T f₁‖ := by
      rw [he, h.smul _ h₂'.rapid, norm_smul, Real.norm_of_nonneg (pow_nonneg hr0.le _), pow_succ]
      dsimp [y]; ring
    _ ≤ |A| * spn k f₁ := (hb h₁.rapid).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (spn_nonneg ..))
    _ ≤ D * r^k := by
      unfold D
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hc r hr) (abs_nonneg _)

public theorem make : DistAPI where
  push_ibp := fun hp hf hv hw e => push_ibp hp hf hv hw e
  delta_ibp := fun hp hf hv ha e => delta_ibp hp hf hv ha e
  distOn_delta := fun hp => distOn_delta hp
  rapid_wave_moment := fun hp hf => rapid_wave_moment hp hf
  moment_delta := fun hp hf => moment_delta hp hf
  rapObs_pow_zero := fun h => order_zero h

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Tree.Dist.make

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.Dist
