module

public import OAI.MathematicalPhysics.NewtonianGravity.Five.Free
public import OAI.MathematicalPhysics.NewtonianGravity.Five.Hamilton
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Five.Kinetic

open Hamilton MeasureTheory Filter Set Topology
open scoped InnerProductSpace NNReal BoundedContinuousFunction
open scoped FastWave FastNormed

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local notation "X" => Wave E

section Speed

open scoped ComplexConjugate

variable {h r : ℝ} {x : Wave E} {dx : Grad E}

private def dilateGrad (r : ℝ) (dx : Grad E) : Grad E :=
  WithLp.toLp 2 fun i => (r⁻¹ : ℝ) • dilate r (dx i)

private lemma norm_dilateGrad (r : ℝ) (dx : Grad E) :
    ‖dilateGrad r dx‖ ^ 2 = (r⁻¹) ^ 2 * ‖dx‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2 _ dx, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ‖(r⁻¹ : ℝ) • dilate r (dx i)‖ ^ 2 = _
  rw [norm_smul, LinearIsometryEquiv.norm_map, mul_pow, Real.norm_eq_abs, sq_abs]

private lemma dilate_hasGrad (hx : HasGrad x dx) (hr : 0 < r) :
    HasGrad (dilate r x) (dilateGrad r dx) := by
  have hc : Continuous (fun z : X × Grad E => (dilate r z.1, dilateGrad r z.2)) := by
    unfold dilateGrad; fun_prop
  refine closure_minimal ?_ (isClosed_closure.preimage hc) hx
  rintro _ ⟨f, hf, rfl⟩
  let L : E →L[ℝ] E := r⁻¹ • .id ..
  let c : ℂ := dilateScale E r
  have hl : HasCompactSupport (fun x => f (L x)) :=
    hf.comp_homeomorph (.smul (Units.mk0 r hr.ne')⁻¹)
  have hs : HasCompactSupport (fun x => c * f (L x)) := hl.mul_left
  refine hasGrad_of_smooth hs (contDiff_const.mul (f.smooth'.comp L.contDiff))
    (dilate_rep hr _ (f.coeFn_toLp 2 volume)) (fun i => ?_)
  refine (ae_real r⁻¹ (dilate_rep hr _ (grad_ae f i))).trans (.of_forall fun p => ?_)
  have df := (f.differentiableAt (x := L p)).hasFDerivAt
  change _ = fderiv ℝ (fun x => c * (f ∘ L) x) p (stdOrthonormalBasis ℝ E i)
  rw [((df.comp p L.hasFDerivAt).const_mul c).fderiv]
  change r⁻¹ • (c * _) = c * fderiv ℝ f (L p) (r⁻¹ • stdOrthonormalBasis ℝ E i)
  rw [map_smul, mul_smul_comm]
  rfl

private lemma dilate_expect (f : E → ℝ) (x : X) (hr : 0 < r) :
    (∫ p, f (r⁻¹ • p) * ‖dilate r x p‖ ^ 2) = ∫ p, f p * ‖x p‖ ^ 2 := by
  calc
    _ = ∫ p, dilateScale E r ^ 2 * (f (r⁻¹ • p) * ‖x (r⁻¹ • p)‖ ^ 2) := by
      apply integral_congr_ae
      filter_upwards [dilate_ae hr x] with p hp
      rw [hp, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_left_comm]
    _ = _ := by
      rw [integral_const_mul, dilateScale_sq hr,
        volume.integral_comp_inv_smul_of_nonneg (fun p => f p * ‖x p‖ ^ 2) hr.le,
        smul_eq_mul, inv_mul_cancel_left₀ (pow_ne_zero _ hr.ne')]

public lemma pot_integrable (S : System E) (hx : HasGrad x dx) :
    Integrable (fun p => S.pot p * ‖x p‖ ^ 2) := by
  have hi := (S.wellPosed zero_lt_one).integrable hx hx
  simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul] at hi
  exact hi.re

public lemma re_pot_integral (S : System E) (x : X) :
    (∫ p, S.pot p * ⟪x p, x p⟫_ℂ).re = ∫ p, S.pot p * ‖x p‖ ^ 2 := by
  simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, integral_complex_ofReal, Complex.ofReal_re]

private def absPot (S : System E) : System E :=
  { S with pair i := { S.pair i with c := |(S.pair i).c| } }

variable {S : System E} {a : ℝ}

omit [MeasurableSpace E] [BorelSpace E] in
private lemma pot_bound (ha : ∀ i, (S.pair i).alpha ≤ a) (hr : 1 ≤ r) (p : E) :
    S.pot (r⁻¹ • p) ≤ r ^ a * (absPot S).pot p := by
  have hp := zero_lt_one.trans_le hr
  rw [System.pot, System.pot, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  let P := S.pair i
  change P.c * ‖P.Q (r⁻¹ • p)‖ ^ (-P.alpha) ≤
    _ * (|P.c| * ‖P.Q p‖ ^ (-P.alpha))
  rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
    Real.mul_rpow (inv_nonneg.mpr hp.le) (norm_nonneg _), Real.inv_rpow hp.le,
    ← Real.rpow_neg hp.le, neg_neg, mul_left_comm]
  exact mul_le_mul_of_nonneg (Real.rpow_le_rpow_of_exponent_le hr (ha i))
    (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) (by positivity) (by positivity)

private lemma pot_coercive (ha : ∀ i, (S.pair i).alpha ≤ a) :
    ∃ C, 0 ≤ C ∧ ∀ {x dx r}, HasGrad x dx → 1 ≤ r →
      (∫ p, S.pot p * ⟪x p, x p⟫_ℂ).re ≤
        r ^ a * (1 / 4 * ((r⁻¹) ^ 2 * ‖dx‖ ^ 2) + C * ‖x‖ ^ 2) := by
  obtain ⟨C, hC⟩ := Hamilton.small (absPot S) (1 / 4) (by norm_num)
  refine ⟨max C 0, le_max_right _ _, fun {x dx r} hx hr => ?_⟩
  have hp := zero_lt_one.trans_le hr
  have hdx := dilate_hasGrad hx hp
  rw [re_pot_integral, ← dilate_expect _ x hp]
  by_cases hi : Integrable (fun p => S.pot (r⁻¹ • p) * ‖dilate r x p‖ ^ 2)
  · specialize hC _ _ hdx
    rw [re_pot_integral, norm_dilateGrad, LinearIsometryEquiv.norm_map] at hC
    have he := hC.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (le_max_left C 0) (sq_nonneg _)))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left he (Real.rpow_nonneg hp.le a))
    rw [← integral_const_mul]
    refine integral_mono hi ((pot_integrable _ hdx).const_mul _) fun p => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (pot_bound ha hr p) (sq_nonneg _)
  · rw [integral_undef hi]
    exact mul_nonneg (Real.rpow_nonneg hp.le _) (add_nonneg
      (mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
      (mul_nonneg (le_max_right _ _) (sq_nonneg _)))

/-- Inverse speed scale (capped at one). -/
private def rate (a h : ℝ) : ℝ := (min h 1) ^ (a / (2 - a))

private lemma rate_pos (a) (hh : 0 < h) : 0 < rate a h :=
  Real.rpow_pos_of_pos (lt_min hh zero_lt_one) _

private lemma rate_le_one (ha : 0 < a) (ha' : a < 2) (hh : 0 < h) : rate a h ≤ 1 :=
  Real.rpow_le_one (le_min hh.le zero_le_one) (min_le_right _ _)
    (div_nonneg ha.le (sub_nonneg.mpr ha'.le))

private lemma rate_eq (hh : 0 < h) (ha' : a < 2) :
    rate a h ^ 2 * ((min h 1 * rate a h)⁻¹) ^ a = 1 := by
  have hb : 0 < min h 1 := lt_min hh zero_lt_one
  have hg := rate_pos a hh
  rw [Real.inv_rpow (mul_pos hb hg).le,
    Real.mul_rpow hb.le hg.le, rate, ← Real.rpow_mul hb.le,
    ← Real.rpow_add hb, ← Real.rpow_neg hb.le,
    ← Real.rpow_mul_natCast hb.le, ← Real.rpow_add hb]
  have he : a / (2 - a) * (2 : ℝ) + -(a + a / (2 - a) * a) = 0 := by
    vector [sub_pos.mpr ha']
  norm_num only [Nat.cast_ofNat, he, Real.rpow_zero]

private lemma pot_scaled (ha : ∀ i, (S.pair i).alpha ≤ a) (hap : 0 < a) (ha' : a < 2) :
    ∃ C, 0 ≤ C ∧ ∀ {x dx h}, HasGrad x dx → 0 < h →
      rate a h ^ 2 * (∫ p, S.pot p * ⟪x p, x p⟫_ℂ).re ≤
        1 / 4 * (rate a h * h * ‖dx‖) ^ 2 + C * ‖x‖ ^ 2 := by
  obtain ⟨C, hC, hc⟩ := pot_coercive ha
  refine ⟨C, hC, fun {x dx h} hx hh => ?_⟩
  have hg := rate_pos a hh
  have hb : 0 < min h 1 := lt_min hh zero_lt_one
  have hr : 1 ≤ (min h 1 * rate a h)⁻¹ :=
    (one_le_inv₀ (mul_pos hb hg)).mpr
      ((mul_le_of_le_one_left hg.le (min_le_right _ _)).trans (rate_le_one hap ha' hh))
  refine (mul_le_mul_of_nonneg_left (hc hx hr) (sq_nonneg _)).trans ?_
  rw [← mul_assoc, rate_eq hh ha', inv_inv, one_mul, mul_comm (min ..), ← mul_pow]
  have hi := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (min_le_left h 1) hg.le) (norm_nonneg dx)
  exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (mul_nonneg (mul_nonneg hg.le hb.le) (norm_nonneg _)) hi _) (by norm_num)) le_rfl

variable {y : Wave E}

/-- Witness to the graph condition. -/
@[expose] public def Witness (S : System E) (h : ℝ) (x y : X) (dx : Grad E) : Prop :=
  HasGrad x dx ∧ ∀ z dz, HasGrad z dz → form S.pot h z dz x dx = ⟪z, y⟫_ℂ

/-- Control of the kinetic form by the energy and hence graph norm,
in the combination needed for both position and momentum estimates. -/
private lemma gradient_bound (ha : ∀ i, (S.pair i).alpha ≤ a) (hap : 0 < a) (ha' : a < 2) :
    ∃ C, 0 ≤ C ∧ ∀ {x y dx h r L}, Witness S h x y dx → 0 < h → 0 < r → 0 ≤ L →
      ‖x‖ * (L / r * (h * ‖dx‖)) ≤ L * C / (rate a h * r) * (‖x‖ + ‖y‖) ^ 2 := by
  obtain ⟨C, hC, hc⟩ := pot_scaled ha hap ha'
  refine ⟨C + 1, by positivity, fun {x y dx h r L} hxy hh hr hL => ?_⟩
  have he := hxy.2 _ _ hxy.1
  rw [form, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul] at he
  let K := rate a h * h * ‖dx‖
  let V := (∫ p, S.pot p * ⟪x p, x p⟫_ℂ).re
  have he' : 1 / 2 * K ^ 2 - rate a h ^ 2 * V ≤ ‖x‖ * ‖y‖ := by
    have hl := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) x y)
    rw [← he, Complex.sub_re, Complex.ofReal_re] at hl
    change h ^ 2 / 2 * ‖dx‖ ^ 2 - V ≤ ‖x‖ * ‖y‖ at hl
    rw [show 1 / 2 * K ^ 2 = rate a h ^ 2 * (h ^ 2 / 2 * ‖dx‖ ^ 2) from by unfold K; vector,
      ← mul_sub]
    exact (mul_le_mul_of_nonneg_left hl (sq_nonneg _)).trans
      (mul_le_of_le_one_left (by positivity)
        (pow_le_one₀ (rate_pos a hh).le (rate_le_one hap ha' hh)))
  have hu : rate a h ^ 2 * V ≤ 1 / 4 * K ^ 2 + C * ‖x‖ ^ 2 := hc hxy.1 hh
  have hk : K * ‖x‖ ≤ (C + 1) * (‖x‖ + ‖y‖) ^ 2 := by
    have hb := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg x)
      (le_add_of_nonneg_right (norm_nonneg y)) 2) hC
    linarith only [he', hu, sq_nonneg (K / 2 - ‖x‖), hb, sq_nonneg ‖y‖,
      mul_nonneg (norm_nonneg x) (norm_nonneg y)]
  rw [mul_div_right_comm, mul_assoc]
  have hp := rate_pos a hh
  refine Eq.trans_le ?_ (mul_le_mul_of_nonneg_left hk (by positivity))
  unfold K
  vector [hr, hp]

variable {χ : E → ℝ}

private lemma conj_form (S : System E) (h : ℝ) (x y : X) (dx dy : Grad E) :
    conj (form S.pot h y dy x dx) = form S.pot h x dx y dy := by
  unfold form
  simp only [map_sub, map_mul, Complex.conj_ofReal, inner_conj_symm, ← integral_conj]

/-- In the commutator with a spatial cutoff the potential cancels
and only first derivatives are needed. -/
private lemma current (hxy : Witness S h x y dx) (hc : Test χ) (hr : 0 < r) :
    ⟪y, cut χ r x⟫_ℂ - ⟪x, cut χ r y⟫_ℂ =
      (h ^ 2 / 2 : ℝ) * (r⁻¹ • ∑ i, (⟪dx i, cut (diff i χ) r x⟫_ℂ -
        ⟪cut (diff i χ) r x, dx i⟫_ℂ)) := by
  have he := hxy.2 _ _ ((deriv_of_hasGrad hxy.1).cut_hasGrad hc hr)
  rw [← inner_conj_symm, ← hc.symmetry, ← he, conj_form, form, form]
  have hpot : (∫ p, S.pot p * ⟪x p, cut χ r x p⟫_ℂ) =
      ∫ p, S.pot p * ⟪cut χ r x p, x p⟫_ℂ := by
    apply integral_congr_ae
    filter_upwards [hc.cut_ae r x] with p hp
    rw [hp, RCLike.inner_apply, RCLike.inner_apply]
    vector
  rw [hpot, sub_sub_sub_cancel_right, ← mul_sub, cut_comm hc]

private lemma cross_bound (hc : Test χ) :
    ∃ C, 0 ≤ C ∧ ∀ (x : X) (dx : Grad E) (r : ℝ),
      ‖∑ i, (⟪dx i, cut (diff i χ) r x⟫_ℂ - ⟪cut (diff i χ) r x, dx i⟫_ℂ)‖ ≤
        C * ‖dx‖ * ‖x‖ := by
  choose B hB hb using fun i => (hc.deriv i).bound_cut
  refine ⟨∑ i, (B i + B i), Finset.sum_nonneg (fun i _ => add_nonneg (hB i) (hB i)),
    fun x dx r => ?_⟩
  rw [Finset.sum_mul, Finset.sum_mul]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
  have hk : ‖⟪dx i, cut (diff i χ) r x⟫_ℂ‖ ≤ B i * ‖dx‖ * ‖x‖ := by
    rw [mul_comm (B i), mul_assoc]
    refine (norm_inner_le_norm ..).trans (mul_le_mul (PiLp.norm_apply_le ..)
      ((cut ..).le_of_opNorm_le (hb i r) x) (norm_nonneg _) (norm_nonneg _))
  rw [add_mul, add_mul]
  exact (norm_sub_le ..).trans (add_le_add hk ((norm_inner_symm ..).trans_le hk))

/-- Variation of a position cutoff expectation via mean value theorem. -/
private lemma speed_position (ha : ∀ i, (S.pair i).alpha ≤ a) (hap : 0 < a) (ha' : a < 2)
    (hc : Test χ) :
    ∃ C, 0 ≤ C ∧ ∀ {h r x y}, 0 < h → 0 < r → graph S.pot h x y → ∀ t,
      ‖⟪evolution S.pot h t x, cut χ r (evolution S.pot h t x)⟫_ℂ -
        ⟪x, cut χ r x⟫_ℂ‖ ≤
          C / (rate a h * r) * (‖x‖ + ‖y‖) ^ 2 * |t| := by
  obtain ⟨B, hB, hb⟩ := gradient_bound ha hap ha'
  obtain ⟨C, hC, hcross⟩ := cross_bound hc
  refine ⟨C / 2 * B, by positivity, fun {h r x y} hh hr hxy t => ?_⟩
  let u s := evolution S.pot h s x
  let v s := evolution S.pot h s y
  let f s := ⟪u s, cut χ r (u s)⟫_ℂ
  have ev := (S.wellPosed hh).isEvolution
  have df s : HasDerivAt f
      (Complex.I / h * (⟪v s, cut χ r (u s)⟫_ℂ - ⟪u s, cut χ r (v s)⟫_ℂ)) s := by
    have du : HasDerivAt u ((-Complex.I / h) • v s) s := ev.equation hxy s
    have dcu := ((cut χ r).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s du
    have he := du.inner ℂ dcu
    rw [ContinuousLinearMap.coe_restrictScalars', map_smul, inner_smul_right,
      inner_smul_left] at he
    refine he.congr_deriv ?_
    rw [Function.comp_apply]
    vector
  have hz : f 0 = _ := congrArg (fun z => ⟪z, cut χ r z⟫_ℂ) (ev.zero x)
  change ‖f t - _‖ ≤ _
  rw [← hz, ← show ‖t - 0‖ = |t| from by rw [sub_zero, Real.norm_eq_abs]]
  refine convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun s _ => (df s).differentiableAt) ?_ (mem_univ _) (mem_univ _)
  intro s _
  obtain ⟨d, hd⟩ := ev.comm hxy s
  change Witness S h (u s) (v s) d at hd
  rw [(df s).deriv, current hd hc hr, norm_mul, norm_div, Complex.norm_I, Complex.norm_real,
    Real.norm_of_nonneg hh.le, norm_mul, Complex.norm_real, norm_smul,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  -- Use energy and unitarity at s.
  rw [← mul_assoc, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_left (hcross ..) (by positivity)).trans ?_
  have he := hb hd hh hr (div_nonneg hC zero_le_two)
  have hx : ‖u s‖ = ‖x‖ := LinearIsometryEquiv.norm_map _ _
  rw [hx, show ‖v s‖ = ‖y‖ by exact LinearIsometryEquiv.norm_map _ _] at he
  exact Eq.trans_le (by vector [hh, hx]) he

/-- Momentum cutoff expectation differs from total mass by at most
a constant times speed scale over cutoff scale (for bounded graph norm). -/
private lemma speed_momentum (ha : ∀ i, (S.pair i).alpha ≤ a) (hap : 0 < a) (ha' : a < 2)
    (hc : Test χ) {L : ℝ} (hL : 0 ≤ L) (hf : ∀ p, |χ p - 1| ≤ L * ‖p‖) :
    ∃ C, 0 ≤ C ∧ ∀ {h r x y}, 0 < h → 0 < r → graph S.pot h x y →
      ‖⟪fourierH h x, cut χ r (fourierH h x)⟫_ℂ - ⟪x, x⟫_ℂ‖ ≤
        C / (rate a h * r) * (‖x‖ + ‖y‖) ^ 2 := by
  obtain ⟨B, hB, hb⟩ := gradient_bound ha hap ha'
  refine ⟨L * B, by positivity, fun {h r x y} hh hr hxy => ?_⟩
  obtain ⟨d, hd⟩ := hxy
  obtain ⟨hi, he⟩ := (deriv_of_hasGrad hd.1).moment hh
  let f := fourierH h x
  have he' : ‖cut χ r f - f‖ ≤ (L / r) * (h * ‖d‖) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Wave.norm_sq, mul_pow, mul_pow h, ← he, ← integral_const_mul]
    apply integral_mono_ae (Wave.integrable_sq _) (hi.const_mul _)
    filter_upwards [Lp.coeFn_sub (cut χ r f) f, hc.cut_ae r f] with p hp hcp
    rw [hp, Pi.sub_apply, hcp]
    rw [← sub_one_mul, norm_mul, mul_pow, ← mul_assoc, ← mul_pow (L / r),
      ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    refine pow_le_pow_left₀ (abs_nonneg _) ((hf _).trans_eq ?_) _
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), ← mul_assoc, div_eq_mul_inv]
  rw [← (fourierH h).inner_map_map x, ← inner_sub_right]
  refine (norm_inner_le_norm ..).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  exact (mul_le_mul_of_nonneg_left he' (norm_nonneg _)).trans (hb hd hh hr hL)

end Speed

variable {S : System E} {ι : Type} {l : Filter ι}

/-! ## Measuring loss of mass through a cutoff -/

/-- Smooth compactly supported cutoff. -/
public structure Bump (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  f : E → ℝ
  test : Test f
  bound (x : E) : f x ∈ Icc 0 1

namespace Bump

section
omit [MeasurableSpace E] [BorelSpace E]

private lemma exists_eq {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (h : K ⊆ U) :
    ∃ b : Bump E, tsupport b.f ⊆ U ∧ ∀ x ∈ K, b.f x = 1 := by
  obtain ⟨f, hf, hr, he, L, hL, hU, hs⟩ := exists_bump hK hU h
  have ht : tsupport f ⊆ L := closure_minimal hs hL.isClosed
  exact ⟨⟨f, ⟨hf, hL.of_isClosed_subset (isClosed_tsupport f) ht⟩, hr⟩,
    ht.trans hU, fun x hx => (he x hx).self_of_nhds⟩

omit [FiniteDimensional ℝ E]

private lemma one (b : Bump E) (x : E) : ‖(b.f x : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (b.bound x).1]
  exact (b.bound x).2

private def atInf (b : Bump E) : C(OnePoint E, ℝ) :=
  OnePoint.continuousMapMk ⟨b.f, b.test.1.continuous⟩ 0
    (tendsto_const_nhds.congr' (hasCompactSupport_iff_eventuallyEq.mp b.test.2).symm)

variable {Y : Type} [MeasurableSpace Y] (b : Bump E)

private def loss (μ : ProbabilityMeasure Y) (r : ℝ) (g : Y → E) : ℝ :=
  ∫ y, 1 - b.f (r⁻¹ • g y) ∂μ

private def bcf [TopologicalSpace Y] (r : ℝ) {g : Y → E} (hg : Continuous g) : Y →ᵇ ℝ :=
  .ofNormedAddCommGroup (fun y => b.f (r⁻¹ • g y))
    (b.test.1.continuous.comp (hg.const_smul _)) 1
    (fun _ => (Complex.norm_real _).symm.trans_le (b.one _))

private lemma loss_nonneg (μ : ProbabilityMeasure Y) (r : ℝ) (g : Y → E) :
    0 ≤ b.loss μ r g :=
  integral_nonneg fun _ => sub_nonneg.mpr (b.bound _).2

private lemma tail [TopologicalSpace Y] [OpensMeasurableSpace Y]
    (μ : ProbabilityMeasure Y) (r : ℝ) {g : Y → E} (hg : Continuous g)
    {s : Set Y} (hs : MeasurableSet s)
    (hz : ∀ y ∈ s, b.f (r⁻¹ • g y) = 0) :
    (μ s : ℝ) ≤ b.loss μ r g := by
  change μ.toMeasure.real s ≤ _
  rw [← integral_indicator_one hs]
  refine integral_mono ((integrable_const _).indicator hs)
    ((integrable_const (1 : ℝ)).sub ((b.bcf r hg).integrable μ.toMeasure)) fun y => ?_
  change _ ≤ 1 - b.f (r⁻¹ • g y)
  by_cases hy : y ∈ s
  · rw [indicator_of_mem hy, hz _ hy, sub_zero]; exact le_rfl
  · rw [indicator_of_notMem hy]; exact sub_nonneg.mpr (b.bound _).2

end

omit [MeasurableSpace E] [BorelSpace E] in
private lemma small_loss {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y] (μ : ProbabilityMeasure Y)
    [μ.toMeasure.InnerRegularCompactLTTop] {g : Y → E} (hg : Continuous g)
    {U : Set E} (hU : IsOpen U) (ha : ∀ᵐ y ∂μ.toMeasure, g y ∈ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : Bump E, tsupport b.f ⊆ U ∧ b.loss μ 1 g < ε := by
  have hu := (hU.preimage hg).measurableSet
  obtain ⟨K, hK, hc, hk⟩ := hu.exists_isCompact_sdiff_lt (measure_ne_top μ _)
    (ENNReal.ofReal_pos.mpr hε).ne'
  obtain ⟨b, hb, he⟩ := exists_eq (hc.image hg) hU (image_subset_iff.mpr hK)
  have hd := hu.diff hc.measurableSet
  refine ⟨b, hb, lt_of_le_of_lt ?_ (ENNReal.toReal_lt_of_lt_ofReal hk)⟩
  rw [← measureReal_def, ← integral_indicator_one hd]
  refine integral_mono_ae ((integrable_const (1 : ℝ)).sub ((b.bcf 1 hg).integrable μ.toMeasure))
    ((integrable_const _).indicator hd) ?_
  refine ha.mono fun y hy => ?_
  change 1 - b.f ((1 : ℝ)⁻¹ • g y) ≤ _
  rw [inv_one, one_smul]
  by_cases hk : y ∈ K
  · rw [he _ (mem_image_of_mem g hk), sub_self, indicator_of_notMem (fun h => h.2 hk)]
  · rw [indicator_of_mem (show y ∈ g ⁻¹' U \ K from ⟨hy, hk⟩)]
    exact sub_le_self _ (b.bound _).1

variable (b : Bump E)

section
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma tendsto_loss {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {ν : ι → ProbabilityMeasure Y} {μ : ProbabilityMeasure Y}
    (hμ : Tendsto ν l (𝓝 μ)) {g : Y → E} (hg : Continuous g) :
    Tendsto (fun i => b.loss (ν i) 1 g) l (𝓝 (b.loss μ 1 g)) :=
  ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ (1 - b.bcf 1 hg)

private lemma loss_eq {Y : Type} [MeasureSpace Y] [TopologicalSpace Y]
    [OpensMeasurableSpace Y] (ψ : State Y) (r : ℝ) {g : Y → E} (hg : Continuous g) :
    b.loss ψ.law r g =
      1 - (⟪ψ.purify, LP.lift (mult fun y => b.f (r⁻¹ • g y)) ψ.purify⟫_ℂ).re := by
  change (∫ y, 1 - b.bcf r hg y ∂ψ.law) =
    1 - (⟪ψ.purify, LP.lift (mult fun y => b.bcf r hg y) ψ.purify⟫_ℂ).re
  rw [← ψ.integral_eq_inner (b.bcf r hg).continuous.measurable.complex_ofReal
      (fun _ => b.one _),
    integral_complex_ofReal, Complex.ofReal_re, integral_sub (integrable_const _)
      ((b.bcf r hg).integrable _), integral_const, probReal_univ, one_smul]

end

public lemma norm_cut (r : ℝ) : ‖cut b.f r‖ ≤ 1 :=
  norm_mult_le zero_le_one (.of_forall fun _ => b.one _)

private lemma residual {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x y : H) (h : ‖y‖ ≤ ‖x‖) :
    ‖x - y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 - (⟪x, y⟫_ℂ).re) := by
  rw [norm_sub_sq (𝕜 := ℂ), RCLike.re_eq_complex_re]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) h 2]

private lemma loss_bounds (ψ : State E) (r : ℝ) :
    let d := ‖ψ.purify - LP.lift (cut b.f r) ψ.purify‖
    d ^ 2 ≤ 2 * b.loss ψ.law r id ∧ b.loss ψ.law r id ≤ d := by
  let x := ψ.purify
  let y := LP.lift (cut b.f r) x
  have hx : ‖x‖ = 1 := ψ.norm_purify
  rw [b.loss_eq ψ r continuous_id]
  constructor
  · have hy : ‖y‖ ≤ ‖x‖ := (LP.norm_lift_apply_le ..).trans <|
      mul_le_of_le_one_left (norm_nonneg _) (b.norm_cut r)
    simpa only [hx, one_pow] using! residual x y hy
  · have h := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) x (x - y))
    rwa [inner_sub_right, Complex.sub_re, inner_self_eq_norm_sq_to_K, hx, RCLike.ofReal_one,
      one_pow, Complex.one_re, one_mul] at h

/-! ### Comparison with Husimi loss via packet intertwining -/

variable {h r s : ι → ℝ}

private abbrev Suitable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (l : Filter ι) (h s r : ι → ℝ) : Prop :=
  Packet.Suitable l h s r (fun i => (Packet.gaussian (h i) : Wave E))

private lemma compare_pos (hs : Suitable E l h s r) (ψ : ι → State E) {a : ℝ} :
    Tendsto (fun i => b.loss (husimi (h i) (ψ i)) (s i) Prod.fst) l (𝓝 a) ↔
      Tendsto (fun i => b.loss (posLaw (ψ i)) (s i) id) l (𝓝 a) :=
  hs.compare_pos ψ (1 - b.atInf)

private lemma compare_mom (hs : Suitable E l h s r) (ψ : ι → State E) {a : ℝ} :
    Tendsto (fun i => b.loss (husimi (h i) (ψ i)) (r i) Prod.snd) l (𝓝 a) ↔
      Tendsto (fun i => b.loss (momLaw (h i) (ψ i)) (r i) id) l (𝓝 a) :=
  hs.compare_mom ψ (1 - b.atInf)

end Bump

/-! ## Energy localization -/

/-- Position cutoff composed with free resolvent. -/
@[expose] public def localizer (b : Bump E) (h : ℝ) : X →L[ℂ] X :=
  cut b.f 1 ∘L free h

public lemma norm_localizer (b : Bump E) (h : ℝ) (v : X) :
    ‖localizer b h v‖ ≤ ‖v‖ :=
  ((cut b.f 1).le_opNorm _).trans <| (mul_le_of_le_one_left (norm_nonneg _) (b.norm_cut 1)).trans
    (norm_free h v)

public lemma graph_localizer {b : Bump E} (hb : tsupport b.f ⊆ S.reg) {H : ℝ} (hH : 0 ≤ H) :
    ∃ M, 0 ≤ M ∧ ∀ h ∈ Ioc 0 H, ∀ v : X, ∃ y : X,
      graph S.pot h (localizer b h v) y ∧ ‖localizer b h v‖ + ‖y‖ ≤ M * ‖v‖ := by
  obtain ⟨C, hc⟩ := (localized b.test hb).graph_bound
  let m := ‖cutPot S b.f 1‖
  have hm : 0 ≤ m := norm_nonneg _
  refine ⟨1 + ((1 + 1 + m) + |C| * (H + H ^ 2)), by positivity, fun h hh v => ?_⟩
  obtain ⟨err, he, hg⟩ := hc hh.1 (le_refl 1)
  refine ⟨_, hg v, ?_⟩
  simp only [add_mul, one_mul]
  refine add_le_add (norm_localizer ..) ((norm_add_le ..).trans (add_le_add
    ((norm_sub_le ..).trans (add_le_add ?_ ?_)) ?_))
  · refine ((cut ..).le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (b.norm_cut 1)).trans ((norm_sub_le ..).trans (add_le_add le_rfl (norm_free h v))))
  · exact ((cutPot ..).le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_free ..) hm)
  · refine err.le_of_opNorm_le (he.trans (mul_le_mul (le_abs_self _)
      (add_le_add hh.2 (pow_le_pow_left₀ hh.1.le hh.2 _))
      (add_nonneg hh.1.le (sq_nonneg _)) (abs_nonneg _))) v

/-- Family approximable by localized waves, uniformly in the small parameter. -/
public def Approx (S : System E) (l : Filter ι) (h : ι → ℝ) (ψ : ι → State E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ b : Bump E, tsupport b.f ⊆ S.reg ∧
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ i in l, ∃ v : LP X, ‖v‖ ≤ M ∧
      ‖(ψ i).purify - LP.lift (localizer b (h i)) v‖ ≤ ε

private lemma free_inv (b : Bump E) :
    ∃ L : X →L[ℂ] X, ∀ v, mult (fun x => weight x) (L v) = cut b.f 1 v := by
  let g (x : E) := 1 + ‖x‖ ^ 2 / 2
  have hs : HasCompactSupport (g * b.f) := b.test.2.mul_left
  have hc : Continuous (g * b.f) := (by unfold g; fun_prop : Continuous g).mul
    b.test.1.continuous
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hs
  let k (x : E) : ℂ := (g x * b.f x : ℝ)
  have hm : MemLp k ⊤ :=
    (memLp_top_of_bound hc.aestronglyMeasurable C (.of_forall hC)).ofReal
  refine ⟨mult k, fun v => ?_⟩
  have he : (fun x => (weight x : ℂ) * k x) = fun x => (b.f ((1 : ℝ)⁻¹ • x) : ℂ) := by
    funext x
    have hg : g x ≠ 0 := by unfold g; positivity
    unfold k
    rw [← Complex.ofReal_mul, inv_one, one_smul]
    exact congrArg Complex.ofReal (inv_mul_cancel_left₀ hg _)
  rw [← mult_mul weight_memLp hm, he, cut]

variable {h : ι → ℝ} {ψ : ι → State E}

open Bump in
/-- The losses estimate the errors of replacing the identity by a cutoff.
To put such an approximation into localizer form, write the momentum
cutoff via `free_inv` as free resolvent times a bounded operator. -/
private lemma approx_of_loss
    (hl : ∀ ε : ℝ, 0 < ε → ∃ b c : Bump E, tsupport b.f ⊆ S.reg ∧
      ∀ᶠ i in l, b.loss (posLaw (ψ i)) 1 id ≤ ε ∧ c.loss (momLaw (h i) (ψ i)) 1 id ≤ ε) :
    Approx S l h ψ := by
  intro ε hε
  obtain ⟨b, c, hb, hbc⟩ := hl ((ε / 2) ^ 2 / 2) (by positivity)
  obtain ⟨L, hL⟩ := free_inv c
  refine ⟨b, hb, ‖L‖ + 1, by positivity, hbc.mono fun i hi => ?_⟩
  let U := fourierH (E := E) (h i)
  let χ := (ψ i).map U.toLinearIsometry
  let v := LP.iso U.symm.toLinearIsometry (LP.lift L χ.purify)
  have hr (φ : State E) (d : Bump E) (hf : d.loss φ.law 1 id ≤ (ε / 2) ^ 2 / 2) :
      ‖φ.purify - LP.lift (cut d.f 1) φ.purify‖ ≤ ε / 2 :=
    le_of_sq_le_sq ((d.loss_bounds φ 1).1.trans ((le_div_iff₀' zero_lt_two).mp hf))
      (half_pos hε).le
  refine ⟨v, ?_, ?_⟩
  · unfold v
    rw [LinearIsometry.norm_map]
    refine (LP.norm_lift_apply_le ..).trans ?_
    rw [χ.norm_purify, mul_one]
    exact le_add_of_nonneg_right zero_le_one
  let V := LP.iso U.toLinearIsometry
  have he : V (LP.lift (free (h i)) v) = LP.lift (cut c.f 1) χ.purify := by
    refine LP.ext fun n => ?_
    change U (free _ (U.symm (L (χ.purify n)))) = cut c.f 1 (χ.purify n)
    rw [show U = fourierH (h i) by rfl, free_apply, LinearIsometryEquiv.apply_symm_apply,
      LinearIsometryEquiv.apply_symm_apply, hL]
  rw [localizer, LP.lift_comp, ← add_halves ε]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (hr (ψ i) b hi.1) ?_)
  rw [← map_sub]
  refine (LP.norm_lift_apply_le ..).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (b.norm_cut 1)).trans ?_)
  rw [← V.norm_map, map_sub, he]
  exact hr χ c hi.2

private lemma approx_fixed (ψ : State E) (h : ℝ) :
    Approx S l (fun _ => h) (fun _ => ψ) := by
  refine approx_of_loss fun ε hε => ?_
  have ha : ∀ᵐ x ∂(posLaw ψ).toMeasure, id x ∈ S.reg :=
    Measure.ae_sum_iff.mpr fun _ => (withDensity_absolutelyContinuous ..).ae_le (ae_reg S)
  obtain ⟨b, hb, hp⟩ := Bump.small_loss _ continuous_id S.isOpen_reg ha hε
  obtain ⟨c, _, hm⟩ := Bump.small_loss (momLaw h ψ) continuous_id isOpen_univ
    (.of_forall fun _ => trivial) hε
  exact ⟨b, c, hb, .of_forall fun _ => ⟨hp.le, hm.le⟩⟩

public lemma approx {μ : ProbabilityMeasure (E × E)}
    (hh : Tendsto h l (𝓝[>] 0))
    (hμ : Tendsto (fun i => husimi (h i) (ψ i)) l (𝓝 μ))
    (ha : ∀ᵐ z ∂μ.toMeasure, z ∈ S.omega) : Approx S l h ψ := by
  refine approx_of_loss fun ε hε => ?_
  obtain ⟨b, hb, hp⟩ := Bump.small_loss μ continuous_fst S.isOpen_reg ha hε
  obtain ⟨c, _, hm⟩ := Bump.small_loss μ continuous_snd isOpen_univ
    (.of_forall fun _ => trivial) hε
  have hs : Bump.Suitable E l h (fun _ => 1) (fun _ => 1) :=
    Packet.suitable_gaussian E hh (.of_forall fun _ => ⟨le_rfl, le_rfl⟩)
  exact ⟨b, c, hb,
    (((b.compare_pos hs ψ).mp (b.tendsto_loss hμ continuous_fst)).eventually
      (ge_mem_nhds hp)).and
    (((c.compare_mom hs ψ).mp (c.tendsto_loss hμ continuous_snd)).eventually
      (ge_mem_nhds hm))⟩

/-- Remove localization: for a uniformly bounded family of measurement
operators, it suffices to prove smallness on each localized class. -/
public lemma Approx.transfer {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ha : Approx S l h ψ) (B : ι → X →L[ℂ] H) {C : ℝ} (hC : 0 < C) (hB : ∀ i, ‖B i‖ ≤ C)
    (hl : ∀ b : Bump E, tsupport b.f ⊆ S.reg → ∀ δ : ℝ, 0 < δ →
      ∀ᶠ i in l, ∀ v, ‖v‖ = 1 → ‖B i (localizer b (h i) v)‖ ≤ δ) :
    Tendsto (fun i => ‖LP.lift (B i) (ψ i).purify‖) l (𝓝 0) := by
  refine tendsto_order.2 ⟨fun _ he => .of_forall fun _ => he.trans_le (norm_nonneg _),
    fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hd⟩ := exists_between (half_pos hε)
  obtain ⟨b, hb, M, hM, hm⟩ := ha _ (div_pos hδ hC)
  have hp := div_pos hδ hM
  filter_upwards [hm, hl b hb _ hp] with i hi hi'
  obtain ⟨v, hv, he⟩ := hi
  have hloc : ‖B i ∘L localizer b (h i)‖ ≤ δ / M :=
    ContinuousLinearMap.opNorm_le_of_unit_norm hp.le hi'
  rw [← sub_add_cancel (ψ i).purify (LP.lift (localizer b (h i)) v), map_add]
  refine (norm_add_le ..).trans_lt ((add_lt_add ?_ ?_).trans_eq (add_halves ε))
  · exact (LP.norm_lift_apply_le ..).trans_lt ((mul_le_mul (hB i) he
      (norm_nonneg _) hC.le).trans_lt ((mul_div_cancel₀ _ hC.ne').trans_lt hd))
  · rw [← LP.lift_comp]
    exact (LP.norm_lift_apply_le ..).trans_lt ((mul_le_mul hloc hv
      (norm_nonneg _) hp.le).trans_lt ((div_mul_cancel₀ _ hM.ne').trans_lt hd))

/-! ## Propagation of sharp localization -/

variable {s : ι → ℝ} {b : Bump E}

private lemma ident (hs : Tendsto s l atTop)
    (hb : ∀ x, ‖x‖ ≤ 1 / 2 → b.f x = 1) (c : Bump E) :
    ∀ᶠ i in l, ∀ h v, cut b.f (s i) (localizer c h v) = localizer c h v := by
  obtain ⟨M, hm⟩ := c.test.2.isCompact.exists_bound_of_continuousOn
    continuous_id.continuousOn
  filter_upwards [hs.eventually (eventually_gt_atTop 0), hs.eventually
    (eventually_ge_atTop (2 * M))] with i hi hs'
  intro h v
  rw [localizer, ContinuousLinearMap.comp_apply, cut, cut,
    ← mult_mul (b.test.memLp _) (c.test.memLp _)]
  refine congrArg (fun k => mult k (free h v)) (funext fun x => ?_)
  rw [inv_one, one_smul]
  by_cases hx : c.f x = 0
  · rw [hx, Complex.ofReal_zero, mul_zero]
  have hz : ‖x‖ ≤ M := hm x (subset_tsupport _ hx)
  rw [hb, Complex.ofReal_one, one_mul]
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hi.le), inv_mul_le_iff₀ hi]
  linarith only [hz, hs']

/-- Propagate small loss using a graph norm estimate once the initial
position is localized well inside the cutoff scale. To invoke
`Approx.transfer` use `(1 - cut) ∘ U` for the measurement operator:
its output norm controls cutoff loss (`loss_bounds`), and conversely
the squared output norm is controlled by an expectation (`residual`). -/
private lemma evolve_loss (ha : Approx S l h ψ)
    {H : ℝ} (hH : 0 < H) (hh : ∀ᶠ i in l, h i ∈ Ioc 0 H)
    (hb : ∀ x, ‖x‖ ≤ 1 / 2 → b.f x = 1) (U : ι → X →ₗᵢ[ℂ] X)
    (hs : Tendsto s l atTop)
    {f : ι → ℝ} (hf : Tendsto f l (𝓝 0))
    (hu : ∀ᶠ i in l, ∀ x y, graph S.pot (h i) x y → cut b.f (s i) x = x →
      ‖⟪U i x, cut b.f (s i) (U i x)⟫_ℂ - ⟪x, x⟫_ℂ‖ ≤ f i * (‖x‖ + ‖y‖) ^ 2) :
    Tendsto (fun i => b.loss ((ψ i).map (U i)).law (s i) id) l (𝓝 0) := by
  let B i := (1 - cut b.f (s i)) ∘L (U i).toContinuousLinearMap
  refine squeeze_zero (fun _ => b.loss_nonneg ..) (fun i => ?_)
    (ha.transfer B zero_lt_two (fun i => ?_) ?_)
  · exact (b.loss_bounds _ _).2
  · apply ContinuousLinearMap.opNorm_le_of_unit_norm zero_le_two
    intro x hx
    have he : ‖U i x‖ = 1 := ((U i).norm_map x).trans hx
    change ‖U i x - cut b.f (s i) (U i x)‖ ≤ 2
    refine le_trans ?_ one_add_one_eq_two.le
    exact (norm_sub_le ..).trans (add_le_add he.le <|
      ((cut ..).le_of_opNorm_le (b.norm_cut _) _).trans_eq (by rw [he, mul_one]))
  · intro c hc δ hδ
    obtain ⟨M, -, hm⟩ := graph_localizer hc hH.le
    have hf' := (hf.abs.mul_const (M ^ 2)).const_mul 2
    rw [abs_zero, zero_mul, mul_zero] at hf'
    filter_upwards [hh, hu, ident hs hb c,
      hf'.eventually (ge_mem_nhds (pow_pos hδ 2))] with i hi hi' he hle
    intro v hv
    obtain ⟨y, hy, hxy⟩ := hm _ hi v
    rw [hv, mul_one] at hxy
    let x := localizer c (h i) v
    have hc' : ‖cut b.f (s i) (U i x)‖ ≤ ‖U i x‖ :=
      ((cut ..).le_of_opNorm_le (b.norm_cut _) _).trans_eq (one_mul _)
    refine le_of_sq_le_sq ((Bump.residual _ _ hc').trans (le_trans ?_ hle)) hδ.le
    apply mul_le_mul_of_nonneg_left _ zero_le_two
    rw [(U i).norm_map, ← inner_self_eq_norm_sq (𝕜 := ℂ) x, RCLike.re_eq_complex_re,
      ← Complex.sub_re]
    specialize hi' x y hy (he _ _)
    rw [norm_sub_rev] at hi'
    exact (Complex.re_le_norm _).trans (hi'.trans (mul_le_mul (le_abs_self _)
      (pow_le_pow_left₀ (add_nonneg (norm_nonneg _) (norm_nonneg _)) hxy _)
      (sq_nonneg _) (abs_nonneg _)))

private def scale (r t : ι → ℝ) (i : ι) := r i * (1 + |t i|)

variable {r : ι → ℝ} {a H : ℝ}

private lemma scale_top (hr : Tendsto r l atTop) (t : ι → ℝ) :
    Tendsto (scale r t) l atTop :=
  tendsto_atTop_mono' _ ((hr.eventually (eventually_ge_atTop 0)).mono fun _ hi =>
    le_mul_of_one_le_right hi (le_add_of_nonneg_right (abs_nonneg _))) hr

private lemma sharp (ha : ∀ i, (S.pair i).alpha ≤ a) (hap : 0 < a) (ha' : a < 2)
    (hl : Approx S l h ψ) (hH : 0 < H) (hh : ∀ᶠ i in l, h i ∈ Ioc 0 H)
    (hr : Tendsto r l atTop) (hg : Tendsto (fun i => rate a (h i) * r i) l atTop)
    (hb : ∀ x, ‖x‖ ≤ 1 / 2 → b.f x = 1) (t : ι → ℝ) :
    let φ i := S.evolve (h i) (t i) (ψ i)
    Tendsto (fun i => b.loss (posLaw (φ i)) (scale r t i) id) l (𝓝 0) ∧
      Tendsto (fun i => b.loss (momLaw (h i) (φ i)) (r i) id) l (𝓝 0) := by
  let U i := evolution S.pot (h i) (t i)
  have he := hh.and (hr.eventually (eventually_gt_atTop 0))
  constructor
  · obtain ⟨C, hC, hc⟩ := speed_position ha hap ha' b.test
    refine evolve_loss hl hH hh hb (fun i => (U i).toLinearIsometry) (scale_top hr t)
      ((tendsto_const_nhds (x := C)).div_atTop hg) ?_
    filter_upwards [he] with i hi
    intro x y hxy hx
    have ht : 0 < 1 + |t i| := by positivity
    have hs : 0 < scale r t i := mul_pos hi.2 ht
    specialize hc hi.1.1 hs hxy (t i)
    rw [hx] at hc
    have hp := rate_pos a hi.1.1
    refine hc.trans ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
      (mul_nonneg (div_nonneg hC (mul_nonneg hp.le hs.le)) (sq_nonneg _))).trans_eq ?_)
    unfold scale
    vector [hi.2, ht, hp]
  · have hf x : |b.f x - 1| ≤ 2 * ‖x‖ := by
      rcases le_total ‖x‖ (1 / 2) with hx | hx
      · rw [hb x hx, sub_self, abs_zero]
        positivity
      · exact (abs_sub_le_iff.mpr (show b.f x - 1 ≤ 1 ∧ _ from
          ⟨(sub_le_self _ zero_le_one).trans (b.bound x).2,
           sub_le_self _ (b.bound x).1⟩)).trans ((div_le_iff₀' zero_lt_two).mp hx)
    obtain ⟨C, _, hc⟩ := speed_momentum ha hap ha' b.test zero_le_two hf
    refine evolve_loss hl hH hh hb (fun i => ((U i).trans (fourierH (h i))).toLinearIsometry)
      hr ((tendsto_const_nhds (x := C)).div_atTop hg) ?_
    filter_upwards [he] with i hi
    intro x y hxy _
    have ev := (S.wellPosed hi.1.1).isEvolution
    have hxy' : graph _ _ (U i x) (U i y) := ev.comm hxy _
    specialize hc hi.1.1 hi.2 hxy'
    rwa [(U i).inner_map_map, (U i).norm_map, (U i).norm_map] at hc

/-! ## Tightness -/

/-- The three tail probabilities are less than `ε`. Here `ψ` is already the
state at time `t`. The last set is the event
`max (‖x‖/(1+|t|)) ‖p‖ > r`. -/
@[expose] public def InWindow (ψ : State E) (h t r : ℝ) (ε : ℝ≥0) : Prop :=
  posLaw ψ {x | r * (1 + |t|) < ‖x‖} < ε ∧
  momLaw h ψ {p | r < ‖p‖} < ε ∧
  husimi h ψ {z | r * (1 + |t|) < ‖z.1‖ ∨ r < ‖z.2‖} < ε

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private lemma outside {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {g : Y → E} (hg : Continuous g)
    (hb : tsupport b.f ⊆ Metric.ball 0 1)
    (μ : ι → ProbabilityMeasure Y)
    (hs : Tendsto s l atTop)
    (hl : Tendsto (fun i => b.loss (μ i) (s i) g) l (𝓝 0)) {ε : ℝ≥0} (hε : 0 < ε) :
    ∀ᶠ i in l, μ i {y | s i < ‖g y‖} < ε := by
  filter_upwards [hs.eventually (eventually_gt_atTop 0),
    hl.eventually (gt_mem_nhds (NNReal.coe_pos.mpr hε))] with i hi hi'
  refine NNReal.coe_lt_coe.mp ((b.tail _ _ hg
    (measurableSet_lt measurable_const hg.norm.measurable) ?_).trans_lt hi')
  intro y hy
  by_contra hn
  have hz := hb (subset_tsupport _ hn)
  rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hi.le),
    inv_mul_lt_iff₀ hi, mul_one] at hz
  exact hz.not_gt hy

public lemma uniform {Y : Type} [Nonempty Y] {p : ι → Y → Prop}
    (hp : ∀ y : ι → Y, ∀ᶠ i in l, p i (y i)) : ∀ᶠ i in l, ∀ y, p i y := by
  refine (hp (fun i => Classical.epsilon (fun y => ¬p i y))).mono fun i hi y => ?_
  by_contra hy
  exact Classical.epsilon_spec (p := fun y => ¬p i y) ⟨y, hy⟩ hi

private lemma windows (ha : ∀ i, (S.pair i).alpha ≤ a) (hap : 0 < a) (ha' : a < 2)
    (hl : Approx S l h ψ) (hH : 0 < H) (hh : ∀ᶠ i in l, h i ∈ Ioc 0 H)
    (hr : Tendsto r l atTop) (hg : Tendsto (fun i => rate a (h i) * r i) l atTop)
    (hw : ∀ t, Bump.Suitable E l h (scale r t) r) {ε : ℝ≥0} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ t, InWindow (S.evolve (h i) t (ψ i)) (h i) t (r i) ε := by
  obtain ⟨b, hb, he⟩ := Bump.exists_eq (isCompact_closedBall (0 : E) (1 / 2)) Metric.isOpen_ball
    (Metric.closedBall_subset_ball (half_lt_self zero_lt_one))
  simp only [mem_closedBall_zero_iff] at he
  refine uniform fun t => ?_
  let φ i := S.evolve (h i) (t i) (ψ i)
  have hs := scale_top hr t
  obtain ⟨hp, hm⟩ := sharp ha hap ha' hl hH hh hr hg he t
  filter_upwards [outside continuous_id hb _ hs hp hε, outside continuous_id hb _ hr hm hε,
    outside continuous_fst hb _ hs ((b.compare_pos (hw t) φ).mpr hp) (half_pos hε),
    outside continuous_snd hb _ hr ((b.compare_mom (hw t) φ).mpr hm) (half_pos hε)]
    with i hi hj hk hl
  exact ⟨hi, hj, (ProbabilityMeasure.apply_union_le _).trans_lt
    ((add_lt_add hk hl).trans_eq (add_halves ε))⟩

omit [MeasurableSpace E] [BorelSpace E] in
private lemma exponent (S : System E) :
    ∃ a : ℝ, 0 < a ∧ a < 2 ∧ ∀ i, (S.pair i).alpha ≤ a := by
  cases isEmpty_or_nonempty S.I
  · exact ⟨1, zero_lt_one, one_lt_two, isEmptyElim⟩
  · obtain ⟨i, h⟩ := Finite.exists_max fun i => (S.pair i).alpha
    exact ⟨_, (S.pair i).alpha_pos, (S.pair i).alpha_lt, h⟩

/-- At fixed Planck constant the Husimi laws of `(x/(1+|t|),p)` are tight
uniformly for all times: the mass outside the product of two radius-`r`
closed balls tends uniformly to zero. Likewise for the corresponding sharp
position and momentum laws separately. -/
public theorem tight (S : System E) {h : ℝ} (hh : 0 < h) (ψ : State E)
    {ε : ℝ≥0} (hε : 0 < ε) :
    ∀ᶠ r in atTop, ∀ t, InWindow (S.evolve h t ψ) h t r ε := by
  obtain ⟨a, hap, ha', ha⟩ := exponent S
  refine windows ha hap ha' (approx_fixed ψ h) hh (.of_forall fun _ => ⟨hh, le_rfl⟩)
    tendsto_id (tendsto_id.const_mul_atTop (rate_pos _ hh)) (fun t => ?_) hε
  have hs := scale_top tendsto_id t
  constructor
  · filter_upwards [hs.eventually (eventually_gt_atTop 0), eventually_gt_atTop 0]
      with i hi hi' using ⟨hh, hi, hi'⟩
  · intro δ hδ
    have he (w : X) {s : ℝ → ℝ} (hs : Tendsto s atTop atTop) :
        ∀ᶠ r in atTop, ‖Packet.tail w (δ * s r)‖ ≤ δ :=
      (tendsto_zero_iff_norm_tendsto_zero.mp ((Packet.tail_zero w).comp
        (hs.const_mul_atTop hδ))).eventually (ge_mem_nhds hδ)
    filter_upwards [he (Packet.gaussian h) hs, he (fourierH h (Packet.gaussian h)) tendsto_id]
      with i hi hi' using ⟨Packet.norm_gaussian _, hi, hi'⟩

/-- When initial Husimi laws converge to a probability carried by `Ω`, and
`r h^γ` tends to infinity, the same tail probabilities vanish uniformly
as `h` tends to zero (§2). Here `a` may be any positive upper bound below `2`,
e.g. the maximum interaction exponent (`1` with no interactions). -/
public theorem growing
    (ha : ∀ j, (S.pair j).alpha ≤ a) (hap : 0 < a) (ha' : a < 2)
    {μ : ProbabilityMeasure (E × E)}
    (hh : Tendsto h l (𝓝[>] 0))
    (hμ : Tendsto (fun i => husimi (h i) (ψ i)) l (𝓝 μ))
    (hω : ∀ᵐ z ∂μ.toMeasure, z ∈ S.omega)
    (hg : Tendsto (fun i => r i * h i ^ (a / (2 - a))) l atTop)
    {ε : ℝ≥0} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ t, InWindow (S.evolve (h i) t (ψ i)) (h i) t (r i) ε := by
  have he := hh.eventually (Ioc_mem_nhdsGT zero_lt_one)
  have hg' : Tendsto (fun i => rate a (h i) * r i) l atTop :=
    hg.congr' (he.mono fun i hi => by dsimp only; rw [rate, min_eq_left hi.2, mul_comm])
  have hr : Tendsto r l atTop := by
    refine tendsto_atTop_mono' _ ?_ hg'
    filter_upwards [he, hg'.eventually (eventually_ge_atTop 0)] with i hi hi'
    exact mul_le_of_le_one_left ((mul_nonneg_iff_of_pos_left (rate_pos _ hi.1)).mp hi')
      (rate_le_one hap ha' hi.1)
  exact windows ha hap ha' (approx hh hμ hω) zero_lt_one he hr hg'
    (fun t => Packet.suitable_gaussian E hh
      (((scale_top hr t).eventually (eventually_ge_atTop 1)).and
        (hr.eventually (eventually_ge_atTop 1)))) hε

end OAI.MathematicalPhysics.NewtonianGravity.Five.Kinetic
