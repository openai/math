module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Setup
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Poisson
public import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Normed.Group.Tannery


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment

open Filter Complex
open scoped Topology Real FourierTransform

/-!
## Theta limiting argument for the phase

Apply the theta transformation approaching a rational. Compare
the formula with the case of modulus 1 to avoid a special-value
trig computation.
-/

private def gau (z : ℂ) (x : ℝ) : ℂ := cexp (-π * z * x^2)

private def rt (z : ℂ) : ℂ := z ^ (-(1/2) : ℂ)

private def th (z : ℂ) : ℂ := ∑' k : ℤ, cexp (-π * z * k^2)

variable {z : ℂ}

private lemma th_inv (hz : 0 < z.re) : th z = rt z * th z⁻¹ := by
  unfold th rt
  rw [Complex.tsum_exp_neg_mul_int_sq hz, one_div, cpow_neg]
  simp only [div_eq_mul_inv]

private lemma gau_norm (z : ℂ) (x : ℝ) :
    ‖gau z x‖ = rexp (-(π * z.re * x^2)) := by
  simp [gau, pow_two, Complex.norm_exp]

private lemma gau_decay (hz : 0 < z.re) : Decay (gau z) := by
  refine ⟨1 / (π * z.re), fun x => ?_⟩
  rw [gau_norm, le_div_iff₀ (by positivity), mul_assoc, mul_comm (x^2),
    Real.exp_neg, ← div_eq_inv_mul, div_le_iff₀ (by positivity), one_mul]
  exact le_fee _

private lemma ne_r (h : 0 < z.re) : z ≠ 0 := by
  rintro rfl
  simp at h

private lemma far_inv (hz : 0 < z.re) : 0 < z⁻¹.re := by
  rw [inv_re]
  exact div_pos hz (normSq_pos.mpr (ne_r hz))

variable {n : ℕ+}

private lemma th_periodic (hz : 0 < z.re) {R : ℝ} (hR : 0 < R)
    (c : ℂ) (w : ZMod n → ℂ) (hw : ∀ i : ℤ, w i = cexp (-π*c*i^2)) :
    th (c + z / R^2) / R =
      rt z * ∑' k : ℤ, gau (z⁻¹ * (R/n)^2) k * tf n w k := by
  have he : 𝓕 (gau z) = fun t => rt z * gau z⁻¹ t := by
    unfold gau rt
    rw [fourier_gaussian_pi hz, one_div, cpow_neg]
    simp only [div_eq_mul_inv]
  have h := poisson (by unfold gau; fun_prop) (gau_decay hz)
    (by rw [he]; exact (gau_decay (far_inv hz)).mul _) w hR
  have ht : th (c + z / R^2) = ∑' i : ℤ, gau z (i/R) * w i := by
    refine tsum_congr fun i => ?_
    rw [hw, gau, ← Complex.exp_add]
    push_cast
    ring_nf
  rw [he] at h
  rw [ht, ← h.tsum_eq, div_eq_iff (by exact_mod_cast hR.ne'), ← tsum_mul_left, ← tsum_mul_right]
  refine tsum_congr fun k => ?_
  unfold gau
  push_cast
  ring_nf

private lemma dual_limit {Z : ℝ → ℂ} (hZ : Tendsto (fun R => (Z R).re) atTop atTop)
    (v : ZMod n → ℂ) :
    Tendsto (fun R => ∑' k : ℤ, gau (Z R) k * v k) atTop (𝓝 (v 0)) := by
  rw [← (hasSum_ite_eq (0 : ℤ) (v 0)).tsum_eq]
  refine tendsto_tsum_of_dominated_convergence
    (((gau_decay (z := 1) (by simp)).periodic_mul v).norm) ?_ ?_
  · intro k
    by_cases hk : k = 0
    · simp [hk, gau]
    rw [_root_.ite_eq_right hk, ← zero_mul (v k)]
    apply Tendsto.mul_const
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [gau_norm]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((hZ.const_mul_atTop Real.pi_pos).atTop_mul_const (by positivity))
  filter_upwards [hZ.eventually (eventually_ge_atTop 1)] with R hR k
  have hr : 1 ≤ (Z R).re := hR
  rw [norm_mul, norm_mul, gau_norm, gau_norm, one_re]
  gcongr

private lemma th_limit {Z : ℝ → ℂ} (hz : 0 < z.re) (hZ : Tendsto Z atTop (𝓝 z))
    (c : ℂ) (w : ZMod n → ℂ) (hw : ∀ i : ℤ, w i = cexp (-π*c*i^2)) :
    Tendsto (fun R : ℝ => th (c + Z R / R^2) / R) atTop (𝓝 (rt z * tf n w 0)) := by
  have hD : Tendsto (fun R : ℝ => ((Z R)⁻¹ * (R/(n : ℂ))^2).re) atTop atTop := by
    have hinv := (continuous_re.tendsto _).comp (hZ.inv₀ (ne_r hz))
    have hr : Tendsto (fun R : ℝ => (R/(n : ℝ))^2) atTop atTop := by
      simp only [div_eq_mul_inv, mul_pow]
      exact (tendsto_pow_atTop (by decide)).atTop_mul_const (by positivity)
    refine (hinv.pos_mul_atTop (far_inv hz) hr).congr (fun R => ?_)
    rw [Function.comp_apply, ← re_mul_ofReal]
    push_cast
    rfl
  have hrt : Tendsto (fun R => rt (Z R)) atTop (𝓝 (rt z)) :=
    hZ.cpow tendsto_const_nhds (Or.inl hz)
  refine (hrt.mul (dual_limit hD (tf n w))).congr' ?_
  filter_upwards [eventually_gt_atTop 0,
    ((continuous_re.tendsto _).comp hZ).eventually (lt_mem_nhds hz)] with R hR hz'
  exact (th_periodic hz' hR c w hw).symm

private lemma rt_ne (hz : z ≠ 0) : rt z ≠ 0 := by
  rw [rt, cpow_def_of_ne_zero hz]
  exact exp_ne_zero _

private lemma rt_real (r : ℝ) (hr : 0 < r) :
    rt r = cexp (-Real.log r / 2) := by
  rw [rt, cpow_def_of_ne_zero (ofReal_ne_zero.mpr hr.ne'), ← ofReal_log hr.le]
  ring_nf

private lemma rt_mul {r : ℝ} (hr : 0 < r) (hz : z ≠ 0) :
    rt (r*z) = rt r * rt z := by
  rw [rt_real r hr, rt, rt, cpow_def_of_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr hr.ne') hz),
    cpow_def_of_ne_zero hz, log_ofReal_mul hr hz, ← Complex.exp_add]
  ring_nf

private lemma th_compare {m : ℕ+} {r : ℝ} (hr : 0 < r)
    (w : ZMod n → ℂ) (hw : ∀ i : ℤ, w i = cexp (-π*(r*(-I))*i^2))
    (v : ZMod m → ℂ) (hv : ∀ i : ℤ, v i = cexp (-π*((r*(-I))⁻¹)*i^2)) :
    tf n w 0 = rt (-I) * (rt ((r : ℂ)⁻¹) * tf m v 0) := by
  let c := r*(-I)
  let τ (R : ℝ) := c + r / (R : ℂ)^2
  have hre : 0 < (r : ℂ).re := hr
  have rn := ne_r hre
  have cn : c ≠ 0 := mul_ne_zero rn (neg_ne_zero.mpr I_ne_zero)
  have hτ : Tendsto τ atTop (𝓝 c) := by
    have h0 : Tendsto (fun R : ℝ => r / R^2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide))
    simpa only [τ, ofReal_div, ofReal_pow, ofReal_zero, add_zero] using
      h0.ofReal.const_add c
  have hrt : Tendsto (fun R => rt (τ R)) atTop (𝓝 (rt c)) :=
    hτ.cpow tendsto_const_nhds (Or.inr (by simp [c, hr.ne']))
  have hZ : Tendsto (fun R => -r / (c * τ R)) atTop (𝓝 (r : ℂ)⁻¹) := by
    have he : (r : ℂ)⁻¹ = -r / (c*c) := by
      rw [eq_div_iff (mul_ne_zero cn cn)]
      dsimp [c]
      field_simp
      rw [I_sq]
    rw [he]
    exact tendsto_const_nhds.div (hτ.const_mul c) (mul_ne_zero cn cn)
  apply mul_left_cancel₀ (rt_ne rn)
  rw [← mul_assoc, ← rt_mul hr (by simp)]
  refine tendsto_nhds_unique (th_limit hre tendsto_const_nhds c w hw)
    ((hrt.mul (th_limit (far_inv hre) hZ c⁻¹ v hv)).congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with R hR
  have hp : 0 < (τ R).re := by
    rw [show τ R = c + (↑(r / R^2 : ℝ) : ℂ) by push_cast; rfl]
    rw [add_re, show c.re = 0 by simp [c], zero_add, ofReal_re]
    positivity
  have he : c⁻¹ + -r / (c * τ R) / (R : ℂ)^2 = (τ R)⁻¹ := by
    have Rn := ofReal_ne_zero.mpr hR.ne'
    have tn := ne_r hp
    field_simp
    dsimp [τ]
    field_simp
    ring
  rw [he, ← mul_div_assoc, ← th_inv hp]

private def echo (n : ℕ+) (x : ZMod (4 : ℕ+)) : ℂ := eMod 4 (-n*x^2)

private lemma echo_basic (n : ℕ+) :
    tf 4 (echo n) 0 = (1 + eMod 4 (-n)) / 2 := by
  let Z := ZMod (4 : ℕ+)
  rw [tf_zero, show (Finset.univ : Finset Z) = {0, 1, 2, 3} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp only [echo, show (2 : Z)^2 = 0 by decide, show (3 : Z)^2 = 1 by decide,
    zero_pow (by decide : 2 ≠ 0), one_pow, mul_zero, mul_one, eZero]
  norm_num
  ring

private lemma shade_four (hn : Odd n.val) : (shade n : ZMod 4) = n := by
  have hs : ZMod.χ₄ n ≠ 0 := by
    rcases shade_pm hn with h|h <;> change shade n ≠ 0 <;> simp [h]
  have h : ∀ x : ZMod 4, ZMod.χ₄ x ≠ 0 → (ZMod.χ₄ x : ZMod 4) = x := by decide
  exact h _ hs

private lemma echo_eval (hn : Odd n.val) :
    tf 4 (echo n) 0 = phase n * ((1-I)/2) := by
  rw [echo_basic, phase, ← (show (shade n : ZMod (4 : ℕ+)) = n from shade_four hn), ← Int.cast_neg, eCast]
  rcases shade_pm hn with h|h
  · rw [h, _root_.ite_eq_left rfl]
    convert_to (1 + cexp (-π/2*I)) / 2 = _
    · push_cast; ring_nf
    rw [exp_neg_pi_div_two_mul_I]
    ring
  · rw [h, _root_.ite_eq_right (by decide)]
    convert_to (1 + cexp (π/2*I)) / 2 = _
    · push_cast; ring_nf
    rw [exp_pi_div_two_mul_I]
    linear_combination I_sq / 2

private lemma chirp_aux (hn : Odd n.val) :
    tf n (fun x => eMod n (x^2)) 0 =
      (phase n * cexp (-ht n / 2)) *
        (rt (-I) * (rt (2 : ℂ)⁻¹ * ((1-I)/2))) := by
  rw [th_compare (r := 2/(n : ℝ)) (by positivity) _ ?_ (echo n) ?_, echo_eval hn]
  · push_cast
    rw [inv_div, div_eq_mul_inv (n : ℂ), ← ofReal_natCast, rt_mul (by positivity) (by simp),
      rt_real _ (by positivity)]
    unfold ht
    ring
  · intro i
    rw [← Int.cast_pow, eCast]
    push_cast
    ring_nf
  · intro i
    have h := eCast 4 (-n*i^2)
    simp only [Int.cast_mul, Int.cast_neg, Int.cast_natCast, Int.cast_pow] at h
    rw [echo, h]
    congr 1
    norm_num
    have nn : (n : ℂ) ≠ 0 := by simp
    field_simp
    ring

public lemma tf_one (w : ZMod (1 : ℕ+) → ℂ) (k : ZMod (1 : ℕ+)) :
    tf 1 w k = w 0 := by
  rw [tf, show (Finset.univ : Finset (ZMod (1 : ℕ+))) = {0} by decide,
    Finset.sum_singleton, mul_zero, eZero]
  simp

/-- Exact Gauss sum of a chirp. -/
public lemma chirp (hn : Odd n.val) :
    tf n (fun x => eMod n (x^2)) 0 = phase n * cexp (-ht n / 2) := by
  have h := chirp_aux (n := 1) (by decide)
  rw [tf_one, zero_pow (by decide), eZero, phase_one, ht_one, ofReal_zero, neg_zero, zero_div,
    Complex.exp_zero, one_mul, one_mul] at h
  rw [chirp_aux hn, ← h, mul_one]

/-!
## Character Gauss sum for squarefree modulus
-/

private lemma via_squares (hn : Odd n.val) [Fact (Nat.Prime n.val)] (g : ZMod n → ℂ) :
    ∑ x, g (x^2) = ∑ x, zchi n x * g x + ∑ x, g x := by
  rw [← Finset.sum_fiberwise _ (fun x : ZMod n => x^2), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => g y) (fun x hx => congrArg g (Finset.mem_filter.mp hx).2),
    Finset.sum_const, nsmul_eq_mul]
  obtain ⟨i, rfl⟩ := ZMod.intCast_surjective y
  have he := legendreSym.card_sqrts n (by intro e; rw [e] at hn; contradiction) i
  rw [jacobiSym.legendreSym.to_jacobiSym, _root_.Set.toFinset_ofPred] at he
  rw [zchi_cast, chi, ← Int.cast_natCast, he, Int.cast_add, Int.cast_one]
  ring

public lemma tf_zchi_unit {u : ZMod n} (hu : IsUnit u) (k : ZMod n) :
    tf n (zchi n) (u*k) = zchi n u * tf n (zchi n) k := by
  rw [← tf_unit hu (zchi n) k]
  simp only [map_mul]
  rw [tf_const_mul, ← mul_assoc, zchi_sq_one hu, one_mul]

private def exactGauss (n : ℕ+) : Prop :=
  ∀ k, tf n (zchi n) k = zchi n k * (phase n * cexp (-ht n / 2))

private lemma exactGauss.prime (hp : Nat.Prime n.val) (hn : Odd n.val) : exactGauss n := by
  let : Fact (Nat.Prime n.val) := ⟨hp⟩
  intro k
  by_cases hk : k = 0
  · rw [hk, tf_zero, MulChar.map_zero, zero_mul]
    have : ∑ x, zchi n x = 0 := by
      simpa using (via_squares hn (fun _ => 1)).symm
    rw [this, zero_div]
  conv_lhs => rw [← mul_one k, tf_zchi_unit (isUnit_iff_ne_zero.mpr hk)]
  rw [← chirp hn, tf, tf_zero, via_squares hn]
  have : ∑ x, eMod n x = 0 := by simpa using e_sum (1 : ZMod n)
  simp [this]

private lemma exactGauss.mul {a b : ℕ+} (ha : Odd a.val) (hb : Odd b.val)
    (cp : a.Coprime b) (ea : exactGauss a) (eb : exactGauss b) : exactGauss (a*b) := by
  intro k
  obtain ⟨i, rfl⟩ := ZMod.intCast_surjective k
  have hw (j : ℤ) : zchi (a*b) j = zchi a j * zchi b j := by
    rw [zchi_cast, zchi_cast, zchi_cast, mul_chi]
  rw [tf_crt rfl cp _ _ _ hw, hw]
  simp only [map_mul, tf_const_mul]
  rw [zchi_nat, zchi_nat, ea, eb, phase_mul ha hb, chi_shade_mul ha hb cp, ht_mul, ofReal_add]
  simp only [fuse]
  congr 1 <;> ring

private lemma exactGauss.proof (hn : Odd n.val) (hs : Squarefree n.val) : exactGauss n := by
  induction n using WellFoundedLT.induction with
  | ind n ih =>
    by_cases h : n = 1
    · subst n
      intro k
      rw [tf_one, show k = 0 from @Subsingleton.elim (ZMod 1) _ _ _]
      simp
    obtain ⟨p, hp, b, rfl⟩ := PNat.exists_prime_and_dvd h
    change Nat.Prime p.val at hp
    obtain ⟨cp, _, hs'⟩ := Nat.squarefree_mul_iff.mp hs
    have hb : b < p*b :=
      show b.val < p.val * b.val from lt_mul_of_one_lt_left b.pos hp.one_lt
    have po := odd_down (dvd_mul_right p b) hn
    have bo := odd_down (dvd_mul_left b p) hn
    exact exactGauss.mul po bo (PNat.coprime_coe.mp cp) (.prime hp po) (ih b hb bo hs')

public lemma gauss (hn : Odd n.val) (hs : Squarefree n.val) (k : ZMod n) :
    tf n (zchi n) k = zchi n k * (phase n * cexp (-ht n / 2)) :=
  exactGauss.proof hn hs k

private lemma tf_exchange (f g : ZMod n → ℂ) :
    ∑ k, tf n f k * g k = ∑ k, f k * tf n g k := by
  simp only [tf, div_mul_eq_mul_div, mul_div_assoc', Finset.sum_mul, Finset.mul_sum, ← Finset.sum_div]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [mul_comm y]
  ring

private lemma ortho_lower (hn : Odd n.val) (hs : Squarefree n.val)
    {d : ℕ+} (hd : d ∣ n) (hne : d ≠ n) (v : ZMod d → ℂ) :
    ∑ x, zchi n x * v (red hd x) = 0 := by
  obtain ⟨a, ha⟩ := id hd
  have hb : a*d = n := (mul_comm ..).trans ha.symm
  let g x := v (red hd x)
  have e : ∑ k, tf n (zchi n) k * g k = 0 := by
    rw [tf_exchange, tf_lift hb v g (by simp [g])]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k ∈ Set.range (stride hb)
    · obtain ⟨y, rfl⟩ := hk
      rw [MulChar.map_nonunit _ ?_, zero_mul]
      intro h
      have h1 := cp_unit.mpr (isUnit_of_mul_isUnit_left h)
      have h2 := (soft_dvd (dv hb)).eq_one h1
      exact hne (by simpa [h2] using hb)
    · rw [stretch_away _ _ hk, mul_zero]
  rw [← mul_eq_zero_iff_left (mul_ne_zero (phase_ne n) (exp_ne_zero (-ht n / 2))),
    Finset.mul_sum]
  refine (Finset.sum_congr rfl fun k _ => ?_).trans e
  rw [gauss hn hs]
  dsimp [g]; ring

public lemma nchi_primitive (hn : Odd n.val) (hs : Squarefree n.val) :
    DirichletCharacter.IsPrimitive (nchi n) := by
  suffices h : ∀ d : ℕ, DirichletCharacter.FactorsThrough (nchi n) d → d = n from
    h _ (DirichletCharacter.factorsThrough_conductor _)
  intro d₀ hf
  let d : ℕ+ := ⟨d₀, Nat.pos_of_dvd_of_pos hf.dvd n.pos⟩
  have hf : DirichletCharacter.FactorsThrough (nchi n) d := hf
  have hd := PNat.dvd_iff.mpr hf.dvd
  by_contra he
  have h := ortho_lower hn hs hd (fun e => he (PNat.coe_inj.mpr e))
    (fun x => hf.χ₀ x)
  apply_fun Complex.re at h
  rw [Complex.re_sum, zero_re] at h
  refine (Finset.sum_pos' ?_ ⟨1, Finset.mem_univ _, by simp⟩).ne' h
  intro x _
  by_cases hx : IsUnit x
  · obtain ⟨u, rfl⟩ := hx
    have hu : zchi n u = hf.χ₀ (red hd u) := by
      rw [zchi_apply]
      -- avoid dependent rewrites
      exact congrArg (Int.cast : ℤ → ℂ)
        ((congrArg (fun χ : DirichletCharacter ℤ n => χ u) hf.eq_changeLevel).trans
          (DirichletCharacter.changeLevel_eq_cast_of_dvd _ _ _))
    rw [← hu, zchi_sq_one u.isUnit]
    simp
  · rw [MulChar.map_nonunit _ hx]
    simp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment
