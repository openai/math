module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.P1Signed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BandsDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Location.Landau
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BandsLower
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BandsTransform
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.FourierTransform
import OAI.NumberTheory.BirchSwinnertonDyer.Test
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Weil


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Location

open Common Filter Set
open scoped ComplexConjugate

/-- Translates of a unit band. -/
public lemma unitBand_shift {G : Type} (θ t : ℝ) (g : G) :
    unitBand θ t g = fun h x ↦ unitBand θ 0 g h (x - t) := by
  funext h x
  by_cases hg : h = g
  · simp [hg, unitBand_self]
  · simp [unitBand_eq_zero _ _ hg]

variable (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]

/-- The scalar factor in the mixed band pairing. -/
private def M (s : ℂ) : ℂ :=
  (Nat.card Gal(K/ℚ) : ℂ)⁻¹ ^ 2 * bandMellin 0 s * bandMellin 0 (1 - s)

omit [IsGalois ℚ K] in
private lemma M_ne {s : ℂ} (hs : InStrip s) : M K s ≠ 0 :=
  mul_ne_zero (mul_ne_zero (pow_ne_zero _ (inv_ne_zero (NeZero.ne _)))
    (bandMellin_ne_zero (by norm_num) hs.2))
    (bandMellin_ne_zero (by norm_num) (inStrip_one_sub.mpr hs).2)

omit [IsGalois ℚ K] in
private lemma mixed (g : Gal(K/ℚ)) (t : ℝ) (r : Irr Gal(K/ℚ)) (s : ℂ) :
    weilH r (unitBand 0 t g⁻¹) (unitBand 0 0 1) s =
      M K s * r.char g * Complex.exp ((s - 1/2) * t) := by
  rw [weilH, fourier_unitBand, fourier_unitBand, inv_inv, inv_one, map_one,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul,
    Matrix.mul_smul, mul_one, Matrix.trace_smul, Matrix.trace_smul, Irr.trace_matrix]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, smul_eq_mul,
    ← starRingEnd_apply, map_mul, map_inv₀, map_natCast, ← bandMellin_conj, map_sub,
    map_one, starRingEnd_self_apply, M]
  ring

/-- Coefficients as class functions (the label is the inverse group element).
Here a frequency `z` corresponds to the point `s = z + 1/2`. -/
private def coeff (z : ℂ) : Gal(K/ℚ) → ℂ :=
  ∑ r : Irr Gal(K/ℚ), ((signedOrder r (z+1/2) : ℂ) * M K (z+1/2)) • r.char

private lemma project (r : Irr Gal(K/ℚ)) (z : ℂ) :
    r.coeff (coeff K z) = signedOrder r (z+1/2) * M K (z+1/2) := by
  classical
  simp [coeff, Irr.coeff_char]

private lemma ne_coeff {z : ℂ} {g : Gal(K/ℚ)} (h : coeff K z g ≠ 0) :
    ∃ r : Irr Gal(K/ℚ), signedOrder r (z+1/2) ≠ 0 := by
  by_contra! h'
  exact h (by simp [coeff,h',-one_div])

private lemma coeff_bound (z : ℂ) (g : Gal(K/ℚ)) (h : coeff K z g ≠ 0) :
    z.re ≤ 1/2 := by
  obtain ⟨_,hr⟩ := ne_coeff K h
  have := (inStrip_of_signedOrder_ne_zero hr).2
  simp at this
  linarith

/-- The mean vanishes on real frequencies: by character orthogonality
we reduce to the trivial type and then use that zeta has no real zeros there. -/
private lemma coeff_real (x : ℝ) :
    ∑ g, coeff K x g = 0 := by
  have h := project K 1 x
  rw [Irr.coeff_apply] at h
  have hn : signedOrder (K := K) 1 (x+1/2) = 0 := by
    simpa using signedOrder_one_real (K := K) (x+1/2)
  simpa [hn,-one_div] using h

private lemma coeff_finite (R : ℝ) :
    {z : ℂ | ‖z‖ ≤ R ∧ ∃ g, coeff K z g ≠ 0}.Finite := by
  suffices ∀ᶠ z in cofinite, ∀ r : Irr Gal(K/ℚ), ‖z‖ ≤ R → signedOrder r (z+1/2) = 0 by
    rw [← compl_compl {z | _}, ← mem_cofinite]
    filter_upwards [this] with z hz
    rintro ⟨hR,g,hg⟩
    obtain ⟨r,hr⟩ := ne_coeff K hg
    exact hr (hz r hR)
  rw [eventually_all]
  intro r
  have hs := (Equiv.addRight (1/2 : ℂ)).summable_iff.mpr (signedOrder_summable r)
  filter_upwards [hs.tendsto_cofinite_zero.eventually
    (gt_mem_nhds (show 0 < 1 / (1+|R|)^2 by positivity))] with z hz
  intro hR
  by_contra hne
  change |(signedOrder r (z+1/2) : ℝ)| / (1 + |(z+1/2).im|)^2 < _ at hz
  rw [show (z+1/2).im = z.im by simp] at hz
  refine (not_le.mpr hz) ?_
  gcongr ?_ / (1 + ?_)^2
  · exact_mod_cast Int.one_le_abs hne
  · exact (Complex.abs_im_le_norm z).trans (hR.trans (le_abs_self _))

private lemma coeff_series (g : Gal(K/ℚ)) (t : ℝ) :
    HasSum (fun z ↦ coeff K z g * Complex.exp (z * t))
      (∑ r, weilSum r (unitBand 0 t g⁻¹) (unitBand 0 0 1)) := by
  have hs := hasSum_sum fun r (_ : r ∈ Finset.univ) ↦
    (Equiv.addRight (1/2 : ℂ)).hasSum_iff.mpr
      ((unitBand_bvTest 0 t g⁻¹).hasSum_weilSum (unitBand_bvTest 0 0 1) r)
  refine hs.congr_fun (fun z ↦ ?_)
  rw [coeff, Finset.sum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, Equiv.coe_addRight,
    mixed, add_sub_cancel_right, mul_assoc]

private lemma coeff_summable (g : Gal(K/ℚ)) :
    Summable (fun z ↦ coeff K z g) := by
  simpa using (coeff_series K g 0).summable

private lemma sum_smul (r : Irr Gal(K/ℚ)) (b : ℝ) (f h : Gal(K/ℚ) → ℝ → ℝ) :
    weilSum r (b • f) h = b * weilSum r f h := by
  rw [weilSum, weilSum, ← tsum_mul_left]
  refine tsum_congr fun s ↦ ?_
  rw [weilH, fourier_smul, ← Complex.coe_smul, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul, weilH]
  ring

private lemma sum_smul_right (r : Irr Gal(K/ℚ)) (b : ℝ) (f h : Gal(K/ℚ) → ℝ → ℝ) :
    weilSum r f (b • h) = b * weilSum r f h := by
  rw [weilSum_conj, sum_smul, map_mul, Complex.conj_ofReal, ← weilSum_conj]

private lemma weil_smul (b : ℝ) (f : Gal(K/ℚ) → ℝ → ℝ) :
    weil K (b • f) = b^2 * weil K f := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, ofReal_weil, sum_smul, sum_smul_right,
    ← Finset.mul_sum]
  ring

private def v (g : Gal(K/ℚ)) (t : ℝ) :=
  ∑' z, coeff K z g * Complex.exp (z * t)

/-- Cross term for moving amplitude b. -/
private lemma cross (g : Gal(K/ℚ)) (t b : ℝ) :
    (weil K (unitBand 0 0 1 + b • unitBand 0 t g⁻¹) : ℂ) =
      ↑(b^2 * weil K (unitBand 0 0 g⁻¹) + weil K (unitBand 0 0 1) : ℝ) + b * v K g t := by
  rw [add_comm, ((unitBand_bvTest 0 t g⁻¹).smul b).weil_add (unitBand_bvTest _ _ _),
    weil_smul, Complex.ofReal_add]
  congr 1
  · rw [unitBand_shift, weil_shift]
  · simp only [v, sum_smul, ← Finset.mul_sum, (coeff_series K g t).tsum_eq]

private lemma initial (T : ℝ) :
    ∃ B : ℝ, ∀ (g : Gal(K/ℚ)) (t : ℝ), 0 ≤ t → t ≤ T → ‖v K g t‖ ≤ B := by
  let C (g) := ∑' z, ‖coeff K z g‖ * Real.exp (T/2)
  obtain ⟨B,hB⟩ := (finite_range C).bddAbove
  refine ⟨B, fun g t ht hT ↦ le_trans ?_ (hB (mem_range_self g))⟩
  refine tsum_of_norm_bounded
    (((coeff_summable K g).norm.mul_right _).hasSum) (fun z ↦ ?_)
  by_cases h : coeff K z g = 0
  · simp [h]
  simp only [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  gcongr
  linarith only [mul_le_mul_of_nonneg_right (coeff_bound K z g h) ht, hT]

open scoped ComplexOrder in
private lemma coeff_lower :
    ∃ C : ℝ, ∀ (g : Gal(K/ℚ)) (t : ℝ), 0 ≤ t →
      ((-C * (1+t) : ℝ) : ℂ) ≤ v K g t := by
  obtain ⟨C,hC,hc⟩ := weil_two_band K
  obtain ⟨T,hT⟩ := eventually_atTop.1 hc
  obtain ⟨A,hA⟩ := (finite_range fun g ↦ weil K (unitBand 0 0 g)).bddAbove
  have ha (g) : weil K (unitBand 0 0 g) ≤ |A| :=
    (hA (mem_range_self g)).trans (le_abs_self _)
  obtain ⟨B,hB⟩ := initial K T
  let D := max (C + 5 * |A|) B
  have hd : C + 5 * |A| ≤ D := le_max_left ..
  have hd0 : 0 ≤ D := le_trans (by positivity) hd
  refine ⟨D, fun g t ht ↦ ?_⟩
  have him : 0 = (v K g t).im := by
    simpa only [Complex.ofReal_one, one_mul, Complex.add_im, Complex.ofReal_im, zero_add]
      using congrArg Complex.im (cross K g t 1)
  refine ⟨?_, him⟩
  rw [Complex.ofReal_re]
  rcases le_total T t with h|h
  · obtain ⟨b,⟨lo,hi⟩,hb⟩ := hT t h
    have he := congrArg Complex.re (cross K g t b)
    simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul] at he
    have hx := (hb g⁻¹).trans_eq he
    have hp : 0 < b := zero_lt_one.trans_le lo
    have hd' : b^2 * weil K (unitBand 0 0 g⁻¹) ≤ 2^2 * |A| :=
      (mul_le_mul_of_nonneg_left (ha _) (sq_nonneg _)).trans (by gcongr)
    apply (mul_le_mul_iff_right₀ hp).mp
    have ht1 : 0 ≤ 1+t := by positivity
    linarith only [hd', hx, ha 1, mul_nonneg (abs_nonneg A) ht,
      mul_le_mul_of_nonneg_right (hd.trans (le_mul_of_one_le_left hd0 lo)) ht1]
  · have hn : |(v K g t).re| ≤ D := (Complex.abs_re_le_norm _).trans
      ((hB g t ht h).trans (le_max_right ..))
    linarith only [(abs_le.mp hn).1, mul_nonneg hd0 ht]

private lemma residue (r : Irr Gal(K/ℚ)) (z : ℂ) (hz : 0 < z.re) :
    (signedOrder r (z+1/2) : ℂ) * M K (z+1/2) = 0 := by
  obtain ⟨C,h⟩ := coeff_lower K
  refine landau (fun g z ↦ coeff K z g) (coeff_summable K) (fun g z ↦ coeff_bound K z g)
    (coeff_finite K) (fun x _ ↦ coeff_real K x) h
    (fun g ↦ (Nat.card Gal(K/ℚ) : ℂ)⁻¹ * r.char g⁻¹)
    (fun w ↦ (signedOrder r (w+1/2) : ℂ) * M K (w+1/2)) (fun w ↦ ?_) z hz
  rw [← project, Irr.coeff_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

variable {K}

private lemma le_half {r : Irr Gal(K/ℚ)} {s : ℂ} (h : signedOrder r s ≠ 0) :
    s.re ≤ 1/2 := by
  by_contra! hs
  have he := residue K r (s-1/2) (by simpa using hs)
  rw [sub_add_cancel] at he
  exact (mul_ne_zero (Int.cast_ne_zero.mpr h)
    (M_ne K (inStrip_of_signedOrder_ne_zero h))) he

public theorem locate {r : Irr Gal(K/ℚ)} {s : ℂ} (h : signedOrder r s ≠ 0) :
    s.re = 1/2 := by
  have h' : signedOrder r (1 - conj s) ≠ 0 := by rwa [signedOrder_reflect]
  have := le_half h'
  rw [Complex.sub_re, Complex.conj_re, Complex.one_re] at this
  linarith [le_half h]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Location
