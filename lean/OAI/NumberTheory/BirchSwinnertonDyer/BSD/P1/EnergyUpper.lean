module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.EnergyDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.FourierBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.Variation
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Count
import OAI.NumberTheory.BirchSwinnertonDyer.Bounds


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open NumberField Real MeasureTheory Set Common
open scoped Matrix.Norms.Frobenius

private lemma kernel_bound {d A L y n : ℝ} (hd : 0 ≤ d) (hL : 0 < L) (hn : 0 ≤ n)
    (h₁ : n ≤ √d * (A * L)) (h₂ : |y| * n ≤ √d * A) :
    n^2 ≤ (5/2 * A^2 * L) * (d * (2/L / ((2/L)^2 + (y-0)^2))) := by
  rw [← mul_div_assoc, ← mul_div_assoc, le_div_iff₀ (by positivity), sub_zero]
  have g₁ : n^2 * (2/L)^2 ≤ 4 * d * A^2 := calc
    _ ≤ (√d * (A * L))^2 * (2/L)^2 := by gcongr
    _ = _ := by rw [mul_pow, sq_sqrt hd]; field_simp; ring
  have g₂ : n^2 * y^2 ≤ d * A^2 := by
    simpa only [mul_pow, sq_abs, sq_sqrt hd, mul_comm (y^2)] using
      pow_le_pow_left₀ (by positivity) h₂ 2
  rw [mul_add]
  refine (add_le_add g₁ g₂).trans ?_
  field_simp
  exact le_of_eq (by ring)

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {f : Gal(K/ℚ) → ℝ → ℝ} {A L : ℝ}

private lemma termwise (hL : L ∈ Ioc (0 : ℝ) 1) (r : Irr Gal(K/ℚ))
    (h₁ : ∀ y, ‖fourier r f (center y)‖ ≤ √r.d * (A * L))
    (h₂ : ∀ y, |y| * ‖fourier r f (center y)‖ ≤ √r.d * A) :
    Summable (fun y ↦ (mult r y : ℝ) * ‖fourier r f (center y)‖ ^ 2) ∧
    (∑' y, (mult r y : ℝ) * ‖fourier r f (center y)‖ ^ 2) ≤
      (5/2 * A^2 * L) * ((r.d : ℝ) *
        ∑' y, (mult r y : ℝ) * (2/L / ((2/L)^2 + (y-0)^2))) := by
  have ha : 3/2 ≤ 2 / L := (le_div_iff₀ hL.1).mpr (by linarith [hL.2])
  have hp := ((mult_summable_poisson r ha 0).mul_left (r.d : ℝ)).mul_left (5/2 * A^2 * L)
  have hb (y : ℝ) := mul_le_mul_of_nonneg_left
    (kernel_bound (Nat.cast_nonneg _) hL.1 (norm_nonneg _) (h₁ y) (h₂ y))
    (Nat.cast_nonneg (mult r y))
  simp_rw [mul_left_comm ((mult r _ : ℝ)) (5/2 * A^2 * L),
    mul_left_comm ((mult r _ : ℝ)) r.d] at hb
  have hs := Summable.of_nonneg_of_le (fun _ ↦ by positivity) hb hp
  rw [← tsum_mul_left, ← tsum_mul_left]
  exact ⟨hs, hs.tsum_le_tsum hb hp⟩

private lemma log_factor {D d L : ℝ} (hD : 0 ≤ D) (hd : 0 ≤ d) (hL : 0 < L) :
    D + d * log (2 + 2/L + |(0:ℝ)|) ≤ 2 * (D + d * log (2 + 1/L)) := by
  rw [mul_add, mul_left_comm 2 d, two_mul (log _), ← log_mul (by positivity) (by positivity)]
  refine add_le_add (by linarith) (mul_le_mul_of_nonneg_left
    (log_le_log (by positivity) ?_) hd)
  rw [abs_zero, add_zero, show 2/L = 2*(1/L) by ring]
  nlinarith [show 0 < 1/L by positivity]

/-- Two transform bounds suffice for an energy estimate, uniformly in the level. -/
theorem spectralEnergy_le :
    ∃ C > 0, ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
      (f : Gal(K/ℚ) → ℝ → ℝ) (L : ℝ), L ∈ Ioc (0 : ℝ) 1 → ∀ A,
      (∀ (r : Irr Gal(K/ℚ)) y, ‖fourier r f (center y)‖ ≤ √r.d * (A * L)) →
      (∀ (r : Irr Gal(K/ℚ)) y, |y| * ‖fourier r f (center y)‖ ≤ √r.d * A) →
      spectralEnergy K f ≤ C * A^2 * L *
        (log |(discr K : ℝ)| + Module.finrank ℚ K * log (2 + 1/L)) := by
  obtain ⟨C,hC,h⟩ := mult_poisson
  refine ⟨5/2 * C, by positivity, fun K _ _ _ f L hL A h₁ h₂ ↦ ?_⟩
  rw [spectralEnergy, div_le_iff₀ (by positivity)]
  refine (Finset.sum_le_sum fun r _ ↦ (termwise hL r (h₁ r) (h₂ r)).2).trans ?_
  rw [← Finset.mul_sum]
  have ha : 3/2 ≤ 2/L := (le_div_iff₀ hL.1).mpr (by linarith [hL.2])
  have hD : 0 ≤ log |(discr K : ℝ)| :=
    log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))
  have hL' := hL.1
  refine (mul_le_mul_of_nonneg_left ((h K _ ha 0).trans
    (mul_le_mul_of_nonneg_left (log_factor hD (Nat.cast_nonneg _) hL') hC.le))
    (by positivity)).trans (le_of_eq ?_)
  ring

lemma BVSignal.exists_variationBound {J : Type*} [Finite J] {f : J → ℝ → ℝ}
    (hf : BVSignal f) : ∃ A, ∀ g, VariationBound (f g) univ A := by
  choose A hA using fun g ↦ (hf.bv g).exists_variationBound
  obtain ⟨C,hC⟩ := (finite_range A).bddAbove
  exact ⟨C, fun g ↦ (hA g).mono (hC (mem_range_self g))⟩

lemma BVTest.signal {J : Type*} {f : J → ℝ → ℝ} (hf : BVTest f) :
    BVSignal f :=
  ⟨hf.integrable, hf.bv⟩

lemma BVSignal.fourier_summable (hf : BVSignal f) (r : Irr Gal(K/ℚ)) :
    Summable (fun y ↦ (mult r y : ℝ) * ‖fourier r f (center y)‖ ^ 2) := by
  obtain ⟨A,hA⟩ := hf.exists_variationBound
  let := Fintype.ofFinite Gal(K/ℚ)
  let B := (Nat.card Gal(K/ℚ) : ℝ)⁻¹ * ∑ g, ∫ x, ‖f g x‖
  refine (termwise (L := 1) (A := max A B) ⟨zero_lt_one, le_rfl⟩ r (fun y ↦ ?_) (fun y ↦ ?_)).1
  · rw [mul_one]
    exact (norm_fourier_center_le r f y).trans
      (mul_le_mul_of_nonneg_left (le_max_right ..) (sqrt_nonneg _))
  · exact (mul_norm_fourier_center_le r hf.integrable hA y).trans
      (mul_le_mul_of_nonneg_left (le_max_left ..) (sqrt_nonneg _))

private lemma one_color {G : Type} [Group G] [Finite G] {f : G → ℝ → ℝ} {g₀ : G}
    (hs : ∀ g x, f g x ≠ 0 → g = g₀) (r : Irr G) (s : ℂ) :
    ‖fourier r f s‖ ≤ √r.d * ((Nat.card G : ℝ)⁻¹ *
      ‖laplace (fun x ↦ f g₀ x) (s - 1/2)‖) := by
  let := Fintype.ofFinite G
  unfold fourier fourierC
  refine (norm_finiteFourier_le_avg r _).trans (le_of_eq ?_)
  rw [Finset.sum_eq_single_of_mem g₀ (Finset.mem_univ _) (fun g _ hne ↦ ?_)]
  have hg (x) : f g x = 0 := not_ne_iff.mp (mt (hs g x) hne)
  simp [hg, laplace]

lemma laplace_short {f : ℝ → ℂ} {a L : ℝ} (hL : 0 ≤ L)
    (hv : VariationBound f univ A) (hs : Function.support f ⊆ Icc a (a+L))
    {z : ℂ} (hz : z.re = 0) :
    ‖laplace f z‖ ≤ A * L ∧ ‖z‖ * ‖laplace f z‖ ≤ A := by
  have hc := HasCompactSupport.of_support_subset_isCompact isCompact_Icc hs
  have hi : Integrable f :=
    (show BVTest (fun _ : Unit ↦ f) from ⟨fun _ ↦ hc, fun _ ↦ hv.bv⟩).integrable ()
  refine ⟨?_, hv.laplace_le hi hz⟩
  unfold laplace
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc a (a+L))]
  · conv_rhs => rw [← show volume.real (Icc a (a+L)) = L by simp [hL]]
    exact norm_setIntegral_le_of_norm_le_const (measure_Icc_lt_top)
      (fun x _ ↦ by simpa [Complex.norm_exp,hz] using hv.norm_le_of_compact hc x)
  · intro x hx
    rw [show f x = 0 from not_ne_iff.mp (mt (@hs x) hx), mul_zero]

theorem spectralEnergy_cell :
    ∃ C > 0, ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
      (f : Gal(K/ℚ) → ℝ → ℝ) (L : ℝ), L ∈ Ioc (0 : ℝ) 1 →
      ∀ (a : ℝ) (g₀ : Gal(K/ℚ)) (A : ℝ),
      (∀ g x, f g x ≠ 0 → g = g₀ ∧ x ∈ Icc a (a+L)) →
      VariationBound (f g₀) univ A →
      spectralEnergy K f ≤ C * A^2 * L / (Module.finrank ℚ K : ℝ) *
        (log |(discr K : ℝ)| / (Module.finrank ℚ K : ℝ) + log (2 + 1/L)) := by
  obtain ⟨C,hC,h⟩ := spectralEnergy_le
  refine ⟨C,hC,fun K _ _ _ f L hL a g₀ A hs hv ↦ ?_⟩
  have hs' : Function.support (fun x ↦ (f g₀ x : ℂ)) ⊆ Icc a (a+L) :=
    fun x hx ↦ (hs g₀ x (fun e ↦ hx (by simp [e]))).2
  have hl (y : ℝ) := laplace_short hL.1.le hv.ofReal hs'
    (z := center y - 1/2) (by simp)
  have h0 := one_color (fun g x hx ↦ (hs g x hx).1)
  simp_rw [IsGalois.card_aut_eq_finrank] at h0
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  apply le_trans (h K f L hL ((Module.finrank ℚ K : ℝ)⁻¹ * A) ?_ ?_)
  · refine le_of_eq ?_
    field_simp
  · intro r y
    rw [mul_assoc _ A L]
    refine (h0 r _).trans ?_
    gcongr
    exact (hl y).1
  · intro r y
    refine (mul_le_mul_of_nonneg_left (h0 r _) (abs_nonneg y)).trans ?_
    rw [mul_left_comm, mul_left_comm |y|]
    gcongr
    rw [show |y| = ‖center y - 1/2‖ by simp [center]]
    exact (hl y).2

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
