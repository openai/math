module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.DivArray
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Weil
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Location
import OAI.NumberTheory.BirchSwinnertonDyer.Test
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.FourierTransform
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1

open Common Set MeasureTheory
open scoped Matrix.Norms.Frobenius

section

variable (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]

public lemma spectralEnergy_eq_weil (f : Gal(K/ℚ) → ℝ → ℝ) :
    spectralEnergy K f = weil K f := by
  rw [weil_of_location K f (fun _ _ ↦ signedOrder_location)]
  simp [spectralEnergy, ← mult_eq_signedOrder]

variable {K} {f : Gal(K/ℚ) → ℝ → ℝ}

public lemma BVSignal.norm_packet_sq (hf : BVSignal f) :
    ‖packet K f‖ ^ 2 = spectralEnergy K f :=
  hf.packet_norm_of_mult mult_eq_signedOrder

end

namespace Difference

section

variable {J : Type} {f : J → ℝ → ℝ} {a L δ : ℝ}

private def On (f : J → ℝ → ℝ) (a L : ℝ) : Prop :=
  ∀ g x, f g x ≠ 0 → x ∈ Icc a (a+L)

private def step (δ : ℝ) (f : J → ℝ → ℝ) : J → ℝ → ℝ :=
  f + (-Real.exp (-δ/2)) • (fun g x ↦ f g (x - δ))

private lemma test_step (hf : BVTest f) (δ : ℝ) : BVTest (step δ f) :=
  hf.add ((hf.comp_add (-δ)).smul _)

private lemma on_step (hs : On f a L) (hδ : 0 ≤ δ) :
    On (step δ f) a (L+δ) := by
  intro g x hx
  by_cases h : f g x = 0
  · have h' : f g (x-δ) ≠ 0 := fun h' ↦ hx (by simp [step,h,h'])
    obtain ⟨h₁,h₂⟩ := hs g _ h'
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨h₁,h₂⟩ := hs g _ h
    exact ⟨h₁, by linarith⟩

variable {n : ℝ}

private def tilted (a n : ℝ) (f : J → ℝ → ℝ) (g : J) (x : ℝ) :=
  (Real.exp (n * (a-x)) * f g x) ^ 2

private lemma tilted_int (hf : BVTest f) (a n : ℝ) (g : J) :
    Integrable (tilted a n f g) := by
  unfold tilted
  simp only [mul_add, sub_eq_add_neg, mul_neg, ← neg_mul, Real.exp_add, mul_assoc]
  have h := ((hf.exp_mul (-n)).smul (Real.exp (n*a))).integrable_norm_sq g
  simpa only [Real.norm_eq_abs, sq_abs, Pi.smul_apply, smul_eq_mul] using h

private lemma tilted_ends (hf : BVTest f) (hs : On f a L) (hn : 0 ≤ n) (g : J) :
    Real.exp (-n*L)^2 * (∫ x, f g x ^ 2) ≤ (∫ x, tilted a n f g x) ∧
    (∫ x, tilted a n f g x) ≤ ∫ x, f g x ^ 2 := by
  rw [← integral_const_mul]
  have hi : Integrable (fun x ↦ f g x ^ 2) := by simpa using hf.integrable_norm_sq g
  have ht := tilted_int hf a n g
  refine ⟨integral_mono (hi.const_mul _) ht (fun x ↦ ?_),
    integral_mono ht hi (fun x ↦ ?_)⟩ <;>
    dsimp only <;> rw [tilted, mul_pow]
  · by_cases hx : f g x = 0
    · simp [hx]
    rw [neg_mul, ← mul_neg]
    gcongr
    linarith [(hs g x hx).2]
  · by_cases hx : f g x = 0
    · simp [hx]
    refine mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (by positivity) ?_)
    rw [Real.exp_le_one_iff]
    exact mul_nonpos_of_nonneg_of_nonpos hn (sub_nonpos.mpr (hs g x hx).1)

private lemma tilted_step (hf : BVTest f) (hδ : 0 ≤ δ) (hn : n * δ = 1) (g : J) :
    (1/4) * (∫ x, tilted a n f g x) ≤ ∫ x, tilted a n (step δ f) g x := by
  have hi := tilted_int hf a n g
  have hj : Integrable (fun x ↦ tilted a n f g (x-δ)) := hi.comp_add_right (-δ)
  calc
    _ = ∫ x, (1/2)*tilted a n f g x - (1/4)*tilted a n f g (x-δ) := by
      rw [integral_sub (hi.const_mul _) (hj.const_mul _),
        integral_const_mul, integral_const_mul, integral_sub_right_eq_self]
      ring
    _ ≤ _ := by
      refine integral_mono ((hi.const_mul _).sub (hj.const_mul _))
        (tilted_int (test_step hf δ) a n g) (fun x ↦ ?_)
      have hc : Real.exp (-1-δ/2) ≤ 1/2 :=
        calc _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
             _ ≤ 1/2 := by
              rw [Real.exp_neg, inv_eq_one_div]
              exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 1])
      change (1/2)*(Real.exp _ * _)^2 - (1/4)*(Real.exp _ * _)^2 ≤
        (Real.exp _ * (f g x + -Real.exp _ * f g (x-δ))) ^ 2
      rw [neg_mul, ← sub_eq_add_neg, mul_sub _ (f g x), ← mul_assoc _ _ (f g (x-δ)), ← Real.exp_add,
        show n*(a-x) + -δ/2 = (-1-δ/2) + n*(a-(x-δ)) by linarith,
        Real.exp_add, mul_assoc]
      exact (show ∀ X Y c : ℝ, 0 ≤ c → c ≤ 1/2 →
          1/2*X^2-1/4*Y^2 ≤ (X-c*Y)^2 from by
        intro X Y c hc0 hc
        nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc0 hc 2) (sq_nonneg Y),
          sq_nonneg (X-2*(c*Y))]) _ _ _ (by positivity) hc

private def diff (δ : ℝ) (f : J → ℝ → ℝ) : ℕ → J → ℝ → ℝ
  | 0 => f
  | k+1 => step δ (diff δ f k)

private lemma test_diff (hf : BVTest f) (δ : ℝ) (k : ℕ) : BVTest (diff δ f k) := by
  induction k with
  | zero => exact hf
  | succ k ih => exact test_step ih _

private lemma on_diff (hs : On f a L) (hδ : 0 ≤ δ) (k : ℕ) :
    On (diff δ f k) a (L+k*δ) := by
  induction k with
  | zero => simpa [diff]
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    exact on_step ih hδ

private lemma tilted_diff (hf : BVTest f) (hδ : 0 ≤ δ) (hn : n*δ = 1) (k : ℕ) (g : J) :
    (1/4)^k * (∫ x, tilted a n f g x) ≤ ∫ x, tilted a n (diff δ f k) g x := by
  induction k with
  | zero => simp [diff]
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih (by positivity)).trans
      (tilted_step (test_diff hf ..) hδ hn g)

private def rate (L : ℝ) : ℝ := 1/4 * Real.exp (-L)^2

/-- Lower bound on the cost in ordinary norm. -/
private lemma l2_diff [Fintype J] (hf : BVTest f) (hs : On f a L)
    (k : ℕ) (hδ : 0 ≤ δ) (hn : k*δ = 1) :
    rate L ^ k * l2Sq f ≤ l2Sq (diff δ f k) := by
  rw [l2Sq_def_real, l2Sq_def_real, mul_left_comm, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ ↦ ?_) (by positivity)
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg _
  refine le_trans ?_ (tilted_ends (test_diff hf ..) (on_diff hs hδ _) hk g).2
  refine le_trans ?_ (tilted_diff hf hδ hn k g)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (tilted_ends hf hs hk g).1 (by positivity))
  rw [rate, mul_pow, neg_mul, ← mul_neg, Real.exp_nat_mul, pow_right_comm, mul_assoc]

end

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {f : Gal(K/ℚ) → ℝ → ℝ} {δ : ℝ}

private lemma packet_step (hf : BVTest f) (hδ : 0 ≤ δ) :
    ‖packet K (step δ f)‖ ≤ 2 * ‖packet K f‖ := by
  have hs := BVSignal.of_bvTest hf
  rw [step, hs.packet_add ((hs.shift δ).smul _), (hs.shift δ).packet_smul, hs.packet_shift]
  apply (norm_add_le ..).trans
  rw [norm_smul, norm_neg, Real.norm_of_nonneg (Real.exp_pos _).le, DivArray.norm_phase]
  nlinarith [Real.exp_le_one_iff.mpr (show -δ/2 ≤ 0 by linarith), norm_nonneg (packet K f)]

private lemma energy_diff (hf : BVTest f) (hδ : 0 ≤ δ) (k : ℕ) :
    spectralEnergy K (diff δ f k) ≤ 4^k * spectralEnergy K f := by
  rw [← (BVSignal.of_bvTest (test_diff hf δ k)).norm_packet_sq,
    ← (BVSignal.of_bvTest hf).norm_packet_sq]
  induction k with
  | zero => simp [diff]
  | succ k ih =>
    rw [pow_succ' (4:ℝ), mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (by positivity))
    refine (pow_le_pow_left₀ (norm_nonneg _) (packet_step (test_diff hf ..) hδ) 2).trans ?_
    rw [mul_pow]
    norm_num

omit [IsGalois ℚ K] in
private lemma fourier_step (hf : BVTest f) (δ : ℝ) (r : Irr Gal(K/ℚ)) (s : ℂ) :
    fourier r (step δ f) s = (1 - Complex.exp ((s-1)*δ)) • fourier r f s := by
  have hs : BVTest (fun g x ↦ f g (x-δ)) := hf.comp_add _
  rw [step, hf.fourier_add (hs.smul _), fourier_smul, fourier_shift, neg_smul,
    ← Complex.coe_smul (Real.exp _), smul_smul, Complex.ofReal_exp,
    ← Complex.exp_add, sub_smul, one_smul, ← sub_eq_add_neg]
  rw [show (↑(-δ/2) : ℂ) + (s-1/2)*δ = (s-1)*δ by push_cast; ring]

section
omit [IsGalois ℚ K]

private lemma mass_diff (hf : BVTest f) (δ : ℝ) (k : ℕ) (hk : k ≠ 0) :
    mass (diff δ f k) (1/2) = 0 := by
  cases k with
  | zero => contradiction
  | succ k =>
    have hf' := fourier_step (test_diff hf δ k) δ 1 ((1:ℝ) : ℂ)
    rw [fourier_one_eq_mass] at hf'
    norm_num [smul_eq_zero] at hf'
    exact hf'

private lemma low (hf : BVTest f) (hδ : 0 ≤ δ) (k : ℕ) {R c : ℝ} (hR : (1+R)*δ ≤ 1)
    (hc : (2*((1+R)*δ))^2 ≤ c) (r : Irr Gal(K/ℚ)) (y : ℝ) (hy : |y| ≤ R) :
    ‖fourier r (diff δ f k) (center y)‖ ^ 2 ≤ c^k * ‖fourier r f (center y)‖ ^ 2 := by
  have h : ‖(center y - 1) * δ‖ ≤ (1+R)*δ := by
    rw [norm_mul, Complex.norm_of_nonneg hδ]
    refine mul_le_mul_of_nonneg_right ((Complex.norm_le_abs_re_add_abs_im _).trans ?_) hδ
    norm_num
    linarith
  have hc' : ‖1 - Complex.exp ((center y - 1)*δ)‖ ^ 2 ≤ c := by
    rw [norm_sub_rev]
    refine (pow_le_pow_left₀ (norm_nonneg _) ((Complex.norm_exp_sub_one_le
      (h.trans hR)).trans (mul_le_mul_of_nonneg_left h (by positivity))) 2).trans hc
  induction k with
  | zero => simp [diff]
  | succ k ih =>
    rw [diff, fourier_step (test_diff hf ..), norm_smul, mul_pow, pow_succ' c, mul_assoc]
    exact mul_le_mul hc' ih (sq_nonneg _) ((sq_nonneg _).trans hc)

end

private def cost (L : ℝ) :=
  ∑ j ∈ (finite_primeTime_le L).toFinset, primeWeight j

private lemma cost_nonneg (L : ℝ) : 0 ≤ cost L :=
  Finset.sum_nonneg fun _ _ ↦ (primeWeight_pos _).le

private lemma prime_le [Places K] (hf : BVTest f) {a L : ℝ} (hs : On f a L) :
    pTerm K f ≤ cost L * l2Sq f := by
  rw [pTerm, cost, tsum_eq_sum, Finset.sum_mul]
  · refine Finset.sum_le_sum fun j _ ↦ (le_abs_self _).trans ?_
    simpa using hf.abs_pCorr_le hf j
  · intro j hj
    simp at hj
    apply pCorr_zero
    intro g g' x hx
    by_contra h
    linarith [(hs g x hx).1, (hs _ _ h).2]

open Filter in
private lemma choose_power (R C ρ : ℝ) (hρ : 0 < ρ) :
    ∃ (k : ℕ) (δ : ℝ), k ≠ 0 ∧ 0 ≤ δ ∧ k*δ = 1 ∧ (1+R)*δ ≤ 1 ∧
      (2*((1+R)*δ))^2 ≤ ρ/2 ∧ C * (ρ/2)^k ≤ ρ^k := by
  have h : Tendsto (fun k : ℕ ↦ (1+R)*(k:ℝ)⁻¹) atTop (nhds 0) := by
    simpa using (tendsto_natCast_atTop_atTop.inv_tendsto_atTop).const_mul (1+R)
  have h₁ := h.eventually (ge_mem_nhds zero_lt_one)
  have h₂ := ((h.const_mul 2).pow 2).eventually
    (ge_mem_nhds (show (2*(0:ℝ))^2 < ρ/2 by linarith))
  have h₃ := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually
    (eventually_ge_atTop C)
  obtain ⟨k,hk,h₁,h₂,h₃⟩ := ((eventually_gt_atTop 0).and (h₁.and (h₂.and h₃))).exists
  refine ⟨k,_,hk.ne',by positivity,mul_inv_cancel₀ (by positivity), h₁,h₂, ?_⟩
  exact (mul_le_mul_of_nonneg_right h₃ (by positivity)).trans_eq (by rw [← mul_pow]; ring)

public theorem lower {L : ℝ} (_hL : 0 < L) :
    ∃ c > 0, ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
      (f : Gal(K/ℚ) → ℝ → ℝ), BVTest f → ∀ a,
      (∀ g, Function.support (f g) ⊆ Icc a (a+L)) →
      c * l2Sq f ≤ spectralEnergy K f := by
  obtain ⟨C,R,_,_,hy⟩ := yTerm_lower_low
    (show 0 ≤ 2 + cost (L+1) by linarith [cost_nonneg (L+1)])
  have hrate : 0 < rate L := by unfold rate; positivity
  obtain ⟨k,δ,hk,hδ,he,hr,hc,hC⟩ := choose_power R C _ hrate
  refine ⟨rate L ^ k / 4^k, by positivity, ?_⟩
  intro K _ _ _ f hf a hs
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_comm (spectralEnergy ..)]
  refine le_trans ?_ (energy_diff hf hδ k)
  let := Places.canonical K
  have hd := test_diff hf δ k
  rw [spectralEnergy_eq_weil, hd.weil_eq, mass_diff hf δ k hk, zero_mul, zero_add]
  have hs' : On f a L := fun g _ h ↦ hs g h
  have hs'' := on_diff hs' hδ k
  rw [he] at hs''
  specialize hy K _ _ hd hf ((rate L/2)^k) (by positivity) (low hf hδ k hr hc)
  linarith [l2_diff hf hs' k hδ he, mul_le_mul_of_nonneg_right hC (l2Sq_nonneg f),
    prime_le hd hs'']

end Difference
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
