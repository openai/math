module

public import OAI.NumberTheory.Beal.NeutralSubstitution.Syntax
public import OAI.NumberTheory.Beal.NeutralSubstitution.Auxiliary

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.NeutralSubstitution

open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

open Cone WindowPrice Spectral

/-- Clearing denominators. -/
structure Cleared (x : Row K) where
  d : 𝓞 K
  ne : d ≠ 0
  num : Row (𝓞 K)
  eqn (i) : (num i : K) = d * x i

lemma cleared_nonempty (x : Row K) : Nonempty (Cleared x) := by
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (𝓞 K)) x
  choose n hn using hd
  exact ⟨⟨d, nonZeroDivisors.coe_ne_zero _, n, hn⟩⟩

def clearRow (x : Row K) : Cleared x := Classical.choice (cleared_nonempty x)

namespace Signals

variable {X : Type} {A : Env X} {J : Type} (Y : Signals K A J)

/-- Reading on an auxiliary row; `τ` controls the drop at infinity. -/
def rowWin (j : J) (σ : Gal(K/ℚ)) (χ : Row K) (τ : ℝ) (hτ : 0 ≤ τ) :
    Win K A where
  cut := Y.cut
  x a := ∑ i, (clearRow χ).num i * (σ • Y.y j a i)
  typed := (Y.typed j).post (fun v => ∑ i, (clearRow χ).num i * (σ • v i))
  d := (clearRow χ).d
  ne := (clearRow χ).ne
  tau := τ
  nonneg := hτ

lemma rowWin_value (j : J) (σ : Gal(K/ℚ)) (χ : Row K) (τ : ℝ) (hτ : 0 ≤ τ) (a : X) :
    ((Y.rowWin j σ χ τ hτ).x a : K) / (Y.rowWin j σ χ τ hτ).d =
      ∑ i, χ i * (σ • Y.y j a i : 𝓞 K) := by
  rw [div_eq_iff, mul_comm, Finset.mul_sum]
  · simp [rowWin, Cleared.eqn, mul_assoc]
  · exact_mod_cast (Y.rowWin j σ χ τ hτ).ne

lemma rowWin_rms [Finite X] [Nonempty X] [Finite J] :
    ∃ C : ℝ, ∀ (j : J) (σ : Gal(K/ℚ)) (χ : Row K) (τ : ℝ) (hτ : 0 ≤ τ),
      (∀ (v : InfinitePlace K) (i : Fin 2), v (χ i) ≤ exp (-τ)) →
      (Y.rowWin j σ χ τ hτ).rms ≤ C := by
  let f (p : J × X × Gal(K/ℚ) × (K →+* ℂ)) : ℝ :=
    ∑ i, ‖p.2.2.2 ((p.2.2.1 • Y.y p.1 p.2.1 i : 𝓞 K) : K)‖
  obtain ⟨C, hC⟩ := (Set.finite_range f).bddAbove
  refine ⟨(3 + C^2) / 2, ?_⟩
  intro j σ χ τ hτ hχ
  unfold Win.rms
  let := Fintype.ofFinite X
  apply div_le_div_of_nonneg_right _ zero_le_two
  refine le_trans (log_le_self ?_) ?_
  · exact add_nonneg (by split <;> norm_num) (mul_nonneg (exp_pos _).le
      (Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => sq_nonneg _))
  apply add_le_add (by split <;> norm_num)
  change exp (2*τ) * _ ≤ C^2
  rw [Finset.mul_expect]
  apply Finset.expect_le Finset.univ_nonempty
  intro v _
  rw [Finset.mul_expect]
  apply Finset.expect_le Finset.univ_nonempty
  intro a _
  rw [two_mul, exp_add, ← sq, ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [← le_inv_mul_iff₀ (exp_pos τ), ← exp_neg, rowWin_value, map_sum]
  calc
    _ ≤ exp (-τ) * f (j, a, σ, v) := by
      apply (norm_sum_le _ _).trans
      unfold f
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [map_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right (hχ (.mk v) i) (norm_nonneg _)
    _ ≤ exp (-τ) * C :=
      mul_le_mul_of_nonneg_left (hC (Set.mem_range_self _)) (exp_pos _).le

variable {s : Input K} {φ : FinPlace K → Gal(K/ℚ)} {S : Finset (FinPlace K)}
  {d : ℝ} {p : Nat.Primes} {m : ℕ}
  (a : Aux s φ S d p m) (hd : 0 ≤ d) {κ : ℝ}

def auxWin (hd : 0 ≤ d) (i : Fin m) (k : Fin 2) (j : J) (σ : Gal(K/ℚ)) : Win K A :=
  Y.rowWin j σ (a.χ i k) ((a.D i).hi * d) (mul_nonneg (a.D i).hi_pos.le hd)

variable [Fintype J]

/-- The readings on auxiliary rows. -/
def star (hd : 0 ≤ d) (hκ : 0 < κ) : Test K A :=
  ∑ i, ∑ k, ∑ j, ∑ σ,
    Test.win (Y.auxWin a hd i k j σ) ((a.D i).scale κ hκ) (Y.t j)

lemma star_discount (hκ : 0 < κ) :
    (Y.star a hd hκ).discount κ = ∑ i, ∑ k, ∑ j, ∑ σ,
      Test.win (Y.auxWin a hd i k j σ) ((a.D i).scale κ hκ) (Y.t j - d) := by
  have h (i : Fin m) : κ * ((a.D i).hi * d / (κ * (a.D i).hi)) = d := by
    have := (a.D i).hi_pos
    field_simp
  simp [star, Test.win, auxWin, rowWin, h]

variable (s φ S p m)
open scoped Topology

/-- For fixed number of bands and frequency ratio, this fee tends to zero. -/
lemma star_fee [Finite X] [Nonempty X] (hκ : 0 < κ) (z : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, ∀ a : Aux s φ S d p m, (∀ i, B ≤ (a.D i).lo) →
      (∀ i, (a.D i).lo / (a.D i).hi = z) →
        κ * (Y.star a hd hκ).fee ≤ ε := by
  obtain ⟨C, hC⟩ := Y.rowWin_rms
  let M := Y.cut.I.mass * |WindowPrice.psi z + C|
  have ht : Tendsto (fun B =>
      ∑ _i : Fin m, ∑ _k : Fin 2, ∑ _j : J, ∑ _σ : Gal(K/ℚ), M / B) atTop (𝓝 0) := by
    simp only [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc]
    exact tendsto_const_nhds.div_atTop tendsto_id
  obtain ⟨B, hB, hB'⟩ := ((eventually_gt_atTop 0).and (ht.eventually_le_const hε)).exists
  refine ⟨B, ?_⟩
  intro a ha hz
  apply le_trans _ hB'
  simp only [star, map_sum, Test.win, Test.fee_run, Cmd.fee, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
    Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun σ _ => ?_
  rw [Band.width_scale, Band.lo_scale, Band.hi_scale, mul_div_mul_left _ _ hκ.ne', hz]
  have hmass : 0 ≤ Y.cut.I.mass := by unfold Sector.mass; positivity
  have hrms : (Y.auxWin a hd i k j σ).rms ≤ C :=
    hC _ _ _ _ _ (by simpa only [← neg_mul] using (a.admits i k).small)
  have hw : (a.D i).width ≤ B⁻¹ := calc
    _ ≤ 1 / (a.D i).lo := sub_le_self _ (one_div_nonneg.mpr (a.D i).hi_pos.le)
    _ ≤ B⁻¹ := by rw [← one_div]; gcongr; exact ha i
  calc
    _ = (a.D i).width *
        (Y.cut.I.mass * (WindowPrice.psi z + (Y.auxWin a hd i k j σ).rms)) := by
          rw [show (Y.auxWin a hd i k j σ).cut = Y.cut from rfl]
          field_simp
    _ ≤ B⁻¹ * M :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        ((add_le_add_right hrms _).trans (le_abs_self _)) hmass) (a.D i).width_pos.le
      |>.trans (mul_le_mul_of_nonneg_right hw (mul_nonneg hmass (abs_nonneg _)))
    _ = M / B := by ring

end Signals
end OAI.NumberTheory.Beal.NeutralSubstitution
