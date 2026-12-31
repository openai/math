module
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Coupon.Average

/-!
Coupon design and numerical sizing.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Coupon

open Real Filter Tensor
open Tri

/-- How large is sufficiently large. -/
structure Ample (δ μ M : ℝ) : Prop where
  delta : 0 < δ
  delta_le : δ ≤ 1
  mu : 0 < μ
  four : 4 ≤ M
  large : 32 ≤ M * δ^2
  tolerance : (5 + 11*log M) / √M + 1/M ≤ min δ μ

open scoped Topology in
theorem ample {δ μ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) (hm : 0 < μ) (t : ℕ) :
    ∀ᶠ M in atTop, Ample δ μ M ∧ (t : ℝ) + 1 ≤ M := by
  have h : Tendsto (fun x : ℝ ↦ log x / √x) atTop (𝓝 0) := by
    simpa [sqrt_eq_rpow] using
      (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero

  have ht : Tendsto (fun x : ℝ ↦ (5 + 11*log x) / √x + 1/x) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero, add_div, mul_div_assoc, id] using
      (((tendsto_const_nhds (x := (5:ℝ))).div_atTop tendsto_sqrt_atTop).add (h.const_mul 11)).add
        ((tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_id)
  filter_upwards [eventually_ge_atTop (4:ℝ), eventually_ge_atTop (32 / δ^2),
    ht.eventually (ge_mem_nhds (lt_min hd hm)), eventually_ge_atTop ((t:ℝ)+1)]
      with M h₁ h₂ h₃ h₄
  exact ⟨⟨hd, hd', hm, h₁, (div_le_iff₀ (by positivity)).mp h₂, h₃⟩, h₄⟩

/-- Data and assumptions for the coupon construction. -/
structure Pack (F S D R C I : Type) [Field F] [CharZero F]
    [Fintype D] [Nonempty D] [Fintype R] [Nonempty R]
    [Fintype C] [Fintype I] [Nonempty I] where
  u : RawX F S
  fmt : Format S D
  A : Tri F R D C
  σ : I → Equiv.Perm R
  gates : Finset (MatIso R R)
  M : ℝ
  s : ℝ
  H : ℝ
  δ : ℝ
  μ : ℝ
  k : ℝ
  desk : Desk u fmt k
  width : k ≤ s / √M
  fits : Fits u fmt A σ M s H δ
  size : Ample δ μ M
  card : (gates.card : ℝ) + 1 ≤ M

namespace Pack

variable {F S D R C I : Type} [Field F] [CharZero F]
    [Fintype D] [Nonempty D] [Fintype R] [Nonempty R]
    [Fintype C] [Fintype I] [Nonempty I]
variable (p : Pack F S D R C I)

/-- Grid of strikes. -/
abbrev Grid := Fin (⌈p.M^2⌉₊ + 1)

def strike (j : p.Grid) : ℝ := j.val * (p.s / p.M)

/-- Exception indices: a gate (or padding) and a grid strike. -/
abbrev Visits := Option ↥p.gates × p.Grid
/-- Copies of the main block. -/
abbrev Run := Fin (⌊p.M^10⌋₊ + 1)
/-- Indices in the coupon. -/
abbrev Labels := p.Visits ⊕ p.Run

abbrev split : p.Visits ⊕ p.Run ≃ p.Labels := Equiv.refl _

/-- Max loss on one label from the contact on the whole coupon. -/
def tax : ℝ := p.k * (1 + log (Fintype.card p.Labels))

theorem m_one : 1 ≤ p.M := le_trans (by norm_num) p.size.four
theorem m_pos : 0 < p.M := zero_lt_one.trans_le p.m_one
theorem radius : 0 < p.s * p.M := mul_pos p.fits.scale p.m_pos
theorem step : 0 < p.s / p.M := div_pos p.fits.scale p.m_pos
theorem strike_nonneg (j : p.Grid) : 0 ≤ p.strike j := mul_nonneg (by positivity) p.step.le

theorem round {t : ℝ} (h : 0 ≤ t) (h' : t ≤ p.s * p.M) :
    ∃ j, t ≤ p.strike j ∧ p.strike j ≤ t + p.s / p.M := by
  have hm := p.m_pos
  have h₁ : t / (p.s / p.M) ≤ p.M^2 := by
    refine (div_le_iff₀ p.step).mpr (h'.trans ?_)
    apply le_of_eq
    field_simp
  refine ⟨⟨_, Nat.lt_succ_of_le (Nat.ceil_mono h₁)⟩, (div_le_iff₀ p.step).mp (Nat.le_ceil _), ?_⟩
  have h₂ := (Nat.ceil_lt_add_one (div_nonneg h p.step.le)).le

  rw [← div_self p.step.ne', ← add_div] at h₂
  exact (le_div_iff₀ p.step).mp h₂

private theorem visits : (Fintype.card p.Visits : ℝ) ≤ p.M^4 := by
  have h : p.M^2 + 2 ≤ p.M^3 := by
    linarith [mul_le_mul_of_nonneg_left p.size.four (sq_nonneg p.M), one_le_pow₀ (n := 2) p.m_one]
  have hm := p.m_pos
  simp only [Visits, Grid, Fintype.card_prod, Fintype.card_option, Fintype.card_coe,
    Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [pow_succ' p.M 3]
  exact mul_le_mul p.card (by linarith [Nat.ceil_lt_add_one (sq_nonneg p.M)]) (by positivity) hm.le

private theorem labels :
    (Fintype.card p.Labels : ℝ) ∈ Set.Icc (p.M^10) (p.M^11) := by
  have h : 0 ≤ (Fintype.card p.Visits : ℝ) := by positivity
  have hm := p.m_pos
  simp only [Labels, Run, Fintype.card_sum, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  constructor
  · linarith [Nat.lt_floor_add_one (p.M ^ 10)]
  · linarith [Nat.floor_le (by positivity : 0 ≤ p.M ^ 10), p.visits,
      pow_le_pow_right₀ p.m_one (by decide : 4 ≤ 10), one_le_pow₀ (n := 10) p.m_one,
      mul_le_mul_of_nonneg_left p.size.four (by positivity : 0 ≤ p.M ^ 10)]

private theorem log_nn : 0 ≤ log (Fintype.card p.Labels) :=
  log_nonneg (by exact_mod_cast Fintype.card_pos (α := p.Labels))

theorem k_tax : p.k ≤ p.tax := le_mul_of_one_le_right p.desk.nonneg (by linarith [p.log_nn])

theorem budget :
    p.tax + 4*p.k + p.s / p.M ≤ p.s * min p.δ p.μ := by
  have h := log_le_log (by positivity) p.labels.2
  rw [log_pow] at h
  push_cast at h
  calc
    _ = p.k * (5 + log (Fintype.card p.Labels)) + p.s / p.M := by unfold tax; ring
    _ ≤ p.s / √p.M * (5 + 11 * log p.M) + p.s / p.M := by
      have hw := p.desk.nonneg.trans p.width
      have := p.log_nn
      gcongr
      · exact p.width
    _ = p.s * ((5 + 11*log p.M) / √p.M + 1 / p.M) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left p.size.tolerance p.fits.scale.le

theorem tax_le : p.tax ≤ p.s * p.δ := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (min_le_left p.δ p.μ) p.fits.scale.le)
  linarith [p.budget, p.step, p.desk.nonneg]

private theorem rare : share p.split * p.M^6 ≤ 1 := by
  have hm := p.m_pos
  unfold share
  rw [div_mul_eq_mul_div, div_le_one (by positivity)]
  calc
    _ ≤ p.M^4 * p.M^6 := by gcongr; exact p.visits
    _ = p.M^10 := by ring
    _ ≤ _ := p.labels.1

private theorem small : share p.split * p.M^5 * 32 ≤ p.δ^2 := by
  apply le_of_mul_le_mul_left _ p.m_pos
  linarith only [p.rare, p.size.large]

/-- Contribution to d² of all the visits. -/
theorem rare_square : share p.split * (p.s*p.M)^2 ≤ (p.s*p.δ)^2 := by
  have h : share p.split * p.M^2 ≤ p.δ^2 := by
    refine (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ p.m_one (by decide : 2 ≤ 5)) (share.pos p.split).le).trans ?_
    linarith [p.small, sq_nonneg p.δ]
  rw [mul_pow, mul_pow, mul_left_comm]
  gcongr

/-- Permitted extra cost of visits when the discount is not too high. -/
theorem rare_fee {a : ℝ} (ha : 0 < a) (h : 1/a ≤ 2*p.M) :
    share p.split * (p.s*p.M + p.tax) ≤ p.s * (p.δ^2 * a^4) := by
  have htax : p.tax ≤ p.s*p.M := p.tax_le.trans (mul_le_mul_of_nonneg_left
    (p.size.delta_le.trans p.m_one) p.fits.scale.le)
  calc
    _ ≤ share p.split * (p.s*p.M + p.s*p.M) :=
        mul_le_mul_of_nonneg_left (by linarith) (share.pos p.split).le
    _ ≤ share p.split * (p.s*p.M + p.s*p.M) * (2*p.M*a)^4 :=
        le_mul_of_one_le_right (mul_nonneg (share.pos p.split).le (by linarith [p.radius]))
          (one_le_pow₀ ((div_le_iff₀ ha).mp h))

    _ = p.s * ((share p.split * p.M^5 * 32) * a^4) := by ring
    _ ≤ _ := by
      have := p.fits.scale
      gcongr
      exact p.small

end Pack
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Coupon
