module

public import Mathlib.Topology.UnitInterval
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Echo test bands for relay circuits

Elementary estimates relating rates (logarithmic growth per unit time)
to powers of the scale `D` used in the circuit game.

Pitch `p` counts dyadic ticks. The period multiplier at rate `β` thus has
norm `exp (β * Cyl.shift p)`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Circuit

set_option autoImplicit false

@[expose] public section
noncomputable section

open Real Set
local notation "period" p : max => (((((p : ℕ) : ℤ) : ℝ)) * Real.log 2)

def beta (D : ℝ) := 2 * log (2 * D) / log 2

def left (p : ℕ) (D : ℝ) := D ^ (2 * p) / 2
def right (p : ℕ) (D : ℝ) := 2 * D ^ (2 * p)

def Upper (p : ℕ) (D : ℝ) (z : ℂ) : Prop :=
  ‖z‖ ∈ Icc ((1.5 * D) ^ (2 * p)) ((2.5 * D) ^ (2 * p))

def Lower (p : ℕ) (D : ℝ) (z : ℂ) : Prop :=
  ‖z‖ ∈ Icc ((0.3 * D) ^ (2 * p)) ((0.7 * D) ^ (2 * p))

def Between (p : ℕ) (D : ℝ) (z : ℂ) : Prop :=
  z.im = 0 ∧ z.re ∈ Icc (left p D) (right p D)

/-- Margin on the border defect `q`: forces a sign change in its real part on
the real interval of multipliers (the `Between` region). -/
def Margin (p : ℕ) (D : ℝ) (z q : ℂ) : Prop :=
  ‖q - (1 - (D : ℂ) ^ (2 * p) / z)‖ ≤ 1 / 8

/-- Splitting one circuit strength between two sibling colours.
Height counts active cycles. In applications on leg `n` we allow `n` (through cycle `n-1`)
or `n+1`, unless the colour is absent altogether. -/
def MildSplit (n : ℕ) (height : Bool → ℕ) (d : Bool → ℝ) : Prop :=
  d false ^ 4 + d true ^ 4 = 1 ∧ ∀ b, d b = 0 ∨ n ≤ height b

def Solo (n : ℕ) (height : Bool → ℕ) (d : Bool → ℝ) : Prop :=
  d false = 1 ∧ d true = 0 ∧ n < height false

/-- Pitch-`p` test multipliers for a site on leg `n`.
We always test the big circle (with radial wiggle) corresponding to the leg's rate
`beta D`. Under the special configuration used at the right knee (`Solo`),
we also test the small circle corresponding to the next leg's rate
`beta (D/4)`, and run a bordered test on the real interval separating them.
The predicate only concerns an individual configuration, without cross-leg dependence. -/
def Test (n p : ℕ) (t : unitInterval) (D : ℝ)
    (height : Bool → ℕ) (d : Bool → ℝ) (border : Bool) (z : ℂ) : Prop :=
  if border then Solo n height d ∧ t = 1 ∧ Between p D z
  else (MildSplit n height d ∧ Upper p D z) ∨ (Solo n height d ∧ t = 1 ∧ Lower p D z)

/-! ## Rate to multiplier -/

variable {p : ℕ} {D : ℝ}

theorem beta_continuousAt (hD : 0 < D) : ContinuousAt beta D :=
  .div_const (.mul continuousAt_const
    ((continuousAt_const.mul continuousAt_id).log (mul_ne_zero (by norm_num) hD.ne'))) _

private theorem log2_pos : 0 < log 2 := log_pos (by norm_num)
private theorem log2_le_one : log 2 ≤ 1 := by
  exact (log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)

theorem beta_div_four (hD : 0 < D) : beta (D / 4) = beta D - 4 := by
  unfold beta
  rw [show 2 * (D / 4) = (2 * D) / 2 ^ 2 by ring,
    log_div (by positivity) (by positivity), log_pow]
  have := log2_pos
  push_cast
  field_simp
  ring

theorem exp_scaled (p : ℕ) (x : ℝ) :
    exp (x * period p) = (exp (x / 2 * log 2)) ^ (2 * p) := by
  rw [← exp_nat_mul]
  push_cast
  congr 1
  ring

theorem exp_root (hD : 0 < D) : exp (beta D / 2 * log 2) = 2 * D := by
  rw [show beta D / 2 * log 2 = log (2 * D) by
    unfold beta; field_simp [log2_pos.ne']]
  exact exp_log (by positivity)

theorem exp_pitch (p : ℕ) (hD : 0 < D) :
    exp (beta D * period p) = (2 * D) ^ (2 * p) := by
  rw [exp_scaled, exp_root hD]

private theorem small_exp {x : ℝ} (hx : |x| ≤ 0.1) :
    exp (x / 2 * log 2) ∈ Icc (0.75 : ℝ) 1.25 := by
  have hm : |x / 2 * log 2| ≤ 0.1 / 2 * 1 := by
    rw [abs_mul, abs_div, abs_of_pos log2_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul (by gcongr) log2_le_one log2_pos.le (by norm_num)
  obtain ⟨lo, hi⟩ := abs_le.mp hm
  constructor
  · exact le_trans (by linarith only [lo]) (Real.add_one_le_exp _)
  · exact (exp_le_exp.mpr hi).trans
      ((exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num))

theorem big_circle (p : ℕ) (hD : 0 < D) {x : ℝ} (hx : |x - beta D| ≤ 0.1) :
    exp (x * period p) ∈ Icc ((1.5 * D) ^ (2 * p)) ((2.5 * D) ^ (2 * p)) := by
  rw [exp_scaled, show x / 2 * log 2 =
      (x - beta D) / 2 * log 2 + beta D / 2 * log 2 by ring, exp_add, exp_root hD]
  obtain ⟨lo, hi⟩ := small_exp hx
  constructor <;> apply pow_le_pow_left₀ (by positivity)
  · linarith only [mul_le_mul_of_nonneg_right lo hD.le]
  · linarith only [mul_le_mul_of_nonneg_right hi hD.le]

theorem small_circle (p : ℕ) (hD : 0 < D) :
    exp (beta (D / 4) * period p) ∈ Icc ((0.3 * D) ^ (2 * p)) ((0.7 * D) ^ (2 * p)) := by
  rw [exp_pitch _ (by positivity)]
  constructor <;> apply pow_le_pow_left₀ (by positivity) <;> linarith only [hD]

theorem left_le_right (p : ℕ) (hD : 0 ≤ D) : left p D ≤ right p D := by
  unfold left right
  linarith only [pow_nonneg hD (2 * p)]

theorem left_lower (hp : 2 ≤ p) (hD : 0 ≤ D) : (D / 2) ^ (2 * p) ≤ left p D := by
  unfold left
  rw [div_pow]
  exact div_le_div_of_nonneg_left (by positivity) (by norm_num)
    (le_self_pow₀ (by norm_num) (by omega))

theorem right_upper (hp : 2 ≤ p) (hD : 0 ≤ D) : right p D ≤ (2 * D) ^ (2 * p) := by
  unfold right
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right
    (le_self_pow₀ (by norm_num) (by omega)) (by positivity)

theorem between_circles (hp : 2 ≤ p) (hD : 0 < D)
    {x : ℝ} (hx : x ∈ Icc (left p D) (right p D)) :
    |x| ∈ Icc (exp (beta (D / 4) * period p)) (exp (beta D * period p)) := by
  have lo : 0 ≤ left p D := by unfold left; positivity
  rw [exp_pitch _ (by positivity), exp_pitch _ hD, show 2 * (D / 4) = D / 2 by ring,
    abs_of_nonneg (lo.trans hx.1)]
  exact ⟨(left_lower hp hD.le).trans hx.1, hx.2.trans (right_upper hp hD.le)⟩

/-! ## Test multiplier bounds and border signs -/

variable {n : ℕ} {t : unitInterval} {height : Bool → ℕ} {d : Bool → ℝ} {border : Bool} {z : ℂ}

theorem Solo.split (h : Solo n height d) : MildSplit n height d := by
  obtain ⟨hf, ht, hi⟩ := h
  refine ⟨by rw [hf, ht]; norm_num, ?_⟩
  rintro (_ | _)
  · exact Or.inr hi.le
  · exact Or.inl ht

theorem Test.split (h : Test n p t D height d border z) : MildSplit n height d := by
  unfold Test at h
  split at h
  · exact h.1.split
  · exact h.elim And.left fun h => h.1.split

theorem Between.norm_re (h : Between p D z) (hD : 0 ≤ D) : ‖z‖ = z.re := by
  have lo : 0 ≤ left p D := by unfold left; positivity
  conv_lhs => rw [show z = z.re from Complex.ext rfl h.1]
  rw [Complex.norm_real, Real.norm_of_nonneg (lo.trans h.2.1)]

theorem Test.norm_lower (h : Test n p t D height d border z) (hp : 2 ≤ p) (hD : 0 ≤ D) :
    (0.3 * D) ^ (2 * p) ≤ ‖z‖ := by
  unfold Test at h
  split at h
  · have b := h.2.2
    rw [b.norm_re hD]
    refine le_trans ?_ ((left_lower hp hD).trans b.2.1)
    exact pow_le_pow_left₀ (by positivity) (by linarith only [hD]) _
  · rcases h with h | h
    · exact le_trans (pow_le_pow_left₀ (by positivity) (by linarith only [hD]) _) h.2.1
    · exact h.2.2.1

theorem Test.norm_upper (h : Test n p t D height d border z) (hp : 2 ≤ p) (hD : 0 ≤ D) :
    ‖z‖ ≤ (2.5 * D) ^ (2 * p) := by
  unfold Test at h
  split at h
  · have b := h.2.2
    rw [b.norm_re hD]
    exact b.2.2.trans ((right_upper hp hD).trans
      (pow_le_pow_left₀ (by positivity) (by linarith only [hD]) _))
  · rcases h with h | h
    · exact h.2.2
    · exact h.2.2.2.trans (pow_le_pow_left₀ (by positivity) (by linarith only [hD]) _)

theorem step_lower {R : ℝ} (hR : 1 ≤ R) (hD : exp (100 * R) ≤ D) :
    exp (50 * R) ≤ 0.3 * D := by
  calc
    _ ≤ 0.3 * exp (50 * R) * exp (50 * R) := by
      exact le_mul_of_one_le_left (by positivity) (by linarith only [add_one_le_exp (50 * R), hR])
    _ ≤ _ := by
      rw [mul_assoc, ← exp_add, show 50 * R + 50 * R = 100 * R by ring]
      gcongr

theorem Test.exp_lower (h : Test n p t D height d border z)
    (hp : 2 ≤ p) {R : ℝ} (hR : 1 ≤ R) (hD : exp (100 * R) ≤ D) :
    exp (100 * R * p) ≤ ‖z‖ := by
  refine le_trans ?_ (h.norm_lower hp ((exp_pos _).le.trans hD))
  rw [show 100 * R * p = ((2 * p : ℕ) : ℝ) * (50 * R) by push_cast; ring, exp_nat_mul]
  exact pow_le_pow_left₀ (exp_pos _).le (step_lower hR hD) _

theorem Test.period_lower (h : Test n p t D height d border z)
    (hp : 2 ≤ p) {R : ℝ} (hR : 1 ≤ R) (hD : exp (100 * R) ≤ D) :
    exp (100 * R * period p) ≤ ‖z‖ := by
  refine le_trans (exp_le_exp.mpr ?_) (h.exp_lower hp hR hD)
  push_cast
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (by positivity) log2_le_one) (by linarith only [hR])

variable {q : ℂ}

theorem Margin.re_left (h : Margin p D (left p D) q) (hD : 0 < D) : q.re ≤ -(7 / 8) := by
  have h0 : (D : ℂ) ^ (2 * p) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hD.ne')
  unfold Margin left at h
  push_cast at h
  rw [show (D : ℂ) ^ (2 * p) / ((D : ℂ) ^ (2 * p) / 2) = 2 by field_simp,
    show (1 : ℂ) - 2 = -1 by norm_num] at h
  have m := (Complex.re_le_norm _).trans h
  rw [Complex.sub_re, Complex.neg_re, Complex.one_re] at m
  linarith only [m]

theorem Margin.re_right (h : Margin p D (right p D) q) (hD : 0 < D) : 3 / 8 ≤ q.re := by
  have h0 : (D : ℂ) ^ (2 * p) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hD.ne')
  unfold Margin right at h
  push_cast at h
  rw [show (D : ℂ) ^ (2 * p) / (2 * (D : ℂ) ^ (2 * p)) = 1 / 2 by field_simp] at h
  have m := (abs_le.mp ((Complex.abs_re_le_norm _).trans h)).1
  norm_num at m
  linarith only [m]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Circuit
