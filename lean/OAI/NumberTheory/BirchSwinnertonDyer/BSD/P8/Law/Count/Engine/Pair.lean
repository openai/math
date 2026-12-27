module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.Count.Engine.Weight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.Count.Engine.Symmetry

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.Count
open BSDSpec.P8.Law Function Finset
open Module (finrank)
open scoped BigOperators

namespace Engine
variable (q : ℕ) [Fact q.Prime]

/-!
### Conditional probability on a pair of dimensions

Write x = −q^(−2h). Depending on r even or odd,
moving forward from dimension 2j by two multiplies the probability
by a factor 1 + x Q_j or 1 + x Q_{j+1};
on the pair average, it is the former in both cases.
-/

def argument (r : ℕ) := -(Q q ((r+1)/2))⁻¹

def factors (x : ℝ) (j : ℕ) := ∏ i ∈ range j, (1 + Q q i * x)

section
omit [Fact q.Prime]

lemma conditional_vanish {r d : ℕ} (h : r < d) :
    conditional q r d = 0 := by
  unfold conditional
  rw [prod_eq_zero (mem_range.mpr h) (by simp), mul_zero]

lemma conditional_step (r d : ℕ) :
    conditional q r (d+1) = conditional q r d *
      (if d%2 = r%2 then 1 - (q : ℝ)^((d : ℤ)-r) else 1) := by
  rcases lt_trichotomy r d with h|h|h
  · rw [conditional_vanish q (by omega), conditional_vanish q h, zero_mul]
  · subst d
    rw [conditional_vanish q (by omega)]
    simp
  unfold conditional
  rw [prod_range_succ, show r-d = (r-(d+1)) + 1 by omega, beta_step,
    show (d : ℤ)-r = -(((r-(d+1)+1 : ℕ)) : ℤ) by omega, zpow_neg, zpow_natCast]
  split_ifs <;> first | omega | ring

end

lemma conditional_at (r d j : ℕ)
    (h : d + 2*((r+1)/2) = r + 2*j) :
    conditional q r (d+1) = conditional q r d * (1 + Q q j * argument q r) := by
  rw [conditional_step, _root_.ite_eq_left (by omega),
    show (d : ℤ)-r = ((2*j : ℕ) : ℤ) - ((2*((r+1)/2) : ℕ) : ℤ) by omega,
    zpow_sub₀ (qnz q), zpow_natCast, zpow_natCast, ← Q, ← Q, argument]
  ring

omit [Fact q.Prime] in
lemma conditional_same (r d : ℕ) (h : d%2 ≠ r%2) :
    conditional q r (d+1) = conditional q r d := by
  rw [conditional_step, _root_.ite_eq_right h, mul_one]

omit [Fact q.Prime] in
lemma mate_even (r j : ℕ) (h : r%2 = 0) :
    mate q (conditional q r) j = conditional q r (2*j) := by
  cases j with
  | zero => simp
  | succ j =>
    rw [mate, Nat.mul_succ, Nat.add_one_sub_one, conditional_same q r (2*j+1) (by omega), mix]
    ring

lemma mate_odd (r j : ℕ) (h : r%2 ≠ 0) :
    mate q (conditional q r) (j+1) =
      conditional q r (2*j) * (1 + argument q r) := by
  rw [mate, Nat.mul_succ, Nat.add_one_sub_one,
    conditional_at q r (2*j+1) (j+1) (by omega),
    conditional_same q r (2*j) (by omega), mix]
  field_simp [Qnz]
  ring

lemma mate_step (r j : ℕ) :
    mate q (conditional q r) (j+1) =
      mate q (conditional q r) j * (1 + Q q j * argument q r) := by
  by_cases h : r%2 = 0
  · rw [mate_even q _ _ h, mate_even q _ _ h, Nat.mul_succ,
      conditional_same q r (2*j+1) (by omega),
      conditional_at q r _ j (by omega)]
  rw [mate_odd q _ _ h]
  cases j with
  | zero => simp
  | succ j =>
    rw [mate_odd q _ _ h, Nat.mul_succ,
      conditional_at q r (2*j+1) (j+1) (by omega),
      conditional_same q r (2*j) (by omega)]
    ring

lemma mate_cond (r j : ℕ) :
    mate q (conditional q r) j =
      beta q r * factors q (argument q r) j := by
  induction j with
  | zero =>
    rw [mate_zero]
    simp [conditional,factors]
  | succ j ih =>
    rw [mate_step, ih, mul_assoc, factors, factors, prod_range_succ]

/-! ### Coefficient cancellation -/

/-- q-binomial coefficient (base q²) times q^(a(a−1)). -/
def C (j a : ℕ) :=
  (∏ i ∈ range a, (Q q j - Q q i)) / b q a

omit [Fact q.Prime] in
@[simp] lemma C_zero (j) : C q j 0 = 1 := by simp [C]

omit [Fact q.Prime] in
lemma C_gt {j a} (h : j < a) : C q j a = 0 := by
  unfold C
  rw [prod_eq_zero (mem_range.mpr h) (by simp), zero_div]

omit [Fact q.Prime] in
lemma C_next (j a : ℕ) :
    C q j (a+1) =
      (Q q j - 1) * (Q q a / (Q q (a+1) - 1) * C q (j-1) a) := by
  cases j with
  | zero => rw [C_gt q (Nat.succ_pos _), Q_zero, sub_self, zero_mul]
  | succ j =>
    have s (i) :
        Q q (j+1) - Q q (i+1) = (Q q j - Q q i) * (q : ℝ)^2 := by
      rw [sub_mul, Q_step, Q_step]
    rw [C, prod_range_succ', Q_zero]
    simp only [s]
    rw [prod_mul_distrib, prod_const, card_range, ← pow_mul, ← Q, b_step, C,
      Nat.add_one_sub_one, div_eq_mul_inv, mul_inv_rev]
    ring

lemma C_step (j a : ℕ) :
    C q (j+1) (a+1) = C q j (a+1) + Q q j * C q j a := by
  have k : C q j (a+1) = (Q q j - Q q a) / (Q q (a+1) - 1) * C q j a := by
    rw [C, C, prod_range_succ, b_step, div_eq_mul_inv, mul_inv_rev]
    ring
  rw [k, C_next, Nat.add_one_sub_one]
  field_simp [(excess q a).ne']
  rw [Q_step, Q_step]
  ring

lemma factors_sum (x : ℝ) (g j : ℕ) (hj : j ≤ g) :
    factors q x j = ∑ a ∈ range (g+1), x^a * C q j a := by
  induction j with
  | zero =>
    rw [sum_range_succ', sum_eq_zero (by
      intro a _
      rw [C_gt q (Nat.succ_pos _), mul_zero])]
    simp [factors]
  | succ j ih =>
    let F (j a) := x^a * C q j a
    have h (a) : F (j+1) (a+1) = F j (a+1) + F j a * (Q q j * x) := by
      unfold F
      rw [C_step, pow_succ]
      ring
    have k : (∑ a ∈ range g, F j a) = factors q x j := by
      rw [ih (by omega), sum_range_succ, C_gt q hj, mul_zero, add_zero]
    have l : (∑ a ∈ range g, F j (a+1)) + F (j+1) 0 = factors q x j := by
      rw [ih (by omega), sum_range_succ']
      simp [F]
    change _ = ∑ a ∈ range (g+1), F (j+1) a
    rw [sum_range_succ']
    simp only [h]
    rw [sum_add_distrib, ← sum_mul, k, add_right_comm, l, factors, prod_range_succ, mul_add,
      mul_one]
    rfl

/-- Summing the layer coefficient reduces both indices, so the mass
cancellation leaves only the diagonal. -/
lemma cancellation (g a : ℕ) :
    W q g (fun j => C q j a) = if g = a then (q : ℝ)^a / b q a else 0 := by
  induction a generalizing g with
  | zero =>
    simp only [C_zero, W_const, b_zero, pow_zero, div_one]
  | succ a ih =>
    cases g with
    | zero => rw [W_zero, C_gt q (Nat.succ_pos _), _root_.ite_eq_right (by omega)]
    | succ g =>
      simp only [C_next (a := a)]
      rw [W_right]
      simp only [Nat.add_one_sub_one]
      rw [W_mul, ih]
      split
      next h =>
        subst g
        rw [_root_.ite_eq_left rfl, b_step, pow_succ]
        field_simp [bnz, Qnz, (excess q a).ne']
      next h => rw [_root_.ite_eq_right (by omega), mul_zero, mul_zero]

omit [Fact q.Prime] in
lemma W_sum (g : ℕ) (f : ℕ → ℕ → ℝ) :
    W q g (fun j => ∑ a ∈ range (g+1), f a j) = ∑ a ∈ range (g+1), W q g (f a) := by
  simp only [W, mul_sum]
  rw [sum_comm]

lemma W_factors (g : ℕ) (x : ℝ) :
    W q g (factors q x) = (x * q)^g / b q g := by
  rw [W_congr q g (factors_sum q x g),
    W_sum q g (fun a j => x^a * C q j a)]
  simp [W_mul, cancellation, mul_pow, mul_div_assoc]

def term (r a : ℕ) := (argument q r * q)^a / b q a

omit [Fact q.Prime] in
lemma z_Q (j : ℕ) : (q : ℝ)^(2*(j:ℤ)) = Q q j := by
  rw [show 2*(j:ℤ) = ((2*j : ℕ) : ℤ) by omega, zpow_natCast, Q]

lemma proportion_sum (r g : ℕ) :
    proportion q g r = beta q r * ∑ a ∈ range (g+1), term q r a := by
  unfold proportion
  refine congrArg _ (sum_congr rfl (fun a _ => ?_))
  rw [zpow_mul, zpow_natCast, ← mul_pow, zpow_sub₀ (qnz q), zpow_one,
    z_Q, term, argument]
  simp [div_eq_mul_inv, mul_comm, b, Q]

lemma RS_cond (g r : ℕ) : RS q g (conditional q r) = proportion q g r := by
  rw [RS, proportion_sum, mul_sum]
  refine sum_congr rfl (fun a _ => ?_)
  rw [funext (mate_cond q r), W_mul, W_factors]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.Count.Engine
