module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.Count.Engine.Mean

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.Count
open BSDSpec.P8.Law Function Finset
open Module (finrank)
open scoped BigOperators

namespace Engine
variable (q : ℕ) [Fact q.Prime]

/-! ### Rudvalis–Shinoda weights

`q` is the prime.
`Q q j` is the j-th power of q².
-/

def Q (j : ℕ) := (q : ℝ)^(2*j)

def b (m : ℕ) := ∏ j ∈ range m, (Q q (j+1) - 1)

section
omit [Fact q.Prime]

@[simp] lemma Q_zero : Q q 0 = 1 := by simp [Q]

lemma Q_add (j i : ℕ) : Q q (j+i) = Q q j * Q q i := by
  rw [Q,Q,Q,Nat.mul_add,pow_add]

lemma Q_step (j : ℕ) : Q q (j+1) = Q q j * (q : ℝ)^2 := Q_add q _ _

@[simp] lemma b_zero : b q 0 = 1 := by simp [b]

lemma b_step (m : ℕ) : b q (m+1) = b q m * (Q q (m+1) - 1) := prod_range_succ _ _

end

lemma Qpos (j : ℕ) : 0 < Q q j := pow_pos (qp q) _

lemma Qnz (j : ℕ) : Q q j ≠ 0 := (Qpos q j).ne'

lemma excess (j : ℕ) : 0 < Q q (j+1) - 1 :=
  sub_pos.mpr (one_lt_pow₀ (q1 q) (by omega))

lemma bpos (m : ℕ) : 0 < b q m := by
  induction m with
  | zero => simp
  | succ m ih => rw [b_step]; exact mul_pos ih (excess q _)

lemma bnz (m : ℕ) : b q m ≠ 0 := (bpos q m).ne'

def expn (j i : ℕ) : ℤ := j*(2-(j:ℤ)) + i*(1-2*(j:ℤ))

def w (j i : ℕ) := (-1 : ℝ)^i * (q : ℝ)^expn j i / (b q j * b q i)

lemma w_right (j i : ℕ) :
    w q (j+1) i * (Q q (j+1) - 1) = q / Q q (j+i) * w q j i := by
  have h : expn (j+1) i = expn j i + 1 - ((2*(j+i) : ℕ) : ℤ) := by
    unfold expn
    push_cast
    ring
  rw [w, w, h, zpow_sub₀ (qnz q), zpow_natCast, ← Q, zpow_add₀ (qnz q), zpow_one, b_step]
  field_simp [(excess q j).ne', Qnz, bnz]

lemma w_left (j i : ℕ) :
    w q j (i+1) * (Q q (j+(i+1)) - Q q j) = -(q : ℝ) * w q j i := by
  have h : expn j (i+1) = expn j i + 1 - ((2*j : ℕ) : ℤ) := by
    unfold expn
    push_cast
    ring
  rw [w, w, h, zpow_sub₀ (qnz q), zpow_natCast, ← Q, zpow_add₀ (qnz q), zpow_one, b_step,
      pow_succ, Q_add q j, ← mul_sub_one]
  field_simp [(excess q i).ne', Qnz, bnz]

/-- Signed layer of fixed total index `g`. -/
def W (g : ℕ) (f : ℕ → ℝ) := ∑ j ∈ range (g+1), w q j (g-j) * f j

section
omit [Fact q.Prime]

@[simp] lemma W_zero (f) : W q 0 f = f 0 := by simp [W,w,expn]

lemma W_congr (g : ℕ) {f h} (eqn : ∀ j, j ≤ g → f j = h j) : W q g f = W q g h :=
  sum_congr rfl fun j hj => by rw [eqn j (Nat.lt_succ_iff.mp (mem_range.mp hj))]

lemma W_add (g : ℕ) (f h : ℕ → ℝ) :
    W q g (fun j => f j + h j) = W q g f + W q g h := by
  simp [W, mul_add, sum_add_distrib]

lemma W_mul (g : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    W q g (fun j => c * f j) = c * W q g f := by
  simp [W, mul_sum, mul_left_comm]

end

lemma W_right (g : ℕ) (f : ℕ → ℝ) :
    W q (g+1) (fun j => (Q q j - 1) * f j) =
      q / Q q g * W q g (fun j => f (j+1)) := by
  rw [W, W, sum_range_succ', Q_zero, sub_self, zero_mul, mul_zero, add_zero, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [← mul_assoc, w_right, Nat.succ_sub_succ, Nat.add_sub_of_le (by simpa using hj),
    mul_assoc]

lemma W_left (g : ℕ) (f : ℕ → ℝ) :
    W q (g+1) (fun j => (Q q (g+1) - Q q j) * f j) =
      -(q : ℝ) * W q g f := by
  rw [W, W, sum_range_succ, sub_self, zero_mul, mul_zero, add_zero, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  have k := w_left q j (g-j)
  rw [show j+(g-j+1) = g+1 by omega] at k
  rw [show g+1-j = g-j+1 by omega, ← mul_assoc, k, mul_assoc]

/-- Mass cancels in every layer after the first. -/
lemma W_const (g : ℕ) (c : ℝ) :
    W q g (fun _ => c) = if g = 0 then c else 0 := by
  induction g with
  | zero => simp
  | succ g ih =>
    rw [_root_.ite_eq_right (Nat.succ_ne_zero _)]
    apply (mul_eq_zero.mp (show (Q q (g+1)-1) * W q (g+1) (fun _ => c) = 0 from ?_)).resolve_left
      (excess q _).ne'
    rw [← W_mul]
    have k (j) :
        (Q q (g+1)-1) * c = (Q q j - 1) * c + (Q q (g+1) - Q q j) * c := by ring
    rw [W_congr q _ (fun j _ => k j), W_add, W_right, W_left, ih]
    split
    · subst g; simp
    · simp

/-- Telescoping the two recurrences. -/
lemma W_mix (g : ℕ) (h : ℕ → ℝ) :
    W q g (fun j => mix (Q q j)⁻¹ (h j) (h (j+1))) =
      (Q q g)⁻¹ * W q g (fun j => h (j+1)) := by
  cases g with
  | zero => simp [mix]
  | succ g =>
    let f (j) := h j / Q q j
    let r := (Q q g)⁻¹
    have k (j) :
        mix (Q q j)⁻¹ (h j) (h (j+1)) =
          ((Q q j - 1) * f j + (Q q (g+1) - Q q j) * (r * f (j+1))) +
          (Q q (g+1))⁻¹ * h (j+1) := by
      simp only [mix, r, f, Q_step]
      field_simp [Qnz, qnz q]
      ring
    rw [funext k, W_add, W_add, W_right, W_left, W_mul, W_mul]
    dsimp only [r]
    ring

/-- Pair average with weight ratio (Q q j − 1):1. -/
def mate (f : ℕ → ℝ) (j : ℕ) :=
  mix (Q q j)⁻¹ (f (2*j-1)) (f (2*j))

def aux (f : ℕ → ℝ) (j : ℕ) :=
  mix (q / Q q j) (f (2*j-1)) (f (2*j))

omit [Fact q.Prime] in
@[simp] lemma mate_zero (f) : mate q f 0 = f 0 := by simp [mate, mix]

lemma mate_bias (f) (j : ℕ) :
    mate q (bias q f) j = (Q q j - 1) * ((q : ℝ)⁻¹ * aux q f j) := by
  cases j with
  | zero => simp [bias]
  | succ j =>
    simp only [mate, bias, aux, mix, Q, Nat.mul_succ, Nat.add_one_sub_one, pow_succ]
    field_simp [qnz q]

lemma mate_branch (f) (j : ℕ) :
    mate q (branch q f) j = mix (Q q j)⁻¹ (aux q f j) (aux q f (j+1)) := by
  cases j with
  | zero =>
    rw [mate_zero, Q_zero]
    norm_num [branch, mix, aux, Q]
    field_simp [qnz q]
  | succ j =>
    simp only [mate, branch, aux, mix, Q, Nat.mul_succ, Nat.add_one_sub_one, pow_succ]
    field_simp [qnz q]
    ring

/-- Candidate distribution, applied to test function f. -/
def RS (g : ℕ) (f : ℕ → ℝ) :=
  ∑ a ∈ range (g+1), W q a (mate q f)

omit [Fact q.Prime] in
lemma RS_start (f) : RS q 0 f = f 0 := by simp [RS]

lemma RS_shift (g : ℕ) (k : ℝ) (f : ℕ → ℝ) :
    RS q g (fun i => k + f i) = k + RS q g f := by
  have h : mate q (fun i => k + f i) = fun j => k + mate q f j := by
    ext j
    unfold mate mix
    ring
  unfold RS
  simp only [h, W_add, W_const, sum_add_distrib]
  simp

lemma RS_bias (g : ℕ) (f : ℕ → ℝ) :
    RS q (g+1) (bias q f) = RS q g (branch q f) := by
  have h : W q 0 (mate q (bias q f)) = 0 := by simp [bias]
  rw [RS, RS, sum_range_succ', h, add_zero]
  refine sum_congr rfl fun a _ => ?_
  rw [funext (mate_bias q f), W_right, W_mul, funext (mate_branch q f), W_mix]
  field_simp [qnz q, Qnz]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Law.Count.Engine
