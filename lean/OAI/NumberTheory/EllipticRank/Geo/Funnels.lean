module

public import OAI.NumberTheory.EllipticRank.Geo.Laser

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

namespace Rise
open scoped Stage Shape Classical
variable {p : Stage} (r : Rise p)

inductive Turn | take | keep | emit

def buckets (w : ℕ) := ⌈r.rate * w⌉₊

/-- For each axis, how the two registers exchange bits: into main, to
extra, or neither. Computed from main width; independent of data. -/
def turn (w : ℕ) :=
  if r.buckets w < p.A then Turn.take
  else if r.buckets w > 4*p.A then Turn.emit
  else Turn.keep

def Turn.main (t : Turn) (m : ℕ) :=
  match t with
  | .take => 2*m
  | .keep => m
  | .emit => (m+1)/2

def Turn.extra (t : Turn) (n : ℕ) :=
  match t with
  | .take => (n+1)/2
  | .keep => n
  | .emit => 2*n

/-- Main register size (polynomial state count). -/
def width : ℕ → ℕ
  | 0 => p.A
  | i+1 => (r.turn (width i)).main (r.buckets (width i))

/-- Extra register size (initially for bypass data). -/
def depth : ℕ → ℕ
  | 0 => r.bypass
  | i+1 => (r.turn (r.width i)).extra (depth i)

def mode (i) := r.turn (r.width i)

theorem buckets_range (w : ℕ) :
    r.rate * w ≤ (r.buckets w : ℝ) ∧ (r.buckets w : ℝ) < r.rate*w + 1 :=
  ⟨Nat.le_ceil _, Nat.ceil_lt_add_one (by grows)⟩

theorem width_range (i) : p.A ≤ r.width i ∧ r.width i ≤ 4*p.A := by
  induction i with
  | zero => rw [width]; omega
  | succ i ih =>
    have l : p.A ≤ 2*r.buckets (r.width i) := by
      cash only [ih, (r.buckets_range (r.width i)).1,
        mul_le_mul_of_nonneg_right r.rate_rule.1 (Nat.cast_nonneg (r.width i))]
    have u : r.buckets (r.width i) ≤ 8*p.A := by
      cash only [ih, (r.buckets_range (r.width i)).2,
        mul_le_mul_of_nonneg_right r.rate_rule.2 (Nat.cast_nonneg (r.width i))]
    rw [width,turn]
    split_ifs <;> dsimp [Turn.main] <;> omega

@[scoped lcash_rule] theorem width_rule (i) :
    (p.A : ℝ) ≤ (r.width i : ℝ) ∧ (r.width i : ℝ) ≤ 4*p.A :=
  by exact_mod_cast r.width_range i

instance (i) : NeZero (r.width i) := ⟨by grows⟩

theorem width_succ (i) :
    r.width (i+1) = (r.mode i).main (r.buckets (r.width i)) :=
  by rw [width,mode]

theorem depth_succ (i) : r.depth (i+1) = (r.mode i).extra (r.depth i) :=
  by rw [depth,mode]

theorem buckets_amp (i) :
    (r.buckets (r.width i) : ℝ) + 1 ≤ (r.t/r.u) * r.width i := by
  have := mul_le_mul_of_nonneg_right r.rate_le (Nat.cast_nonneg (r.width i))
  have : 3 ≤ (3/(p.A : ℝ)) * r.width i := by
    cash only [p.A_pos',r.width_rule i]
  cash [(r.buckets_range (r.width i)).2]

theorem buckets_le (h : r.rate ≤ 1) (w) : r.buckets w ≤ w :=
  Nat.ceil_le.mpr (mul_le_of_le_one_left (Nat.cast_nonneg _) h)

theorem no_emit (h : r.rate ≤ 1) (i) : r.mode i ≠ .emit := by
  have := (r.buckets_le h (r.width i)).trans (r.width_range i).2
  simp [mode, turn, not_lt.mpr this]
  split_ifs <;> simp

theorem no_take (h : 1 ≤ r.rate) (i) : r.mode i ≠ .take := by
  have : p.A ≤ r.buckets (r.width i) := by
    exact_mod_cast (r.width_rule i).1.trans
      ((le_mul_of_one_le_left (Nat.cast_nonneg _) h).trans
        (r.buckets_range (r.width i)).1)
  simp [mode, turn, not_lt.mpr this]
  split_ifs <;> simp

def capacity (i : ℕ) : ℝ := r.width i * (r.depth i : ℝ)

private theorem half_up (m : ℕ) :
    2*((((m+1)/2 : ℕ)) : ℝ) ≤ m+1 := by
  exact_mod_cast (by omega : 2*((m+1)/2) ≤ m+1)

private theorem capacity_hi (h : 1 ≤ r.rate) (i) :
    r.capacity i ≤ p.A * (r.bypass * (r.t/r.u)^i) := by
  induction i with
  | zero => simp [capacity,depth,width]
  | succ i ih =>
    calc
      _ ≤ ((r.buckets (r.width i) : ℝ) + 1) * r.depth i := by
        rw [capacity,width_succ,depth_succ]
        cases e : r.mode i with
        | take => cases r.no_take h i e
        | keep => dsimp [Turn.main,Turn.extra]; cash only
        | emit =>
          simp only [Turn.main,Turn.extra,Nat.cast_mul,Nat.cast_ofNat]
          rw [←mul_assoc,mul_comm _ (2:ℝ)]
          exact mul_le_mul_of_nonneg_right (half_up _) (Nat.cast_nonneg _)
      _ ≤ (r.t/r.u) * r.capacity i := by
        rw [capacity,←mul_assoc]
        gcongr
        exact r.buckets_amp i
      _ ≤ _ := (mul_le_mul_of_nonneg_left ih (by grows)).trans_eq (by rw [pow_succ]; ring)

theorem capacity_bound (i) :
    r.capacity i ≤ p.A * (r.bypass * (r.t/r.u)^i) + 4*(i:ℝ)*(p.A : ℝ) := by
  rcases le_total 1 r.rate with h|h
  · exact (r.capacity_hi h i).trans (le_add_of_nonneg_right (by positivity))
  induction i with
  | zero => simp [capacity,depth,width]
  | succ i ih =>
    let g := (r.buckets (r.width i) : ℝ) / r.width i
    have e : g * r.capacity i = (r.buckets (r.width i) : ℝ) * r.depth i := by
      unfold g capacity
      rw [←mul_assoc,div_mul_cancel₀ _ (by grows)]
    have gl : g ≤ 1 := (div_le_one (by grows)).mpr (by exact_mod_cast r.buckets_le h _)
    have gu : g ≤ r.t/r.u :=
      (div_le_iff₀ (by grows)).mpr ((le_add_of_nonneg_right zero_le_one).trans (r.buckets_amp i))
    have gn : 0 ≤ g := by unfold g; positivity
    calc
      _ ≤ (r.buckets (r.width i) : ℝ) * ((r.depth i : ℝ)+1) := by
        rw [capacity,width_succ,depth_succ]
        cases t : r.mode i with
        | emit => cases r.no_emit h i t
        | keep => dsimp [Turn.main,Turn.extra]; cash only
        | take =>
          simp only [Turn.main,Turn.extra,Nat.cast_mul,Nat.cast_ofNat]
          rw [mul_comm (2:ℝ),mul_assoc]
          exact mul_le_mul_of_nonneg_left (half_up _) (Nat.cast_nonneg _)
      _ ≤ g * r.capacity i + 4*p.A := by
        rw [e,mul_add,mul_one]
        exact add_le_add le_rfl (by exact_mod_cast (r.buckets_le h _).trans (r.width_range i).2)
      _ ≤ _ := by
        apply (add_le_add (mul_le_mul_of_nonneg_left ih gn) le_rfl).trans
        rw [mul_add]
        apply (add_le_add
          (add_le_add (mul_le_mul_of_nonneg_right gu (by grows))
            (mul_le_of_le_one_left (by grows) gl)) le_rfl).trans_eq
        rw [pow_succ,Nat.cast_succ]
        ring

/-- Final capacity (hence maximum load per y tile in assignment before
phases) has plenty of slack relative to palette size. -/
theorem load_bound : r.capacity p.e.d ≤ p.e.s^80000 * r.I := by
  have h := (mul_le_mul_of_nonneg_right r.bypass_rule' (by grows)).trans r.reserve
  grows [h,r.capacity_bound p.e.d]

end Rise
end OAI.NumberTheory.EllipticRank.Geo
