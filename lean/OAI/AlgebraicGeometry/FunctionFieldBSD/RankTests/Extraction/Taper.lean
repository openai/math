module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.RankTests.Codes

/-!
# Strip cutoff lengths

A strip reserves width `b` for a query, on layers up to `P`. The spare length is charged
to a payer, a special non-query point. To keep the resulting cutoffs decreasing, taper
off the reservation over a further `b` layers.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Coding
open Function Module

variable {k : Type} [Field k]

namespace Setup
variable {d : ℕ} (q : Setup d)

theorem b_pos : 0 < q.b :=
  lt_of_lt_of_le (by have := q.N_pos; positivity) q.b_ge

theorem b_le : q.b ≤ q.P := by
  rw [P, pow_two]
  simpa using Nat.mul_le_mul_left q.b (show 1 ≤ q.b from q.b_pos)

theorem Ppos : 0 < q.P := q.b_pos.trans_le q.b_le

theorem Pm : q.P ≤ q.m := Nat.le_mul_of_pos_left _ q.h_pos

theorem s_eq : q.s = q.m + 6*q.P := add_mul ..

theorem ds : d*q.s ≤ q.B := by
  unfold s B
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ q.l_ge

theorem PB : q.P ≤ q.B :=
  calc q.P ≤ q.s := by rw [q.s_eq]; omega
       _ ≤ d*q.s := Nat.le_mul_of_pos_left _ (by have := q.two_le; omega)
       _ ≤ _ := q.ds

theorem Allowed.le {q : Setup d} {l} (h : q.Allowed l) (i j) : l i j ≤ q.B :=
  calc
    _ ≤ ∑ i, l i j := Finset.single_le_sum (f := fun i => l i j) (by intros; omega)
      (Finset.mem_univ _)
    _ ≤ _ := h.fits j
    _ ≤ _ := le_trans ((Nat.sub_le ..).trans
      (Nat.mul_le_mul_left _ (Nat.sub_le ..))) q.ds

def root : Site d := W ⟨0, by have := q.two_le; omega⟩

inductive Side | H | V

def payer : Side → Site d
| .H => Y ⟨0, by have := q.two_le; omega⟩
| .V => W ⟨1, by have := q.two_le; omega⟩

def weight : Side → Site d → ℕ
| .H, i => if i.1 then 0 else 1
| .V, i => if i = q.payer .V then d else 0

theorem query_root (s) : q.weight s q.root = 0 := by
  cases s <;> simp [weight, payer, root, W]

theorem query_H (i) : q.weight .H (W i) = 0 := rfl

theorem query_V (i) : q.weight .V (Y i) = 0 := by simp [weight, payer, W, Y]

theorem payer_pos (s) : 0 < q.weight s (q.payer s) := by
  cases s
  · exact Nat.one_pos
  · simp [weight]; have := q.two_le; omega

theorem sum_weight (s) : ∑ i, q.weight s i = d := by
  cases s
  · simp [Site, Fintype.sum_prod_type, weight]
  · simp [weight]

/-- Width reserved. -/
def taper (j : Fin q.m) := q.b - (j.val - q.P)

/-- Uniform credit of payer; more than suffices to cover taper. -/
def credit (a : Fin q.b) := d*(5*q.P) - (2*d*(a.val*q.b) + q.c)

def strip (s : Side) (a : Fin q.b) (i : Site d) (j : Fin q.m) :=
  a.val*q.b + q.weight s i * (q.m+q.P-j.val) +
    (if i = q.payer s then q.credit a - q.taper j else 0)

theorem strip_query {s i} (h : q.weight s i = 0) (a j) :
    q.strip s a i j = a.val*q.b := by
  have : i ≠ q.payer s := by rintro rfl; exact (q.payer_pos s).ne' h
  simp [strip, h, this]

theorem strip_H (a i j) : q.m+q.P-j.val ≤ q.strip .H a (Y i) j := by
  unfold strip; rw [show q.weight .H (Y i) = 1 from rfl, one_mul]; omega

theorem strip_cost (s a j) :
    (∑ i, q.strip s a i j) + q.taper j + q.c = d*(q.s-j.val) := by
  have c : q.c ≤ q.P :=
    calc
      _ ≤ 2*q.c*q.h := le_trans (by omega : q.c ≤ 2*q.c) (Nat.le_mul_of_pos_right _ q.h_pos)
      _ ≤ _ := le_trans (le_trans (Nat.le_add_right _ 2)
        (le_trans (Nat.le_mul_of_pos_right _ (by omega))
          (Nat.le_mul_of_pos_right _ q.N_pos))) (q.b_ge.trans q.b_le)
  have dP := Nat.mul_le_mul_right q.P q.two_le
  have ab : 2*d*(a.val*q.b) ≤ 2*(d*q.P) := by
    rw [← mul_assoc _ _ q.P, P, pow_two]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ a.isLt.le)
  have t : q.taper j ≤ q.P := le_trans (Nat.sub_le ..) q.b_le
  unfold strip credit
  rw [show q.s - j.val = (q.m+q.P-j.val) + 5*q.P by rw [q.s_eq]; omega, mul_add,
    mul_left_comm d 5]
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, q.sum_weight]
  simp [Site]
  rw [mul_assoc _ _ q.b]
  omega

theorem allowed (s a) : q.Allowed (q.strip s a) where
  anti i j k h := by
    unfold strip
    rw [show q.m+q.P-j.val = q.m+q.P-k.val + (k.val-j.val) by omega, mul_add]
    split
    · subst i
      have := Nat.le_mul_of_pos_left (k.val-j.val) (q.payer_pos s)
      unfold taper; omega
    · omega
  fits j := by have := q.strip_cost s a j; omega

def bump (s : Side) (a : Fin q.b) (x i : Site d) (j : Fin q.m) :=
  q.strip s a i j + if i = x then q.taper j else 0

theorem bump_allowed (s a x) : q.Allowed (q.bump s a x) where
  anti i j k h := Nat.add_le_add ((q.allowed s a).anti i h) (by unfold taper; split <;> omega)
  fits j := by
    simp [bump, Finset.sum_add_distrib]
    have := q.strip_cost s a j; omega

theorem sum_taper : ∑ j, q.taper j ≤ q.P*q.b + q.P := by
  let f := fun j => q.b - (j - q.P)
  calc
    _ = ∑ j ∈ Finset.range q.m, f j := Fin.sum_univ_eq_sum_range _ _
    _ ≤ ∑ j ∈ Finset.range (max q.m (q.P+q.b)), f j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left ..)) (by intros; omega)
    _ = ∑ j ∈ Finset.range (q.P+q.b), f j :=
      (Finset.sum_subset (Finset.range_mono (le_max_right ..))
        (by simp [f]; intros; omega)).symm
    _ ≤ ∑ _j ∈ Finset.range (q.P+q.b), q.b := Finset.sum_le_sum fun _ _ => Nat.sub_le ..
    _ = _ := by simp [add_mul, P, pow_two]

end Setup
end OAI.AlgebraicGeometry.FunctionFieldBSD.Coding
