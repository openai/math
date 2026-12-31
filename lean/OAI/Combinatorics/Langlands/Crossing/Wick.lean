module

public import OAI.Combinatorics.Langlands.Crossing.Fermion
public import OAI.Combinatorics.Langlands.Crossing.Laurent
public import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# One step of the Wick expansion

We use the recursion at infinity. The other recursion follows by transposition.
-/

@[expose] public section

noncomputable section

namespace OAI.Combinatorics.Langlands.Crossing

open Finset Filter

/-- Move a deletion through a sum over an energy level. -/
theorem sum_shell_dn (r r' : ℤ) (d : ℕ) (F : State → ℤ)
    (h : r = 2*d+1+r') :
    ∑ a ∈ shell r, dn d a * F a =
      ∑ a ∈ shell r', up d a * F (tog d a) := by
  calc
    _ = ∑ a ∈ (shell r).filter (d ∈ ·), dn d a * F a :=
      (sum_subset (filter_subset ..) (by
        intro a ha ha'
        simp only [mem_filter, ha, true_and] at ha'
        rw [dn_zero ha', zero_mul])).symm
    _ = ∑ a ∈ (shell r').filter (d ∉ ·), up d a * F (tog d a) := by
      refine sum_nbij' (tog d) (tog d) ?_ ?_ ?_ ?_ ?_
      · simp only [mem_filter, mem_shell, mem_tog]
        rintro a ⟨ha,hd⟩
        have := wt_tog_dn hd
        exact ⟨by omega, by simpa⟩
      · simp only [mem_filter, mem_shell, mem_tog]
        rintro a ⟨ha,hd⟩
        rw [wt_tog_up hd]
        exact ⟨by omega, hd⟩
      · simp
      · simp
      · simp [up_tog]
    _ = _ := sum_subset (filter_subset ..) (by
        intro a ha ha'
        simp only [mem_filter, ha, true_and, not_not] at ha'
        rw [up_zero ha', zero_mul])

def mid (x : List ℕ) (a : State) (s : ℤ) : ℤ :=
  wt a - (2*s + x.length)

variable (f g : ℕ → ℕ → ℤ) (p : ℕ) (x y : List ℕ) (a b : State)

/-- Expansion at infinity. -/
def high : Series :=
  fun s => ∑ c ∈ shell (mid x a s), Y f g x a c * Y f g y c b

theorem high_nil (s : ℤ) : high f g [] y a b s = if s = 0 then Y f g y a b else 0 := by
  unfold high
  rw [Y]
  simp only [unitMat, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_shell]
  have h : (wt a : ℤ) = mid [] a s ↔ s = 0 := by
    simp only [mid, List.length_nil]
    omega
  simp only [h]

theorem high_zero {s} (h : mid x a s < 0) : high f g x y a b s = 0 := by
  refine sum_eq_zero ?_
  intro c hc
  have := mem_shell.mp hc
  omega

theorem wick_mode (d : ℕ) (s : ℤ) :
    (∑ c ∈ shell (mid (p::x) a s),
      pushMode (alt x.length) (f p d) (g p d) d (Y f g x) a c * Y f g y c b) =
      f p d * dn d a * high f g x y (tog d a) b (s-d) +
      alt (x.length + y.length) * g p d * dn d b * high f g x y a (tog d b) (s+d+1) +
      ∑ i : Slot y, (alt x.length * alt i.val) *
        (g p d * f (val y i) d * high f g x (cut y i) a b (s+d+1)) := by
  simp only [pushMode, add_mul, sum_add_distrib]
  rw [add_assoc]
  refine congrArg₂ (·+·) ?_ ?_
  · by_cases hd : d ∈ a
    · have em : mid (p::x) a s = mid x (tog d a) (s-d) := by
        have := wt_tog_dn hd
        simp only [mid, List.length_cons]; omega
      rw [em, high, mul_sum]
      exact sum_congr rfl (by intros; rw [mul_assoc])
    · simp [dn_zero hd]
  · let r := mid x a (s+d+1)
    have em : mid (p::x) a s = 2*d+1+r := by
      simp only [r, mid, List.length_cons]; omega
    let h := alt x.length * g p d
    calc
      _ = ∑ c ∈ shell (mid (p::x) a s),
            dn d c * (h * Y f g x a (tog d c) * Y f g y c b) :=
          sum_congr rfl (by intros; dsimp [h]; ring)
      _ = ∑ c ∈ shell r,
            h * Y f g x a c * (up d c * Y f g y (tog d c) b) := by
          rw [sum_shell_dn _ r d _ em]
          refine sum_congr rfl ?_
          intro c _
          rw [tog_tog]
          ring
      _ = _ := by
          simp_rw [high, mul_sum]
          conv => rhs; rhs; rw [sum_comm]
          rw [← sum_add_distrib]
          refine sum_congr rfl ?_
          intro c _
          rw [act_Y_apply, mul_add, mul_sum, alt_add]
          dsimp only [h]
          refine congrArg₂ (·+·) ?_ (sum_congr rfl ?_)
          · ring
          · intros; ring

theorem wick_high (s : ℤ) :
    high f g (p::x) y a b s =
      (∑ d ∈ a, f p d * dn d a * high f g x y (tog d a) b (s-d)) +
      (∑ d ∈ b, alt (x.length + y.length) * g p d * dn d b *
        high f g x y a (tog d b) (s+d+1)) +
      ∑ i : Slot y, (alt x.length * alt i.val) *
        (∑ᶠ d, g p d * f (val y i) d * high f g x (cut y i) a b (s+d+1)) := by
  let r := mid (p::x) a s
  let t := a ∪ b ∪ range r.toNat
  have ha : a ⊆ t := (subset_union_left ..).trans subset_union_left
  have hb : b ⊆ t := (subset_union_right ..).trans subset_union_left
  have ht : range r.toNat ⊆ t := subset_union_right
  calc
    _ = ∑ d ∈ t, ∑ c ∈ shell (mid (p::x) a s),
          pushMode (alt x.length) (f p d) (g p d) d (Y f g x) a c * Y f g y c b := by
      rw [high,Y,sum_comm]
      refine sum_congr rfl (fun c hc => ?_)
      have hc' : c ⊆ t := by
        intro d hd
        have hw := step_le_wt hd
        have := mem_shell.mp hc
        exact ht (mem_range.mpr (by dsimp [r]; omega))
      rw [push_expand _ _ _ _ ha hc', sum_mul]
    _ = _ := by
      simp_rw [wick_mode]
      rw [sum_add_distrib, sum_add_distrib]
      refine congrArg₂ (·+·) (congrArg₂ (·+·) ?_ ?_) ?_
      · exact (sum_subset ha (fun d _ hd => by simp [dn_zero hd])).symm
      · exact (sum_subset hb (fun d _ hd => by simp [dn_zero hd])).symm
      · rw [sum_comm]
        refine sum_congr rfl (fun i _ => ?_)
        rw [← mul_sum, finsum_eq_sum_of_support_subset _ (s := t)]
        intro d hd
        apply ht
        by_contra hno
        have hz : mid x a (s+d+1) < 0 := by
          simp only [mem_range,r,mid,List.length_cons] at hno
          unfold mid
          omega
        exact hd (by dsimp only; rw [high_zero _ _ _ _ _ _ hz, mul_zero])

/-- Pair of the two expansions. -/
def two : Duo
  | false,s => high f g x y a b s
  | true,s => rev (x.length+y.length) * high g f x y b a (-s-x.length)

theorem two_nil : two f g [] y a b = fun _ n => if n = 0 then Y f g y a b else 0 := by
  funext i n
  cases i
  · rw [two, high_nil]
  · rw [two, high_nil]
    simp only [List.length_nil, zero_add, Nat.cast_zero, sub_zero, neg_eq_zero]
    rw [swap_Y y f g]
    split
    · rw [← mul_assoc, ← pow_two, rev_sq, one_mul]
    · rw [mul_zero]

theorem two_high : ∀ᶠ n in atTop, two f g x y a b false n = 0 := by
  filter_upwards [eventually_gt_atTop (wt a : ℤ)] with n hn
  rw [two, high_zero]
  unfold mid; omega

theorem two_low : ∀ᶠ n in atBot, two f g x y a b true n = 0 := by
  filter_upwards [eventually_lt_atBot (-(wt b : ℤ)-x.length)] with n hn
  rw [two, high_zero, mul_zero]
  unfold mid; omega

/-- Convolve with the contraction. -/
def kern (q : ℕ) (u : Duo) : Duo
  | false, s => ∑ᶠ d, g p d * f q d * u false (s+d+1)
  | true, s => ∑ᶠ d, -(f p d * g q d) * u true (s-d)

theorem move_neg_one (d : ℤ) (u : Duo) (i : Bool) (s : ℤ) :
    move (-d-1) u i s = u i (s+d+1) := by
  rw [move, shift_apply]; congr 1; omega

/-- Expand one letter. -/
theorem wick :
    two f g (p::x) y a b =
      (∑ d ∈ a, (f p d * dn d a) • move d (two f g x y (tog d a) b)) +
      (∑ d ∈ b, (alt (x.length + y.length) * g p d * dn d b) •
        move (-(d:ℤ)-1) (two f g x y a (tog d b))) +
      ∑ i : Slot y, (alt x.length * alt i.val) •
        kern f g p (val y i) (two f g x (cut y i) a b) := by
  funext j s
  simp only [Pi.add_apply, sum_apply, Pi.smul_apply, smul_eq_mul, move_neg_one]
  cases j
  · exact wick_high f g p x y a b s
  simp only [kern, move, shift_apply, two]
  rw [wick_high, mul_add, mul_add, mul_sum, mul_sum, mul_sum]
  rw [List.length_cons,
    show x.length+1+y.length = x.length+y.length+1 by omega]
  have he (d : ℕ) : -s-((x.length+1:ℕ):ℤ)+d+1 = -(s-d)-x.length := by omega
  refine congrArg₂ (·+·) ?_ ?_
  · rw [add_comm, rev]
    refine congrArg₂ (·+·) (sum_congr rfl (fun d _ => ?_)) (sum_congr rfl (fun d _ => ?_))
    · rw [he]
      linear_combination
        rev (x.length+y.length) * f p d * dn d a *
          high g f x y b (tog d a) (-(s-d)-x.length) * alt_sq (x.length+y.length)
    · rw [show -s-((x.length+1:ℕ):ℤ)-d = -(s+d+1)-x.length by omega]
      ring
  · refine sum_congr rfl (fun i _ => ?_)
    rw [show x.length+y.length+1 = x.length + (cut y i).length + 2 by
          have := cut_length y i; omega, rev_two]
    rw [mul_left_comm, mul_finsum]
    congr 1
    refine finsum_congr (fun d => ?_)
    rw [he]; ring

end OAI.Combinatorics.Langlands.Crossing
