module
public import Mathlib.Basic.Real.Basic
public import OAI.NumberTheory.RankCircuits.Cash.Lemmas

/-!
Certificates for the `grains` tactic (arithmetic modulo separated scales).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Grains

/-- Each pair gives the next scale and its separation exponent on
the previous scale, starting at `b`. -/
def Gaps (b : ℝ) : List (ℝ × ℕ) → Prop
  | [] => True
  | (x,d)::xs => b^d ≤ x ∧ Gaps x xs

/-- Spacing starting at an explicit numeral (use a literal ≥2). -/
def Grain (b : ℕ) (xs : List (ℝ × ℕ)) : Prop := Gaps b xs

namespace Proof

def base (n : ℕ) : ℝ := n

theorem unpack (n : ℕ) (xs : List (ℝ × ℕ)) (g : Grain n xs) : Gaps (base n) xs := g

theorem b_one (n : ℕ) (h : Nat.ble 1 n = true) : 1 ≤ base n :=
  Nat.one_le_cast.mpr (Nat.le_of_ble_eq_true h)

theorem head (x y : ℝ) (r : ℕ) (ys : List (ℝ × ℕ)) (g : Gaps x ((y,r)::ys)) :
    x^r ≤ y := (Gaps.eq_2 .. ▸ g : _ ∧ _).1

theorem tail (x y : ℝ) (r : ℕ) (ys : List (ℝ × ℕ)) (g : Gaps x ((y,r)::ys)) :
    Gaps y ys := (Gaps.eq_2 .. ▸ g : _ ∧ _).2

theorem lower (x y : ℝ) (r : ℕ) (hx : 1 ≤ x) (gap : x^r ≤ y) : 1 ≤ y :=
  (one_le_pow₀ hx).trans gap

open OAI.NumberTheory.RankCircuits.Cash.Proof

local instance : Setup ℝ := ⟨inferInstance,inferInstance,inferInstance⟩

def maybe (x : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  if n == 0 then t else pre x n t

theorem maybe_eq (x : ℝ) (n : ℕ) (t : ℝ) : maybe x n t = x^n*t := by
  by_cases h : n=0
  · simp [maybe,h]
  · simp [maybe,h,pre]

def Dom (x : ℝ) (d : ℕ) (s t : ℝ) : Prop :=
  0 ≤ s ∧ x^d*s ≤ t

theorem nil (x : ℝ) : Dom x 0 eps eps :=
  ⟨zero_le_one,by simp⟩

/-- Prepend powers of one scale `y`; roll residual dominance down the scale chain.
After accounting for exponents, k spare copies of y give r*k of previous scale x. -/
theorem step (x y : ℝ) (r : ℕ) (hx : 1 ≤ x) (gap : x^r ≤ y)
    (i j d k : ℕ) (s t : ℝ) (h : Dom y d s t) (hh : j + d == k + i) :
    Dom x (r*k) (maybe y i s) (maybe y j t) := by
  have hx' : 0 ≤ x := zero_le_one.trans hx
  have hy : 0 ≤ y := zero_le_one.trans (lower x y r hx gap)
  rw [maybe_eq,maybe_eq]
  refine ⟨mul_nonneg (pow_nonneg hy _) h.1, ?_⟩
  rw [← mul_assoc]
  exact calc
    _ ≤ y^k * y^i * s := by
      rw [pow_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
           (pow_le_pow_left₀ (pow_nonneg hx' _) gap k) (pow_nonneg hy _)) h.1
    _ = y^j * (y^d * s) := by
      rw [← pow_add, ← eq_of_beq hh, pow_add, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left h.2 (pow_nonneg hy _)

theorem repay (b d k : ℕ) (s t p : ℝ) (hb : 1 ≤ base b)
    (h : Dom (base b) d s t) (hk : Nat.ble k d = true)
    (hp : AddOK (leaf ⟨0,b^k,0⟩ s) (leaf ⟨1,0,0⟩ t) p) :
    Holds .ge p := by
  unfold AddOK at hp
  subst p
  have h' := (pow_le_pow_right₀ hb (Nat.le_of_ble_eq_true hk))
  have h'' := sub_nonneg.mpr ((mul_le_mul_of_nonneg_right h' h.1).trans h.2)
  simpa [Holds,leaf,val,base,sub_eq_neg_add] using h''

theorem eps_pos : 0 < (eps : ℝ) := zero_lt_one

theorem pre_pos (x : ℝ) (n : ℕ) (u : ℝ) (h : 1 ≤ x) (hu : 0 < u) :
    0 < pre x n u := mul_pos (pow_pos (zero_lt_one.trans_le h) _) hu

theorem pos (a : Q) (u : ℝ) (h : 0 < u) (ha : Nat.ble (a.n+1) a.p = true) :
    Holds .gt (leaf a u) :=
  mul_pos (pos_ok a ha) h

-- Inverse clearing utilities

theorem invert (x d y u p : ℝ) (hx : x=d) (hy : x⁻¹ = y)
    (h : Holds .gt d) (hu : MulOK d y u)
    (hp : AddOK u (leaf ⟨0,1,0⟩ eps) p) : Holds .eq p := by
  subst d y
  unfold AddOK at hp
  subst p

  unfold MulOK at hu
  subst u
  change 0 < x at h
  simp [Holds,leaf,val,eps,mul_inv_cancel₀ h.ne']

theorem of_neg_false (p q : ℝ) (h : AddOK p q z) (hq : Holds .ge q → False) :
    Holds .gt p := by
  by_cases hp : 0 < p
  · exact hp
  · exact (hq ((le_of_eq (show 0 = p+q from h.symm)).trans
      (add_le_of_nonpos_left (le_of_not_gt hp)))).elim

theorem reduce (k : Kind) (x y z : ℝ) (hx : Holds .gt x) (hz : Holds k z)
    (m : MulOK x y z) : Holds k y := by
  unfold MulOK at m
  subst z
  change 0 < x at hx
  cases k
  · exact (mul_eq_zero.mp hz).resolve_left hx.ne'
  · exact nonneg_of_mul_nonneg_right hz hx
  · exact pos_of_mul_pos_right hz hx.le

end Proof
end OAI.NumberTheory.EllipticRank.Grains
