module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Film.Resolution
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Film.Payload
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Routing frequency bands for the token recursion

Slot counts k run from 0 to 2*slotCount*m. A band is assigned to each.
Up to slotCount we have noisy octave tags at order one (for k > 0).
After this we maintain narrower tags.

At a larger count k, for each resolution label we split k into three children
according to the proportions in that label; they must inherit frequencies in
their respective bands. We follow measurements:R with explicit constants in
the rounding (including assigning zero to very small parts).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
namespace Film
namespace Stencil

open Real (exp)

structure Zone where
  a : ℝ
  b : ℝ
  spos : 0 < a
  narrow : a < b
  ratio : b ≤ 1.85*a

namespace Zone

variable (z : Zone)

def lo (k : ℕ) : ℝ :=
  if k ≤ slotCount then start z.a k else z.a / (2*slotCount) * (k-50000)
def hi (k : ℕ) : ℝ :=
  if k ≤ slotCount then 2*start z.a k else z.b / (2*slotCount) * (k+50000)

end Zone

def root (m : ℕ) : ℕ := 2*slotCount*m

lemma root_pos {m} (hm : 0 < m) : 0 < root m := by
  unfold root slotCount
  omega

lemma Zone.target (z : Zone) {m} (hm : 0 < m) :
    z.lo (root m) ≤ m*z.a ∧ m*z.b ≤ z.hi (root m) := by
  have h : ¬root m ≤ slotCount := by unfold root slotCount; omega
  rw [lo,hi, ite_eq_right h, ite_eq_right h]
  unfold root slotCount
  push_cast
  constructor <;> linarith [z.spos, z.narrow]

/-- Score j at a count k will guarantee this tag order. -/
def weight (j : ℕ) : ℕ := (j+slotCount-1)/slotCount

@[simp] lemma weight_zero : weight 0 = 0 := by rfl

lemma weight_leaf {j} (h : j ≤ slotCount) : weight j ≤ 1 := by
  unfold weight
  unfold slotCount at *
  omega

lemma weight_root {m j} (h : root m ≤ 2*j) : m ≤ weight j := by
  unfold weight
  unfold root slotCount at *
  omega

lemma weight_three (i j k) : weight (i+j+k) ≤ weight i + weight j + weight k := by
  unfold weight slotCount; omega

/-- Properties of one child count ℓ next to its parent count k. -/
structure Bud (k : ℕ) (ε p : ℝ) (ℓ : ℕ) : Prop where
  lt : ℓ < k
  balance : (ℓ : ℝ) ≤ 0.9*k
  pos {f} : 0 < ℓ → |f-p| ≤ ε → 0 < f
  band (z : Zone) {f v} : 0 < ℓ → |f-p| ≤ ε → z.lo k < v → v < z.hi k →
    z.lo ℓ < f*v ∧ f*v < z.hi ℓ

structure Fork (k : ℕ) (ε : ℝ) (L : Label) where
  r : ℕ
  s : ℕ
  t : ℕ
  add : r+s+t = k
  first : Bud k ε L.a r
  second : Bud k ε L.b s
  third : Bud k ε L.c t


variable {k ℓ : ℕ} {ε p : ℝ}

private lemma Zone.compatible (z : Zone) (hk : slotCount < k) {f v : ℝ}
    (hf : 0 < f)
    (h₁ : 0.98*ℓ ≤ (k-50000)*f) (h₂ : (k+50000)*f ≤ 1.03*ℓ)
    (h₃ : ℓ-50000 ≤ (k-50000)*f) (h₄ : (k+50000)*f ≤ ℓ+50000)
    (hl : z.lo k < v) (hr : v < z.hi k) :
    z.lo ℓ < f*v ∧ f*v < z.hi ℓ := by
  rw [lo, ite_eq_right hk.not_ge] at hl
  rw [hi, ite_eq_right hk.not_ge] at hr
  have ha := z.spos
  have hb := ha.trans z.narrow
  have hn : 0 < slotCount := by decide
  have small : z.b / (2*slotCount) * (1.03*ℓ) ≤ 2 * start z.a ℓ := by
    unfold start slotCount
    push_cast
    linarith [mul_le_mul_of_nonneg_right z.ratio (Nat.cast_nonneg (α := ℝ) ℓ),
      mul_nonneg ha.le (Nat.cast_nonneg (α := ℝ) ℓ)]
  constructor
  · refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left hl hf)
    rw [mul_comm f, mul_assoc, lo]
    split
    · exact mul_le_mul_of_nonneg_left h₁ (by positivity)
    · exact mul_le_mul_of_nonneg_left h₃ (by positivity)
  · refine lt_of_lt_of_le (mul_lt_mul_of_pos_left hr hf) ?_
    rw [mul_comm f, mul_assoc, hi]

    split
    · exact le_trans (mul_le_mul_of_nonneg_left h₂ (by positivity)) small
    · exact mul_le_mul_of_nonneg_left h₄ (by positivity)

private lemma of_round (hk : slotCount < k) (he : (k : ℝ)*ε ≤ 1)
    (hp : p ≤ 0.85)
    (hr : 0 < ℓ → |k*p-ℓ| ≤ 3000 ∧ |k*p-ℓ|+1 ≤ 0.002*ℓ) :
    Bud k ε p ℓ := by
  have large : (100000000:ℝ) ≤ k := by exact_mod_cast hk.le
  have k0 : 0 < (k:ℝ) := by linarith
  have bound := mul_le_mul_of_nonneg_left hp k0.le
  have bal : (ℓ:ℝ) ≤ 0.9*k := by
    rcases ℓ.eq_zero_or_pos with rfl|h
    · push_cast; linarith
    · linarith [(abs_le.mp (hr h).1).1]
  have round {f} (hl : 0 < ℓ) (hf : |f-p| ≤ ε) :
      -(3001:ℝ) ≤ k*f-ℓ ∧ k*f-ℓ ≤ 3001 ∧
      0.998*ℓ ≤ k*f ∧ k*f ≤ 1.002*ℓ := by
    obtain ⟨e,s⟩ := hr hl
    obtain ⟨l,r⟩ := abs_le.mp hf
    have u := mul_le_mul_of_nonneg_left l k0.le
    have w := mul_le_mul_of_nonneg_left r k0.le
    have x := le_abs_self (k*p-ℓ)
    have y := neg_le_abs (k*p-ℓ)
    constructor
    · linarith
    constructor
    · linarith
    constructor <;> linarith
  have pos {f} (hl : 0 < ℓ) (hf : |f-p| ≤ ε) : 0 < f := by

    apply pos_of_mul_pos_right _ k0.le
    exact lt_of_lt_of_le (by positivity) (round hl hf).2.2.1
  have lt : (ℓ:ℝ) < k := by linarith
  refine ⟨by exact_mod_cast lt, bal, pos, ?_⟩
  intro z f v hl hf
  obtain ⟨h₁,h₂,h₃,h₄⟩ := round hl hf
  have hf₀ := pos hl hf
  have hf₁ : f ≤ 0.91 := (mul_le_mul_iff_right₀ k0).mp (by linarith only [bal,h₄,large])
  have mul := mul_le_mul_of_nonneg_right large hf₀.le
  apply z.compatible hk hf₀ <;> linarith only [h₁,h₂,h₃,h₄,hf₁,mul]

private lemma round_small (hk : slotCount < k) (he : (k : ℝ)*ε ≤ 1)
    (hp₀ : 0 ≤ p) (hp : p ≤ 0.85) :
    ∃ ℓ, Bud k ε p ℓ ∧ (ℓ : ℝ) ≤ k*p ∧ k*p ≤ ℓ+1000 := by
  by_cases h : (k : ℝ)*p < 1000
  · exact ⟨0, of_round hk he hp (by simp), by push_cast; positivity, by simpa using h.le⟩
  let ℓ := ⌊(k : ℝ)*p⌋₊
  have high : 1000 ≤ ℓ := Nat.le_floor (by push_cast; exact not_lt.mp h)
  have l : (ℓ:ℝ) ≤ k*p := Nat.floor_le (by positivity)
  have r : k*p < ℓ+1 := Nat.lt_floor_add_one _
  refine ⟨ℓ, of_round hk he hp (fun _ => ?_), l, by linarith⟩
  have w : (1000:ℝ) ≤ ℓ := by exact_mod_cast high
  rw [abs_of_nonneg (by linarith)]
  constructor <;> linarith

private lemma round_three (hk : slotCount < k) (he : (k : ℝ)*ε ≤ 1)
    {a b c : ℝ} (ha₀ : 0 ≤ a) (hb₀ : 0 ≤ b)
    (ha : a ≤ 0.85) (hb : b ≤ 0.85) (hc : c ≤ 0.85)
    (hs : a+b+c = 1) (hbig : 1/3 ≤ c) :
    ∃ r s t, r+s+t = k ∧ Bud k ε a r ∧ Bud k ε b s ∧ Bud k ε c t := by
  obtain ⟨r,hr,h₁,h₂⟩ := round_small hk he ha₀ ha
  obtain ⟨s,hs',h₃,h₄⟩ := round_small hk he hb₀ hb
  have large : (100000000:ℝ) ≤ k := by exact_mod_cast hk.le
  have low := mul_le_mul_of_nonneg_left hbig (Nat.cast_nonneg (α := ℝ) k)
  have eq := congrArg ((k:ℝ)*·) hs
  have le : r+s ≤ k := by
    have : (r:ℝ)+s ≤ k := by linarith
    exact_mod_cast this
  refine ⟨r,s,k-(r+s), Nat.add_sub_of_le le, hr, hs', of_round hk he hc (fun _ => ?_)⟩
  rw [Nat.cast_sub le, Nat.cast_add, abs_of_nonpos (by linarith)]
  constructor <;> linarith

lemma split (hk : slotCount < k) (he : (k : ℝ)*ε ≤ 1) (L : Label) :
    Nonempty (Fork k ε L) := by
  rcases L with ⟨a,b,c,ha₀,hb₀,hc₀,ha,hb,hc,hs⟩
  by_cases h : 1/3 ≤ c
  · obtain ⟨r,s,t,e,x,y,z⟩ := round_three hk he ha₀ hb₀ ha hb hc hs h
    exact ⟨⟨r,s,t,e,x,y,z⟩⟩
  by_cases h' : 1/3 ≤ a
  · obtain ⟨s,t,r,e,y,z,x⟩ := round_three hk he hb₀ hc₀ hb hc ha (by linarith) h'
    exact ⟨⟨r,s,t,by omega,x,y,z⟩⟩
  · obtain ⟨t,r,s,e,z,x,y⟩ := round_three hk he hc₀ ha₀ hc ha hb (by linarith) (by linarith)
    exact ⟨⟨r,s,t,by omega,x,y,z⟩⟩

end Stencil

end Film

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
