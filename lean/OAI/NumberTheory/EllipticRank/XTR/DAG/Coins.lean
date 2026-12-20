module
public import OAI.NumberTheory.EllipticRank.XTR.BaseSpec

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR
open NSA Growth ScaleSeq

@[internal] def Coins (n : ℕˢ) : NSA.Obj := ★(Fin n → Bool)
instance (n) : HFinite (Coins n) := by standardize; infer_instance
instance (n) : Nonempty (Coins n) := by standardize; infer_instance

namespace Coins
variable {n : ℕˢ}

theorem testable (hn : n ≤ iterCap) : Testable (Coins n) := by
  rw [testable_iff_card]
  have u : (hcard (Coins n) : ℝˢ) ≤ hexp n := by
    standardize
    simp
    rw [← mul_one (n:ℝ), Real.exp_nat_mul]
    gcongr
    linarith [Real.add_one_le_exp 1]
  have w : hexp n ≤ Cloud 680000000 := by
    change hexp n ≤ hexp iterCap
    have e : (n:ℝˢ) ≤ iterCap := by exact_mod_cast hn
    generalize (iterCap : ℝˢ) = p at *
    standardize with e
    exact Real.exp_le_exp.mpr e
  have : 0 ≤ (hcard (Coins n):ℝˢ) := by standardize; positivity
  trop

@[internal] def bit (s : Coins n) (t : ℕˢ) : ℤˢ :=
  ★(if h : t < n then if s ⟨t,h⟩ then 1 else 0 else 0)

@[internal] def flip (t : ℕˢ) (s : Coins n) : Coins n :=
  ★(fun i => if i.val = t then !(s i) else s i)

@[internal] def keep (t : ℕˢ) (s : Coins n) : Coins n :=
  ★(fun i => if i.val < t then s i else false)

theorem choices (s : Coins n) (t) : bit s t = 0 ∨ bit s t = 1 := by
  standardize; split; split <;> simp; simp

theorem flip_bij (t) : Function.Bijective (flip (n := n) t) :=
  Function.Involutive.bijective (by
    intro s; standardize
    funext i; by_cases h : i.val = t <;> simp [h])

theorem bit_flip (s : Coins n) {t} (k : t < n) :
    bit (flip t s) t = 1 - bit s t := by
  standardize with k
  cases h : s ⟨t,k⟩ <;> simp [k,h]

theorem keep_flip (s : Coins n) (t) :
    keep t (flip t s) = keep t s := by
  standardize
  funext i; by_cases h : i.val = t <;> simp [h]

theorem bit_keep (s : Coins n) (t) :
    bit (keep (t+1) s) t = bit s t := by
  standardize; simp

theorem keep_keep (s : Coins n) (t) :
    keep t (keep (t+1) s) = keep t s := by
  standardize
  funext i; by_cases h : i.val < t
  · simp [h,show i.val < t+1 by omega]
  · simp [h]

end Coins
end OAI.NumberTheory.RankCircuits.XTR
