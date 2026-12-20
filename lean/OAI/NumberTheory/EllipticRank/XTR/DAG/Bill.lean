module
public import OAI.NumberTheory.RankCircuits.Tally.NSA
public import OAI.NumberTheory.EllipticRank.XTR.DAG.Tight
public import OAI.NumberTheory.EllipticRank.XTR.DAG.Step

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical

open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096
variable {G H D : Scale} {κ : HX.Sig G} {C : HX G κ} {κ₂ : HX.Sig H} {E : HX H κ₂}
variable {V : E.Obj} {O : C.Obj} (v : Vertical D V O)

open Tally

private theorem delta {I : NSA.Obj} [H.Small I] (i : I) (x : H.R)
    [DecidableEq I] : Scale.sum (fun j => if j = i then x else 0) = x := by
  have h := H.small_hFinite I
  have e := Scale.sum_approx (f := fun j => if j = i then x else 0)
    (g := fun j => if j = i then x.val else 0) (by legal)
    (fun j => by split <;> rtrop)
  have l : hsum (fun j => if j = i then x.val else 0) = x.val := by
    generalize x.val = a
    -- decidable instance
    standardize with h
    classical
    let := Fintype.ofFinite I
    simp
  rtrop only [e,l]

variable {N : ℤˢ} (cap : FitsZ G N)

/-- Total toll through level i in 1..N. -/
def bill (x : ℤˢ → V.Sector) (i : ℤˢ) : H.R :=
  letI := (cap.mono v.fine).seg
  Scale.sum fun j : ZSeg 0 N =>
    if 0 < ZSeg.val j ∧ ZSeg.val j ≤ i then v.toll (x (ZSeg.val j)) else 0

@[legal] theorem legal_bill : Legal (@bill G H D κ C κ₂ E V O v) := by unfold bill; legal

variable {x : ℤˢ → V.Sector} (lx : Legal x)
include lx

theorem bill_zero : v.bill cap x 0 = 0 := by
  have := (cap.mono v.fine).seg
  unfold bill; focus_sum; intro j; exact ite_eq_right (fun h => not_lt_of_ge h.2 h.1)

theorem bill_nonneg (i) : 0 ≤ v.bill cap x i := by
  have := (cap.mono v.fine).seg
  unfold bill; focus_sum; intro; split; exact v.toll_nonneg _; exact le_rfl

theorem bill_mono : Monotone (v.bill cap x) := by
  have := (cap.mono v.fine).seg
  intro i j hij; unfold bill; focus_sum; intro k
  split
  · next h => rw [ite_eq_left ⟨h.1,h.2.trans hij⟩]
  · split; exact v.toll_nonneg _; exact le_rfl

theorem bill_step {i} (hi : 0 ≤ i) (ni : i < N) :
    v.bill cap x (i+1) = v.bill cap x i + v.toll (x (i+1)) := by
  classical
  have := (cap.mono v.fine).seg
  have e : 0 < i+1 := add_pos_of_nonneg_of_pos hi zero_lt_one
  let j := ZSeg.mk (i+1) e.le (show i+1 ≤ N by standardize with ni; omega)
  have ej : ZSeg.val j = i+1 := by simp [j]
  rw [← delta j (v.toll _)]
  unfold bill; focus_sum; intro k
  by_cases h : k = j
  · subst k; simp [ej,e,not_le.mpr (show i < i+1 by linarith)]
  · have nz := ZSeg.val_injective.ne h
    rw [ej] at nz
    have : ZSeg.val k ≤ i+1 ↔ ZSeg.val k ≤ i := by standardize with nz; omega
    simp [h,this]

end OAI.NumberTheory.RankCircuits.XTR.Vertical
