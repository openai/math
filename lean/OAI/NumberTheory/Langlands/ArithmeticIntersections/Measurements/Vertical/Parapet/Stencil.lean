module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Balance

/-!
Minimum of finitely many ribbon clauses.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Parapet

open Assembly Model Filter _root_.MeasureTheory

variable {p : ℕ} [Fact p.Prime] {N L : Type}

/-- Data of a mask. -/
structure Stencil where
  r : Ribbon
  d : ℝ
  n : ℕ
  head : Clause
  arm : Fin n → Clause

namespace Stencil
variable (s : Stencil)

def rack : Rack (Fin s.n) := ⟨fun _ => s.r, fun _ => s.d, s.arm⟩

/-- Minimum of head and arms at or past i (using clauses extended
to give at least the baseline d). -/
def low : Fin (s.n+1) → Plane → ℝ :=
  Fin.reverseInduction (s.head.ask s.d) (fun i f q => min (s.rack.ask i q) (f q))

/-- Threshold, with the baseline adjoined. -/
abbrev target := s.low 0

/-- Normalization, written as sum of positive changes:
* for each arm the (extended) clause minus d,
* and head clause minus target.

So integrating precisely MS sum of excesses minus target excess.
-/
def debit : ℝ := s.rack.credit s.rack.ask + changeBy s.r s.target (s.head.ask s.d)

lemma low_last : s.low (Fin.last _) = s.head.ask s.d := by simp [low]

lemma low_pred (i : Fin s.n) :
    s.low i.castSucc = fun q => min (s.rack.ask i q) (s.low i.succ q) := by
  simp [low]

lemma rate (i) : Rate (s.low i) := by
  induction i using Fin.reverseInduction with
  | last => rw [low_last]; exact s.head.rate _
  | cast i ih => rw [low_pred]; exact (s.rack.rate _).min ih

lemma low_head (i) : s.low i ≤ s.head.ask s.d := by
  induction i using Fin.reverseInduction with
  | last => rw [low_last]
  | cast i ih => rw [low_pred]; exact fun q => (min_le_right ..).trans (ih q)

lemma low_arm (i) (j : Fin s.n) (h : i.val ≤ j.val) : s.low i ≤ s.rack.ask j := by
  induction i using Fin.reverseInduction with
  | last => exact ((not_le_of_gt j.isLt) h).elim
  | cast i ih =>
    rw [low_pred]
    rcases lt_or_eq_of_le (show i.val ≤ j.val from h) with e|e
    · exact fun q => (min_le_right ..).trans (ih e q)
    · obtain rfl := Fin.ext e; exact fun _ => min_le_left ..

def claim (i : Fin s.n) (q : Plane) := max (s.rack.ask i q) (s.low i.succ q)

lemma rate_claim (i) : Rate (s.claim i) := (s.rack.rate _).max (s.rate _)

lemma claim_credit : s.rack.credit s.claim = s.debit := by
  let price (i) := changeBy s.r s.target (s.low i)
  have step (i) : changeBy (s.rack.ribbon i) (fun _ => s.rack.base i) (s.claim i)
      = changeBy s.r (fun _ => s.d) (s.rack.ask i) + (price i.succ - price i.castSucc) := by
    have k : changeBy s.r (s.rack.ask i) (s.claim i)
        = changeBy s.r (s.low i.castSucc) (s.low i.succ) := by
      unfold changeBy claim
      refine integral_congr_ae (.of_forall fun q => ?_)
      simp only [low_pred]
      rcases le_total (s.rack.ask i q) (s.low i.succ q) with h|h
      · rw [max_eq_right h,min_eq_left h]
      · rw [max_eq_left h,min_eq_right h,sub_self,sub_self]
    refine (change_cancel (r := s.r) (.const s.d) (s.rack.rate i) (s.rate_claim i)).symm.trans ?_
    rw [k,add_right_inj,eq_sub_iff_add_eq,add_comm]
    exact change_cancel (s.rate 0) (s.rate _) (s.rate _)
  simp_rw [debit,Rack.credit,step,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  have k := Fin.sum_univ_succ price
  have e : price 0 = 0 := by simp [price,target,changeBy]
  rw [Fin.sum_univ_castSucc,e,zero_add] at k
  rw [← k,add_sub_cancel_left]
  simp only [price,low_last]
  rfl

end Stencil

end Parapet

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
