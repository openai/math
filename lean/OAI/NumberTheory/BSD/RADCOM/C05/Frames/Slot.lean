module

public import OAI.NumberTheory.BSD.RADCOM.C05.Frames.Study

/-!

# Spare column slot

-/

@[expose] public section
noncomputable section

open Filter
open scoped RealInnerProductSpace Topology

namespace OAI.NumberTheory.BSD.RADCOM.Frames

open OAI.NumberTheory.BSD.RADCOM.Gauss OAI.NumberTheory.RankCircuits.Growth

universe u v w

open Room Arena.Valid
open scoped Fast

variable {κ : Bool → ℝ}

variable {A : Arena κ} {m l : ℕ}

namespace Slot

def push (s : Param l) (a b : ℝ) : Param (l+1) :=
  (Fin.snoc s.1 a, Fin.snoc s.2 b)

def lift (s : Param l) := push s 0 0

def plus (l : ℕ) : Param (l+1) := push 0 1 1

def minus (l : ℕ) : Param (l+1) := push 0 1 (-1)

def east (l : ℕ) : Param (l+1) := push 0 1 0

theorem eval_lift (w : Col m l) (z : Param m) (s) :
    eval (snoc w z) (lift s) = eval w s := by
  simp [lift, push, eval_snoc]

theorem eval_last (w : Col m l) (z : Param m) (a b) :
    eval (snoc w z) (push 0 a b) = (a • z.1, b • z.2) := by
  rw [push, eval_snoc]; simp [eval]

theorem dot_snoc (x y : Half l) (a b : ℝ) :
    dotProduct (Fin.snoc x a : Half (l+1)) (Fin.snoc y b) =
      dotProduct x y + a*b := by
  simp [dotProduct, Fin.sum_univ_castSucc]

theorem J_lift (s t : Param l) : J (lift s) (lift t) = J s t := by
  simp [J, lift, push, dot_snoc]

theorem orth (s : Param l) (a b) : Orth (lift s) (push 0 a b) := by
  simp [Orth, lift, push, dot_snoc]

theorem jp (s : Param l) : J (lift s) (plus l) = 0 := (orth s 1 1).zero
theorem jm (s : Param l) : J (lift s) (minus l) = 0 := (orth s 1 (-1)).zero

theorem spare (l : ℕ) : Spare (plus l) (minus l) (east l) := by
  constructor
  · norm_num [plus, push, J, dot_snoc]
  · norm_num [minus, push, J, dot_snoc]
  · norm_num [plus, minus, push, J, dot_snoc]
  · ext i <;>
      refine Fin.lastCases ?_ (fun j => ?_) i <;>
      norm_num [plus, minus, east, push]

/-- Two orthogonal east units (to identify trace covariance). -/
theorem east_pair : ∃ s t : Param 2, Orth s t ∧
    rad s.1 = 1 ∧ rad t.1 = 1 ∧ rad s.2 = 0 ∧ rad t.2 = 0 ∧
    J s s = 1 ∧ J t t = 1 := by
  refine ⟨lift (east 0), east 1, orth .., ?_⟩
  simp [rad, J, east, lift, push, dot_snoc]

end Slot

namespace Mask

variable (r : Mask m l)

def next : Mask m (l+1) :=
  ⟨fun w => r.f (initCol w), fun _ => r.nn _, fun _ => r.le _, by fun_prop⟩

theorem next_f (w z) : r.next.f (snoc w z) = r.f w :=
  congrArg r.f (initCol_snoc ..)

theorem next_mass : r.next.mass = r.mass := by
  rw [mass, avg_snoc r.next.f]
  simp only [next_f, avg_pull, mass]

end Mask

namespace Plan

open Slot

variable (p : Plan A m)

theorem study_lift (r : Mask m l) (i j s t) :
    p.study r.next i j (lift s) (lift t) = p.study r i j s t := by
  unfold study
  rw [avg_snoc _ (by fun_prop)]
  simp only [Mask.next_f, eval_lift, avg_pull]

theorem study_alt (r : Mask m l) (i j) :
    p.study r.next i j (plus l) (minus l) = r.mass * p.alt i j := by
  unfold study
  rw [avg_snoc _ (by fun_prop)]
  simp only [Mask.next_f, plus, minus, eval_last, neg_smul, one_smul, Prod.mk.eta, avg_pull]
  rfl

def eastDiag (i j : Bool) := avg (gauss (Param m))
  (fun z => p.H i j (z.1, 0) (z.1, 0))

def eastRow (i j : Bool) := ⟪p.row (i,false), p.row (j,false)⟫

theorem study_east (r : Mask m l) (i j) :
    p.study r.next i j (east l) (east l) = r.mass * p.eastDiag i j := by
  unfold study
  rw [avg_snoc _ (by fun_prop)]
  simp only [Mask.next_f, east, eval_last, one_smul, zero_smul, avg_pull]
  rfl

theorem study_east_pair (i j) {s t : Param l} (h : Orth s t)
    (hs : rad s.1 = 1) (ht : rad t.1 = 1) (hs' : rad s.2 = 0) (ht' : rad t.2 = 0) :
    p.study 1 i j s t = p.eastRow i j := by
  rw [p.study_orth _ _ h]
  unfold meanG sizeAt
  rw [hs, ht, hs', ht']
  rfl

theorem eastDiag_self (i) : p.eastDiag i i = (p.resize 1 0).gg i := by
  refine avg_congr fun z => ?_
  rw [H, real_inner_self_eq_norm_sq, p.toShape.c_x, inner_zero_left, sub_zero]
  change _ = ‖p.g i ((1:ℝ) • z.1, (0:ℝ) • z.2)‖ ^ 2
  rw [one_smul, zero_smul]

theorem east_gap [A.Valid] (i j) :
    p.eastRow i j - kij κ i j * ((p.eastDiag i j - p.eastRow i j)/2) =
      p.axisGram (i,false) (j,false) + A.e (p.axis (i,false)) (p.axis (j,false)) := by
  have hb :
      A.b p.h (p.axis (i,false)) (p.axis (j,false)) =
        A.e (p.axis (i,false)) (p.axis (j,false)) +
          kij κ i j * (((p.resize 1 0).gg i - ‖p.row (i,false)‖^2)/2) :=
    (p.resize 1 0).b_T i j
  rw [axisGram, hb, eastRow, kij]
  split
  · subst j
    rw [p.eastDiag_self, real_inner_self_eq_norm_sq]
    ring
  · ring

end Plan
end OAI.NumberTheory.BSD.RADCOM.Frames
