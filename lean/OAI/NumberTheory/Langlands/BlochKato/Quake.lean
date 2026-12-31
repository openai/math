module

public import OAI.NumberTheory.Langlands.BlochKato.Descent.ShelfFull
import OAI.NumberTheory.Langlands.BlochKato.Envelope

/-!
# Euler price sensitivity to references on one side
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Section Fam Descent

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}

theorem Surface.quake (B : Surface G) (i : Bool) (p : B.Bad) (e : B.D) :
    B.cross (B.far (!i) p) e = logPrime p.val * B.D.deg e i := by
  rw [cross_eq,deg_far]
  cases i <;> simp [cls, wp]

variable [Fintype B.Bad] {i : Bool}

namespace Descent

def gapSum (z w : Shelf F i) := ∑ p, logPrime p.val * dist (z p) (w p)

theorem gapSum_nn (z w : Shelf F i) : 0 ≤ gapSum z w :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (logPrime_pos _).le dist_nonneg

theorem bank_split (i) (f : Bank B → ℝ) :
    ∑ j, f j = (∑ p, f (i,p)) + ∑ p, f (!i,p) := by
  rw [Fintype.sum_prod_type]
  cases i <;> simp [add_comm]

end Descent

namespace Cart.Meter

variable [Scene F] [Gates F] {C : Cart F} {ι : Type} [Fintype ι]
variable {d : ι → B.D} (x : ι → Score2 C.Ext) (z : Shelf F i) (w w' : Shelf F (!i))

local notation "D" => C.board d
local notation "X" => C.point d x (post z w)
local notation "Y" => C.point d x (post z w')

open Classical

private theorem row [DecidableEq (ι ⊕ Bank B)] (t : Tray d) {f : ℝ} {r : ι ⊕ Bank B → ℝ}
    (p : B.Bad) :
    let j : ι ⊕ Bank B := .inr (!i,p)
    (∑ k ∈ Finset.univ.erase j,
      (D j).coeff ((D).d k) * f * ((D k).coeff ((D).d j) * r k)) =
      logPrime p.val * f * (∑ k, B.D.deg ((D).d k) i * r k) := by
  intro j
  conv_rhs =>
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have kj : (D).d j = B.far (!i) p := rfl
  have dj : B.D.deg ((D).d j) i = 0 := by rw [kj,B.deg_far]; cases i <;> rfl
  rw [dj,zero_mul,zero_add,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : 0 ≤ (D).d k := by
    rcases k with h|⟨g,h⟩
    · exact (t.slot h).nonneg
    · exact B.far_nonneg g h
  rw [coeff, coeff,B.cross_comm ((D).d k),kj,B.quake]
  let u := B.D.deg ((D).d k) i
  have nn : 0 ≤ logPrime p.val * u :=
    mul_nonneg (logPrime_pos _).le (B.D.deg_nonneg h i)
  linear_combination f * (r k) * Real.sq_sqrt nn

private theorem basis :
    (∑ k, B.D.deg ((D).d k) i * max (dist (X k) 0) (dist (Y k) 0)) =
      (∑ j, B.D.deg (d j) i * dist (x j) 0) + gapSum z 0 := by
  rw [Fintype.sum_sum_type, bank_split i]
  simp [Board.d, board, point, hearth, pier, gapSum, Surface.deg_far,wp]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
private theorem shake (t : Tray d) :
    (D).shake X Y = gapSum w w' *
      ((∑ j, B.D.deg (d j) i * dist (x j) 0) + gapSum z 0) := by
  rw [Board.shake,Board.swing,Fintype.sum_sum_type,bank_split i]
  rw [Finset.sum_eq_zero (by intro _ _; simp [point]), zero_add]
  rw [Finset.sum_eq_zero (by intro _ _; simp [point]), zero_add]
  rw [gapSum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  let : DecidableEq (ι ⊕ Bank B) := fun _ _ => Classical.propDecidable _
  rw [row t (r := fun k => max (dist (X k) 0) (dist (Y k) 0)),basis]
  simp [point]
  exact Or.inl (Or.inl rfl)

variable [F.Sound] [AxisAPI] [BasicAPI] [RRAPI] [OrdinaryAPI] [Scope.RoomAPI]

/-- Quoting in the opposite orientation to the changed catalyst. -/
theorem quake (a : C.Meter) (t : Tray d)
    (r : Rich (post z w)) (r' : Rich (post z w')) :
    dist (C.price d x (post z w)) (C.price d x (post z w')) ≤
      gapSum w w' * ((∑ j, B.D.deg (d j) i * dist (x j) 0) + gapSum z 0) := by
  have eq : (D).solo X = (D).solo Y := by
    rw [Board.solo,Board.solo]
    refine Finset.sum_congr rfl fun j _ => ?_
    cases j
    · rfl
    · simp [board,pier]
  have h := (a.law t).osc (x:=X) (y:=Y) (a.ready t x r) (a.ready t x r')
  rw [eq,sub_self,sub_zero,shake _ _ _ _ t] at h
  exact h

end Cart.Meter
end OAI.NumberTheory.Langlands.BlochKato
