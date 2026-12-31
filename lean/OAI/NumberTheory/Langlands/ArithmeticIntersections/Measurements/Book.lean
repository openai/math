module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Plane

/-! Sites in a book: a star for horizontal placement and the real line for vertical. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

inductive RayStar (N : Type*)
  | center
  | tip (i : N) (r : ℝ) (hr : 0 < r)

namespace RayStar
variable {N : Type*}

instance : Zero (RayStar N) := ⟨center⟩

def radius : RayStar N → ℝ
  | center => 0
  | tip _ r _ => r

/-- Outgoing ray (clamped to the center for nonpositive radius). -/
def ray (i : N) (r : ℝ) : RayStar N := if h : 0 < r then tip i r h else 0

open Classical in
def d : RayStar N → RayStar N → ℝ
  | center, y => y.radius
  | x, center => x.radius
  | tip i r _, tip j s _ => if i = j then |r - s| else r + s

open Classical in
/-- Signed radius on the chosen ray (positive on that ray). -/
def height (i : N) : RayStar N → ℝ
  | center => 0
  | tip j r _ => if i = j then r else -r

instance : Dist (RayStar N) := ⟨d⟩

@[simp] theorem dist_tip_self (i : N) (r s : ℝ) {hr hs} :
    dist (tip i r hr) (tip i s hs) = |r-s| := by
  change d _ _ = _
  simp [d]

theorem dist_tip_ne {i j : N} (h : i ≠ j) (r s : ℝ) {hr hs} :
    dist (tip i r hr) (tip j s hs) = r+s := by
  change d _ _ = _
  simp [d, h]


@[simp] theorem dist_zero (x : RayStar N) : dist x 0 = x.radius := by cases x <;> rfl
@[simp] theorem zero_dist (x : RayStar N) : dist 0 x = x.radius := rfl

lemma abs_height_sub_le (i : N) (x y : RayStar N) :
    |height i x - height i y| ≤ dist x y := by
  change _ ≤ d _ _
  cases x <;> cases y
  · simp [height, d, radius]
  · rename_i h
    simp only [height, d, radius]
    split <;> simp [abs_of_pos h]
  · rename_i h
    simp only [height, d, radius]
    split <;> simp [abs_of_pos h]
  · rename_i j t ht k u hu
    by_cases he : j = k
    · subst k
      simp only [d, ite_true, height]
      split
      · exact le_rfl
      · rw [neg_sub_neg, abs_sub_comm u t]
    · simp only [d, ite_eq_right he, height]
      exact le_trans (abs_sub _ _) (by split_ifs <;> simp [abs_of_pos ht, abs_of_pos hu])

lemma exists_exact (x y : RayStar N) (h : x ≠ y) :
    ∃ i, dist x y = |height i x - height i y| := by
  cases x <;> cases y
  · contradiction
  · rename_i j r hr; refine ⟨j, ?_⟩; change d _ _ = _
    simp [d, radius, height, abs_of_pos hr]
  · rename_i j r hr; refine ⟨j, ?_⟩; change d _ _ = _
    simp [d, radius, height, abs_of_pos hr]
  · rename_i i t ht j u hu
    refine ⟨i, ?_⟩
    change d _ _ = _
    simp only [d, height, ite_true]
    split
    · rfl
    · simp [abs_of_pos (add_pos ht hu)]

lemma dd_self (x : RayStar N) : dist x x = 0 := by
  cases x
  · rfl
  · simp

lemma dd_nonneg (x y : RayStar N) : 0 ≤ dist x y := by
  by_cases h : x = y
  · rw [h, dd_self]
  obtain ⟨i, hi⟩ := exists_exact x y h
  exact hi.symm ▸ abs_nonneg _

instance : MetricSpace (RayStar N) where
  dist_self := dd_self
  dist_comm x y := by
    change d _ _ = d _ _
    cases x <;> cases y
    · rfl
    · rfl
    · rfl
    · simp only [d]
      rw [eq_comm (a := (_ : N)), abs_sub_comm, add_comm]
  dist_triangle x y z := by
    by_cases h : x = z
    · rw [h, dd_self]
      exact add_nonneg (dd_nonneg _ _) (dd_nonneg _ _)
    obtain ⟨i, hi⟩ := exists_exact x z h
    rw [hi]
    exact (abs_sub_le _ _ _).trans (add_le_add (abs_height_sub_le i x y) (abs_height_sub_le i y z))
  eq_of_dist_eq_zero {x y} h := by
    change d _ _ = 0 at h
    cases x <;> cases y
    · rfl
    · rename_i hp; exact (hp.ne' h).elim
    · rename_i hp; exact (hp.ne' h).elim
    · rename_i i t ht j u hu
      simp only [d] at h
      split at h
      · cases sub_eq_zero.mp (abs_eq_zero.mp h)
        subst j; rfl
      · exact ((add_pos ht hu).ne' h).elim


end RayStar

/-- Book sites. First component horizontal.
Default metric on this type is NOT the book's Euclidean product metric;
use `Book.distE` instead. -/
abbrev Book (N : Type*) := RayStar N × ℝ

def Book.distE {N : Type*} (x y : Book N) : ℝ :=
  Real.sqrt (dist x.1 y.1 ^ 2 + (x.2-y.2)^2)

/-- Oriented apartment. -/
@[ext]
structure Apt (N : Type*) where
  neg : N
  pos : N
  ne : neg ≠ pos

namespace Apt
variable {N : Type*}

/-- Identification of the horizontal line with the two rays. -/
def star (a : Apt N) (x : ℝ) :=
  if x < 0 then RayStar.ray a.neg (-x) else RayStar.ray a.pos x

/-- Identification of the plane with an apartment in the book. -/
def site (a : Apt N) (x : Plane) : Book N := (a.star x.re, x.im)

@[simp] theorem star_zero (a : Apt N) : a.star 0 = 0 := by simp [star, RayStar.ray]

@[simp] theorem site_zero (a : Apt N) : a.site 0 = 0 := by simp [site]

end Apt
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
