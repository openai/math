module

public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Tactic.Linarith

/-!
# Stars

A point in `Branch α` is either zero or positive distance along a ray labeled by `α`.
Use `Branch.ray a r` for `r : ℝ` nonnegative. Any two rays give an isometrically embedded
real line via `Branch.Line`. Used as factors in `Canopy`.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands

/-- Star with rays indexed by `α`. -/
inductive Branch (α : Type)
  | origin
  | point (a : α) (r : ℝ) (pos : 0 < r)

namespace Branch
variable {α : Type}

instance : Zero (Branch α) := ⟨origin⟩

@[simp] theorem origin_eq : (origin : Branch α) = 0 := rfl

/-- Point at distance `r` on a ray (negative radii replaced by zero). -/
def ray (a : α) (r : ℝ) : Branch α := if h : 0 < r then .point a r h else 0

@[simp] theorem ray_zero (a : α) : ray a 0 = 0 := dite_eq_right (lt_irrefl _)

theorem ray_pos (a : α) {r : ℝ} (h : 0 < r) : ray a r = .point a r h := dite_eq_left h

theorem ray_nonpos (a : α) {r : ℝ} (h : r ≤ 0) : ray a r = 0 := dite_eq_right (not_lt_of_ge h)

/-- Radius. -/
def radius : Branch α → ℝ
  | origin => 0
  | point _ r _ => r

@[simp] theorem radius_zero : radius (0 : Branch α) = 0 := rfl
@[simp] theorem radius_point (a : α) (r : ℝ) (h) : radius (.point a r h) = r := rfl

theorem radius_ray (a : α) {r : ℝ} (h : 0 ≤ r) : radius (ray a r) = r := by
  rcases h.eq_or_lt with rfl | hr
  · simp
  · rw [ray_pos a hr, radius_point]

theorem radius_nonneg (x : Branch α) : 0 ≤ radius x := by
  cases x with
  | origin => exact le_rfl
  | point _ _ h => exact h.le

open Classical in
instance : Dist (Branch α) where
  dist
    | origin, y => radius y
    | point _ r _, origin => r
    | point a r _, point b s _ => if a = b then |r - s| else r + s

@[simp] theorem dist_zero (x : Branch α) : dist x 0 = radius x := by cases x <;> rfl
@[simp] theorem zero_dist (x : Branch α) : dist 0 x = radius x := rfl

open Classical in
theorem dist_point (a b : α) (r s : ℝ) (hr hs) :
    dist (.point a r hr) (.point b s hs : Branch α) =
      if a = b then |r - s| else r + s := rfl

open Classical in
/-- A folding onto the real line, positive on ray `a`. -/
def fold (a : α) : Branch α → ℝ
  | origin => 0
  | point b r _ => if a = b then r else -r

@[simp] theorem fold_zero (a : α) : fold a 0 = 0 := rfl

private theorem abs_fold (a : α) (x : Branch α) : |fold a x| = radius x := by
  cases x with
  | origin => simp
  | point _ _ h => simp only [fold, radius_point]; split <;> simp [abs_of_pos h]

theorem dist_fold_le (a : α) (x y : Branch α) : dist (fold a x) (fold a y) ≤ dist x y := by
  classical
  cases x with
  | origin => simp [Real.dist_eq, abs_fold]
  | point b r hr =>
    cases y with
    | origin => rw [origin_eq, fold_zero, Real.dist_eq, sub_zero, abs_fold, dist_zero]
    | point c s hs =>
      rw [Real.dist_eq, dist_point]
      split
      · next h =>
        subst c
        simp only [fold]
        split
        · exact le_rfl
        · rw [show -r - -s = -(r-s) by linarith, abs_neg]
      · exact (abs_sub _ _).trans (by rw [abs_fold, abs_fold]; exact le_rfl)

theorem exists_fold [Nonempty α] (x y : Branch α) :
    ∃ a, dist (fold a x) (fold a y) = dist x y := by
  classical
  cases x with
  | origin => exact ⟨Classical.ofNonempty, by simp [Real.dist_eq, abs_fold]⟩
  | point a r hr =>
    use a
    cases y with
    | origin => rw [origin_eq, fold_zero, Real.dist_eq, sub_zero, abs_fold, dist_zero]
    | point b s hs =>
      rw [Real.dist_eq, dist_point]
      simp only [fold, ↓reduceIte]
      split
      · rfl
      · rw [sub_neg_eq_add, abs_of_pos (add_pos hr hs)]

instance : MetricSpace (Branch α) where
  dist_self x := by cases x <;> simp [dist_point]
  dist_comm x y := by
    cases x with
    | origin => simp
    | point a r hr =>
      cases y with
      | origin => simp
      | point b s hs =>
        by_cases h : a = b
        · subst b; simp [dist_point, abs_sub_comm]
        · simp [dist_point, h, Ne.symm h, add_comm]
  dist_triangle x y z := by
    cases isEmpty_or_nonempty α
    · have hz (w : Branch α) : w = 0 := by
        cases w with
        | origin => rfl
        | point a => exact isEmptyElim a
      rw [hz x, hz y, hz z]
      simp
    · obtain ⟨a, ha⟩ := exists_fold x z
      rw [← ha]
      exact (dist_triangle _ (fold a y) _).trans (add_le_add (dist_fold_le ..) (dist_fold_le ..))
  eq_of_dist_eq_zero {x y} h := by
    cases x <;> cases y
    · rfl
    · simp only [origin_eq, zero_dist, radius_point] at h; linarith
    · simp only [origin_eq, dist_zero, radius_point] at h; linarith
    · rw [dist_point] at h
      split at h
      · rw [abs_eq_zero, sub_eq_zero] at h
        subst_vars
        rfl
      · linarith

theorem dist_ray (a : α) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    dist (ray a r) (ray a s) = dist r s := by
  rcases hr.eq_or_lt with rfl | hr
  · simp [radius_ray a hs, Real.dist_eq, abs_of_nonneg hs]
  rcases hs.eq_or_lt with rfl | hs
  · simp [radius_ray a hr.le, abs_of_pos hr]
  simp [ray_pos a hr, ray_pos a hs, dist_point, Real.dist_eq]

theorem dist_ray_of_ne {a b : α} (h : a ≠ b) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    dist (ray a r) (ray b s) = r + s := by
  rcases hr.eq_or_lt with rfl | hr
  · simp [radius_ray b hs]
  rcases hs.eq_or_lt with rfl | hs
  · simp [radius_ray a hr.le]
  simp [ray_pos a hr, ray_pos b hs, dist_point, h]

/-- Dilation; negative multipliers send everything to zero. -/
instance : SMul ℝ (Branch α) where
  smul c
    | origin => 0
    | point a r _ => ray a (c * r)

@[simp] theorem smul_zero (c : ℝ) : c • (0 : Branch α) = 0 := rfl

theorem smul_ray (c : ℝ) (a : α) {r : ℝ} (hr : 0 ≤ r) :
    c • ray a r = ray a (c * r) := by
  rcases hr.eq_or_lt with rfl | hr
  · simp
  rw [ray_pos a hr]
  rfl

/-- A parameterized apartment in one star. -/
structure Line (α : Type) where
  pos : α
  neg : α
  ne : pos ≠ neg

namespace Line
variable (l : Line α)

instance : CoeFun (Line α) fun _ => ℝ → Branch α :=
  ⟨fun l t => if 0 ≤ t then ray l.pos t else ray l.neg (-t)⟩

theorem nonneg {t : ℝ} (h : 0 ≤ t) : l t = ray l.pos t := ite_eq_left h

@[simp] theorem zero : l 0 = 0 := by rw [l.nonneg le_rfl, ray_zero]

theorem nonpos {t : ℝ} (h : t ≤ 0) : l t = ray l.neg (-t) := by
  rcases h.eq_or_lt with rfl | ht
  · simp
  exact ite_eq_right ht.not_ge

theorem mul {c : ℝ} (hc : 0 ≤ c) (t : ℝ) : l (c * t) = c • l t := by
  rcases le_total 0 t with ht | ht
  · rw [l.nonneg (mul_nonneg hc ht), l.nonneg ht, smul_ray _ _ ht]
  · rw [l.nonpos (mul_nonpos_of_nonneg_of_nonpos hc ht), l.nonpos ht,
      smul_ray _ _ (neg_nonneg.mpr ht), mul_neg]

@[simp]
theorem dist_apply (s t : ℝ) : dist (l s) (l t) = dist s t := by
  rcases le_total 0 s with hs | hs <;> rcases le_total 0 t with ht | ht
  · rw [l.nonneg hs, l.nonneg ht, dist_ray _ hs ht]
  · rw [l.nonneg hs, l.nonpos ht, dist_ray_of_ne l.ne hs (neg_nonneg.mpr ht),
      Real.dist_eq, abs_of_nonneg (by linarith)]; rfl
  · rw [l.nonpos hs, l.nonneg ht, dist_ray_of_ne l.ne.symm (neg_nonneg.mpr hs) ht,
      Real.dist_eq, abs_of_nonpos (by linarith)]; linarith
  · rw [l.nonpos hs, l.nonpos ht, dist_ray _ (neg_nonneg.mpr hs) (neg_nonneg.mpr ht)]
    rw [Real.dist_eq, Real.dist_eq, show -s - -t = -(s-t) by linarith, abs_neg]

theorem isometry : Isometry l := Isometry.of_dist_eq l.dist_apply

end Line

theorem exists_ray [Nonempty α] (x : Branch α) : ∃ a, ray a (radius x) = x := by
  cases x with
  | origin => exact ⟨Classical.ofNonempty, ray_zero _⟩
  | point a r h => exact ⟨a, ray_pos a h⟩

instance [Nontrivial α] : Nonempty (Line α) := by
  obtain ⟨a,b,h⟩ := exists_pair_ne α
  exact ⟨⟨a,b,h⟩⟩

theorem exists_line [Nontrivial α] (x y : Branch α) :
    ∃ l : Line α, ∃ s t, l s = x ∧ l t = y := by
  obtain ⟨a, ha⟩ := exists_ray x
  obtain ⟨b, hb⟩ := exists_ray y
  by_cases h : a = b
  · subst b
    obtain ⟨c, hc⟩ := exists_ne a
    let l : Line α := ⟨a,c,hc.symm⟩
    exact ⟨l, _, _, (l.nonneg (radius_nonneg x)).trans ha, (l.nonneg (radius_nonneg y)).trans hb⟩
  let l : Line α := ⟨a,b,h⟩
  exact ⟨l, _, -radius y, (l.nonneg (radius_nonneg x)).trans ha, by
    rw [l.nonpos (neg_nonpos.mpr (radius_nonneg y)), neg_neg]
    exact hb⟩

end Branch
end OAI.Geometry.Langlands
