module

public import OAI.NumberTheory.Langlands.PagesProd
import OAI.NumberTheory.Langlands.PagesChain
import OAI.NumberTheory.Langlands.CAT0Sector

/-!
# Realization on a cone

Basic metric and linearity facts about `Book`. Products and orthogonality.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Book

variable {Ω Ω' ι : Type} {X : Type*} [MetricSpace X] [Zero X]
variable (B : Book Ω X) [Fintype ι]

@[simp] theorem map_zero : B 0 = 0 := by
  have h := B.pairing_point (Page.one Ω) 0 0
  simpa using h

theorem dist_sq_point (p : Page Ω ι) (x y) :
    dist (B (p.point x)) (B (p.point y)) ^ 2 = B.rate * p.dot (x - y) (x - y) := by
  rw [dist_sq_eq, ← pairing_self, ← pairing_self]
  simp only [B.pairing_point, Page.dot_sub_left, Page.dot_sub_right]
  rw [p.dot_comm y x]
  ring

section
variable [Finite Ω] [Nonempty Ω]

theorem dist_zero_sq (z) : dist (B z) 0 ^ 2 = B.rate * z.energy := by
  obtain ⟨ι, _, p, x, rfl⟩ := z.exists_page
  rw [← pairing_self, B.pairing_point, Page.energy_point]

theorem pairing_read (p : Page Ω ι) (s t) :
    pairing (B (p.read s).point) (B (p.read t).point) =
      B.rate * (p.part (s ∩ t)).mass := by
  rw [← Page.point_indicator, ← Page.point_indicator, B.pairing_point, Page.dot_indicator]

theorem pairing_of_le {r s : Reading Ω} (h : r ≤ s) :
    pairing (B r.point) (B s.point) = B.rate * r.part.mass := by
  obtain ⟨ι, _, p, s, t, hst, rfl, rfl⟩ := Reading.exists_page_pair h
  rw [B.pairing_read, Set.inter_eq_self_of_subset_left hst, Page.part_read]

theorem dist_sq_of_le {r s : Reading Ω} (h : r ≤ s) :
    dist (B r.point) (B s.point) ^ 2 = B.rate * (s.part.mass - r.part.mass) := by
  rw [dist_sq_eq, dist_zero_sq, dist_zero_sq, Reading.energy_point, Reading.energy_point,
    B.pairing_of_le h]
  ring

end

variable [CAT0Cone X]

private theorem map_point_sector (p : Page Ω ι) (x y) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    B (p.point (a • x + b • y)) = sector (B (p.point x)) (B (p.point y)) a b := by
  apply eq_sector ha hb
  all_goals
    simp only [B.pairing_point, Page.dot_add_left, Page.dot_add_right, Page.dot_smul_left,
      Page.dot_smul_right, p.dot_comm y x]
    exact le_of_eq (by ring)

theorem map_point_add (p : Page Ω ι) (x y) :
    B (p.point (x + y)) = coneAdd (B (p.point x)) (B (p.point y)) := by
  simpa [sector] using B.map_point_sector p x y zero_le_one zero_le_one

theorem map_point_smul (p : Page Ω ι) (x) {a : ℝ} (ha : 0 ≤ a) :
    B (p.point (a • x)) = dilate a (B (p.point x)) := by
  simpa [sector] using B.map_point_sector p x x ha (le_refl 0)

theorem map_scale (z) {a : ℝ} (ha : 0 ≤ a) :
    B (z.scale a) = dilate a (B z) := by
  obtain ⟨ι, _, p, x, rfl⟩ := z.exists_page
  rw [← Page.point_smul _ _ ha, B.map_point_smul _ _ ha]

theorem map_shift (z : BookPoint Ω) (a : ℝ) :
    B (z.shift a) = coneAdd (B z) (B (BookPoint.const a)) := by
  obtain ⟨ι, _, p, x, rfl⟩ := z.exists_page
  rw [← Page.point_shift, ← p.point_const]
  exact B.map_point_add ..

theorem pairing_shift (z : BookPoint Ω) (a) (w) :
    pairing (B (z.shift a)) (B w) =
      pairing (B z) (B w) + pairing (B (BookPoint.const a)) (B w) := by
  apply le_antisymm
  · have hz : coneAdd (B (z.shift a)) (B (BookPoint.const (-a))) = B z := by
      rw [← map_shift]
      congr 1
      ext t
      simp
    have hw : pairing (B (BookPoint.const (-a))) (B w) =
        -pairing (B (BookPoint.const a)) (B w) := by
      obtain ⟨ι, _, p, x, rfl⟩ := w.exists_page
      rw [← p.point_const, ← p.point_const, pairing_point, pairing_point, ← mul_neg,
          ← Page.dot_neg_left]
      rfl
    have := pairing_coneAdd_ge (B (z.shift a)) (B (BookPoint.const (-a))) (B w)
    rw [hz, hw] at this
    exact sub_le_iff_le_add.mp this
  · rw [map_shift]
    exact pairing_coneAdd_ge ..

theorem dist_shift (z w : BookPoint Ω) (a) :
    dist (B (z.shift a)) (B (w.shift a)) = dist (B z) (B w) := by
  have h (z w : BookPoint Ω) (a) :
      dist (B (z.shift a)) (B (w.shift a)) ≤ dist (B z) (B w) := by
    rw [map_shift, map_shift]
    refine (dist_coneAdd_le ..).trans ?_
    simp
  apply le_antisymm (h ..)
  have hz (v : BookPoint Ω) : (v.shift a).shift (-a) = v := by ext; simp
  simpa only [hz] using h (z.shift a) (w.shift a) (-a)

theorem dist_negPoint [Finite Ω] (r s : Reading Ω) :
    dist (B r.negPoint) (B s.negPoint) = dist (B r.point) (B s.point) :=
  B.dist_shift ..

variable (C : Book (Ω × Ω') X)

section
omit [CAT0Cone X]

private theorem left_point {κ : Type} [Fintype κ]
    (p : Page Ω ι) (q : Page Ω' κ) (x) :
    C.left (p.point x) = C ((p.prod q).point (Sum.elim x 0)) := by
  rw [left_apply, Page.point_prod, Page.point_zero]

private theorem right_point {κ : Type} [Fintype κ]
    (p : Page Ω ι) (q : Page Ω' κ) (y) :
    C.right (q.point y) = C ((p.prod q).point (Sum.elim 0 y)) := by
  rw [right_apply, Page.point_prod, Page.point_zero]

theorem pairing_left_right (z w) : pairing (C.left z) (C.right w) = 0 := by
  obtain ⟨ι, _, p, x, rfl⟩ := z.exists_page
  obtain ⟨κ, _, q, y, rfl⟩ := w.exists_page
  rw [C.left_point p q, C.right_point p q, C.pairing_point, Page.dot_prod]
  simp

theorem pairing_right_left (w z) : pairing (C.right w) (C.left z) = 0 :=
  (pairing_comm ..).trans (C.pairing_left_right ..)

end

theorem map_prod (z w) : C (z.prod w) = coneAdd (C.left z) (C.right w) := by
  obtain ⟨ι, _, p, x, rfl⟩ := z.exists_page
  obtain ⟨κ, _, q, y, rfl⟩ := w.exists_page
  rw [← Page.point_prod, C.left_point p q, C.right_point p q, ← C.map_point_add]
  congr 2
  ext (i|i) <;> simp

theorem pairing_prod_left (z w z') :
    pairing (C (z.prod w)) (C.left z') = pairing (C.left z) (C.left z') := by
  apply le_antisymm
  · obtain ⟨ι, _, p, x, rfl⟩ := z.exists_page
    obtain ⟨κ, _, q, y, rfl⟩ := w.exists_page
    have := pairing_coneAdd_ge (C ((p.point x).prod (q.point y))) (C.right (q.point (-y))) (C.left z')
    rw [C.pairing_right_left, add_zero] at this
    refine this.trans_eq ?_
    rw [← Page.point_prod, C.right_point p q, C.left_point p q, ← C.map_point_add]
    congr 3
    ext (i|i) <;> simp
  · rw [map_prod]
    apply le_trans _ (pairing_coneAdd_ge ..)
    simp [pairing_right_left]

theorem pairing_prod_right (z : BookPoint Ω) (w w') :
    pairing (C (z.prod w)) (C.right w') = pairing (C.right w) (C.right w') := by
  have h := (C.relabel (Equiv.prodComm Ω Ω')).pairing_prod_left w z w'
  have sw (a : BookPoint Ω) (b : BookPoint Ω') :
      (b.prod a).comap (Equiv.prodComm Ω Ω') = a.prod b := by
    ext
    simp [BookPoint.cut_comap, and_comm]
  simpa only [left_apply, relabel_apply, sw, right_apply] using h

/-- The left-factor book has distances bounded by those of product points;
in particular one can freeze any right-factor point, not only zero. -/
theorem dist_left_le (z w z' w') :
    dist (C.left z) (C.left z') ≤ dist (C (z.prod w)) (C (z'.prod w')) := by
  rcases dist_nonneg (x := C.left z) (y := C.left z') |>.eq_or_lt with h|h
  · rw [← h]; exact dist_nonneg
  apply le_of_mul_le_mul_right _ h
  refine le_trans ?_ (pairing_quadrilateral ..)
  simp only [pairing_prod_left, pairing_self]
  rw [← sq, dist_sq_eq, pairing_comm (C.left z') (C.left z)]
  exact (le_of_eq (by ring)).trans (le_abs_self _)

end OAI.NumberTheory.Langlands.Book
