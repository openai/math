module

public import OAI.NumberTheory.BSD.C05.Energy.Grad.Matrix
public import OAI.NumberTheory.BSD.C05.Energy.Grad.Refinement
public import Mathlib.Data.Sigma.Order

/-!
# Refining a grading

Refine constructively (`subdivide`); trim as a refinement.
On any refinement: degree monotonicity on transporting cuts; covariance
monotonicity of the means (`squareMean_le`). Scalar and matrix degrees.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

namespace OAI.NumberTheory.BSD

variable {L : Type*} [RankLat L]

namespace Grading

variable (g : Grading L)

/-- Trimming gives a refinement even though trivial steps disappear. -/
def refineTrim : Refinement g g.trim where
  parent i := i.val
  mono _ _ h := h
  lo_le _ := le_rfl
  hi_le _ := le_rfl
  tele f := g.sum_trim (fun i => f i (g.hi i) - f i (g.lo i))
     (by intro i hi; rw [hi, sub_self])

/-! ## Lexicographic subdivision -/

variable (s : ∀ i, Grading (g.Cell i))

lemma subdivide_tele (f : g.I → L → ℝ) :
    ∑ p : Σₗ i, (s i).I,
      (f p.1 ((s p.1).hi p.2) - f p.1 ((s p.1).lo p.2)) =
      ∑ i, (f i (g.hi i) - f i (g.lo i)) := by
  rw [← Equiv.sum_comp toLex, Fintype.sum_sigma]
  exact Finset.sum_congr rfl (fun i _ => (s i).tele (fun x => f i x))

/-- Grading by individual subdivisions. -/
def subdivide : Grading L where
  I := Σₗ i, (s i).I
  lo p := (s p.1).lo p.2
  hi p := (s p.1).hi p.2
  le p := (s p.1).le p.2
  before h := by
    cases h with
    | @left i j a b h =>
      exact ((s i).hi a).prop.2.trans ((g.before h).trans ((s j).lo b).prop.1)
    | @right i a b h =>
      exact (s i).before h
  tele f := (g.subdivide_tele s (fun _ => f)).trans (g.tele f)

lemma sum_subdivide {A : Type*} [AddCommMonoid A] (f : (g.subdivide s).I → A) :
    ∑ p, f p = ∑ i, ∑ a, f ⟨i, a⟩ := by
  let e : (Σ i, (s i).I) ≃ (g.subdivide s).I := toLex
  exact (e.sum_comp f).symm.trans (Fintype.sum_sigma (fun x => f (e x)))

def refineSubdivide : Refinement g (g.subdivide s) where
  parent p := p.1
  mono _ _ h := by
    cases h with
    | left _ _ h => exact h.le
    | right _ _ _ => exact le_rfl
  lo_le _ := ((s _).lo _).prop.1
  hi_le _ := ((s _).hi _).prop.2
  tele := g.subdivide_tele s

lemma positive_subdivide (h : ∀ i, (s i).Positive) : (g.subdivide s).Positive :=
  fun p => (h p.1 p.2)

lemma total_subdivide (p : (g.subdivide s).I) :
    total ((g.subdivide s).Cell p) = total ((s p.1).Cell p.2) := by
  change len ((s p.1).hi p.2 : L) - len ((s p.1).lo p.2 : L) =
    len ((s p.1).hi p.2) - len ((s p.1).lo p.2)
  rw [len_Icc, len_Icc]
  ring

end Grading

variable {g h : Grading L} (r : g.Refinement h)

namespace Degree

variable (D : Degree L)

/-! ## Transport of cuts -/

lemma reg_refine {hg : D.GradingRegular g} (hh : D.GradingRegular h)
    {x : g.Gr} (hx : (D.graded hg).reg x) :
    (D.graded hh).reg (r.grade x) :=
  fun j => D.reg_sup (hh j).1 (D.reg_inf (hh j).2 (hx _))

private lemma d_graded_refine_sum {hg : D.GradingRegular g} {x : g.Gr}
    (hx : (D.graded hg).reg x) :
    (D.graded hg).d x = ∑ j,
      (D.d (h.hi j ⊓ (x (r.parent j) : L)) - D.d (h.lo j ⊓ (x (r.parent j) : L))) := by
  rw [d_graded D hx, r.tele (fun i y => D.d (y ⊓ (x i : L)))]
  exact Finset.sum_congr rfl fun i _ => by
    rw [inf_eq_right.mpr (x i).prop.2, inf_eq_left.mpr (x i).prop.1]

lemma d_le_refine {hg : D.GradingRegular g} (hh : D.GradingRegular h)
    {x : g.Gr} (hx : (D.graded hg).reg x) :
    (D.graded hg).d x ≤ (D.graded hh).d (r.grade x) := by
  rw [d_graded_refine_sum r D hx, d_graded D (D.reg_refine r hh hx)]
  apply Finset.sum_le_sum
  intro j _
  rw [r.grade_apply]
  have hs := D.supermod (hh j).1 (D.reg_inf (hh j).2 (hx (r.parent j)))
  rw [← inf_assoc, inf_eq_left.mpr (h.le j)] at hs
  linarith only [hs]

lemma d_refine {hg : D.GradingRegular g} {hh : D.GradingRegular h}
    {x : g.Gr} (hx : (D.graded hg).reg x) (ha : r.Aligned x) :
    (D.graded hh).d (r.grade x) = (D.graded hg).d x := by
  rw [d_graded_refine_sum r D hx, d_graded D (D.reg_refine r hh hx)]
  apply Finset.sum_congr rfl
  intro j _
  rw [r.grade_apply]
  rcases ha j with hk|hk
  · rw [inf_eq_right.mpr (hk.trans (h.le j)), inf_eq_right.mpr hk,
      sup_eq_left.mpr hk, sub_self, sub_self]
  · rw [sup_eq_right.mpr (le_inf (h.le j) hk), inf_eq_left.mpr hk]

lemma GradingRegular.trim {D : Degree L} (hg : D.GradingRegular g) :
    D.GradingRegular g.trim :=
  fun i => hg i.1

variable {s : ∀ i, Grading (g.Cell i)}

lemma GradingRegular.subdivide {D : Degree L} (hg : D.GradingRegular g)
    (hs : ∀ i, (D.cell hg i).GradingRegular (s i)) :
    D.GradingRegular (g.subdivide s) :=
  fun p => hs p.1 p.2

lemma cellMean_subdivide {hg : D.GradingRegular g}
    (hs : ∀ i, (D.cell hg i).GradingRegular (s i)) (p : (g.subdivide s).I) :
    D.cellMean (g.subdivide s) p = (D.cell hg p.1).cellMean (s p.1) p.2 := by
  unfold cellMean
  rw [g.total_subdivide, d_cell D (hs p.1 p.2).1, d_cell D (hs p.1 p.2).2,
    sub_sub_sub_cancel_right]
  rfl

lemma sum_cellMean_up (b : g.I → ℝ) :
    ∑ j, total (h.Cell j) * D.cellMean h j * r.up b j =
      ∑ i, total (g.Cell i) * D.cellMean g i * b i := by
  have hm (k : Grading L) (i : k.I) :
      total (k.Cell i) * D.cellMean k i = D.d (k.hi i) - D.d (k.lo i) :=
    (mul_comm ..).trans (cellMean_mul_total ..)
  simp only [hm, Grading.Refinement.up, sub_mul]
  exact r.tele (fun i y => D.d y * b i)

end Degree

/-! ## Scores under refinement

The relation of having prescribed coarser means, by testing against
arbitrary coarser scores.
-/

namespace Grading.Refinement

def Projects (a : h.I → ℝ) (b : g.I → ℝ) : Prop :=
  ∀ c : g.I → ℝ,
    ∑ j, total (h.Cell j) * a j * r.up c j = ∑ i, total (g.Cell i) * b i * c i

lemma projects_up (b : g.I → ℝ) : r.Projects (r.up b) b := by
  intro c
  simpa only [up, mul_assoc] using r.sum_up (fun i => b i * c i)

variable {r} {a a' : h.I → ℝ} {b b' : g.I → ℝ}

lemma Projects.diff (ha : r.Projects a b) (ha' : r.Projects a' b') :
    (∑ j, total (h.Cell j) * a j * a' j) - (∑ i, total (g.Cell i) * b i * b' i) =
    ∑ j, total (h.Cell j) * (a j - r.up b j) * (a' j - r.up b' j) := by
  have hcross : ∑ j, total (h.Cell j) * r.up b j * a' j =
      ∑ i, total (g.Cell i) * b i * b' i := by
    simpa only [mul_right_comm] using ha' b
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, ha b', hcross, r.projects_up b b']
  ring

lemma Projects.sq_diff (ha : r.Projects a b) :
    (∑ j, total (h.Cell j) * a j ^ 2) - (∑ i, total (g.Cell i) * b i ^ 2) =
    ∑ j, total (h.Cell j) * (a j - r.up b j)^2 := by
  simpa only [sq, mul_assoc] using ha.diff ha

lemma Projects.sq_le (ha : r.Projects a b) :
    ∑ i, total (g.Cell i) * b i ^ 2 ≤ ∑ j, total (h.Cell j) * a j ^ 2 := by
  rw [← sub_nonneg, ha.sq_diff]
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (len_nonneg _) (sq_nonneg _)

end Grading.Refinement

namespace Paints.MatrixDegree

open Paint
variable {P : Paint} (D : MatrixDegree P L)

lemma reg_refine {hg : D.GradingRegular g} (hh : D.GradingRegular h)
    {x : g.Gr} (hx : (D.graded hg).reg x) :
    (D.graded hh).reg (r.grade x) :=
  fun j => D.reg_sup (hh j).1 (D.reg_inf (hh j).2 (hx _))

lemma d_le_refine {hg : D.GradingRegular g} (hh : D.GradingRegular h)
    {x : g.Gr} (hx : (D.graded hg).reg x) :
    (D.graded hg).d x ≤ (D.graded hh).d (r.grade x) := by
  apply P.le_iff_probe.mpr
  intro i y
  have hX := P.probe_nonneg i y
  rw [← d_view _ hX, ← d_view _ hX, view_graded _ hX, view_graded _ hX]
  exact Degree.d_le_refine r (D.view _) hh hx

lemma d_refine {hg : D.GradingRegular g} {hh : D.GradingRegular h}
    {x : g.Gr} (hx : (D.graded hg).reg x) (ha : r.Aligned x) :
    (D.graded hh).d (r.grade x) = (D.graded hg).d x := by
  apply P.eq_of_probe
  intro i y
  have hX := P.probe_nonneg i y
  rw [← d_view _ hX, ← d_view _ hX, view_graded _ hX, view_graded _ hX]
  exact Degree.d_refine r _ hx ha

lemma GradingRegular.trim {D : MatrixDegree P L} (hg : D.GradingRegular g) :
    D.GradingRegular g.trim :=
  fun i => hg i.1

variable {s : ∀ i, Grading (g.Cell i)}

lemma GradingRegular.subdivide {D : MatrixDegree P L} (hg : D.GradingRegular g)
    (hs : ∀ i, (D.cell hg i).GradingRegular (s i)) :
    D.GradingRegular (g.subdivide s) :=
  fun p => hs p.1 p.2

lemma cellMean_subdivide {hg : D.GradingRegular g}
    (hs : ∀ i, (D.cell hg i).GradingRegular (s i)) (p : (g.subdivide s).I) :
    D.cellMean (g.subdivide s) p = (D.cell hg p.1).cellMean (s p.1) p.2 := by
  unfold cellMean
  rw [g.total_subdivide, d_cell D (hs p.1 p.2).1, d_cell D (hs p.1 p.2).2,
    sub_sub_sub_cancel_right]
  rfl

lemma projects_cellMean (X : P.Swatch) :
    r.Projects (fun j => X ⬝ₘ D.cellMean h j) (fun i => X ⬝ₘ D.cellMean g i) := by
  intro b
  have hm (k : Grading L) (i : k.I) :
      total (k.Cell i) * (X ⬝ₘ D.cellMean k i) =
        X ⬝ₘ D.d (k.hi i) - X ⬝ₘ D.d (k.lo i) := by
    rw [← dot_smul_right, total_smul_cellMean, dot_sub_right]
  simp only [hm, Grading.Refinement.up, sub_mul]
  exact r.tele (fun i y => (X ⬝ₘ D.d y) * b i)

lemma cellCov_diff (X Y : P.Swatch) :
    D.cellCov h X Y - D.cellCov g X Y =
    ∑ j, total (h.Cell j) *
      (X ⬝ₘ D.cellMean h j - X ⬝ₘ D.cellMean g (r.parent j)) *
      (Y ⬝ₘ D.cellMean h j - Y ⬝ₘ D.cellMean g (r.parent j)) :=
  (D.projects_cellMean r X).diff (D.projects_cellMean r Y)

lemma squareMean_diff (X : P.Swatch) :
    D.squareMean h X - D.squareMean g X =
    ∑ j, total (h.Cell j) *
      (X ⬝ₘ D.cellMean h j - X ⬝ₘ D.cellMean g (r.parent j))^2 :=
  (D.projects_cellMean r X).sq_diff

include r in
lemma squareMean_le (X : P.Swatch) :
    D.squareMean g X ≤ D.squareMean h X :=
  (D.projects_cellMean r X).sq_le

lemma squareMean_trim (g : Grading L) (X : P.Swatch) :
    D.squareMean g.trim X = D.squareMean g X := by
  rw [← sub_eq_zero, D.squareMean_diff g.refineTrim]
  exact Finset.sum_eq_zero fun j _ => by
    have ht : D.cellMean g.trim j = D.cellMean g (g.refineTrim.parent j) := rfl
    rw [ht, sub_self, sq, mul_zero, mul_zero]

end Paints.MatrixDegree

end OAI.NumberTheory.BSD
