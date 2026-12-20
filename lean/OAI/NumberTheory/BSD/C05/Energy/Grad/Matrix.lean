module

public import OAI.NumberTheory.BSD.C05.Energy.Grad.Degree
public import OAI.NumberTheory.BSD.C05.Energy.MatrixDegree
import Mathlib.Tactic.NoncommRing

/-!
# Grading matrix degrees

Products, intervals, shifts, means, centering, grading, their scalar views.
Parallel to the scalar API in `Degree`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

namespace OAI.NumberTheory.BSD.Paints.MatrixDegree

open Paint
variable {P : Paint} {X : P.Swatch}

/-! ## Products -/
section Pi

variable {ι : Type*} [Fintype ι] {M : ι → Type*} [∀ i, RankLat (M i)]
variable (D : ∀ i, MatrixDegree P (M i))

/-- Product system with sum length and sum degree. -/
def pi : MatrixDegree P (LatPi M) :=
  of (fun x => ∀ i, (D i).reg (x i))
    (fun x => ∑ i, (D i).d (x i))
    (fun i => (D i).reg_bot) (fun i => (D i).reg_top)
    (fun ha hb i => (D i).reg_inf (ha i) (hb i))
    (fun ha hb i => (D i).reg_sup (ha i) (hb i))
    (by simp)
    (fun ha hb => by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => (D i).supermod (ha i) (hb i))
    (by
      choose C hC using fun i => (D i).bdd
      exact ⟨∑ i, C i, fun x hx => Finset.sum_le_sum fun i _ => hC i _ (hx i)⟩)

@[simp] lemma reg_pi {x : LatPi M} :
    (pi D).reg x ↔ ∀ i, (D i).reg (x i) := Iff.rfl

lemma d_pi {x : LatPi M} (hx : (pi D).reg x) :
    (pi D).d x = ∑ i, (D i).d (x i) := by
  classical
  exact ite_eq_left hx

@[simp] lemma d_pi_top :
    (pi D).d ⊤ = ∑ i, (D i).d ⊤ :=
  d_pi D (pi D).reg_top

lemma view_pi (hX : 0 ≤ X) :
    (pi D).view X = Degree.pi (fun i => (D i).view X) := by
  refine Degree.ext _ _ (fun x => Iff.rfl) (fun x hx => ?_)
  rw [Degree.d_pi (fun i => (D i).view X) (x := x) hx, d_view _ hX, d_pi _ hx]
  simp only [d_view _ hX, dot_sum_right]

end Pi

variable {L : Type*} [RankLat L] (D : MatrixDegree P L)

/-! ## Restriction -/

section
open Set

-- Adapted from `BSD.Prob.Degree.Basic`.
variable {L' : Type*} [RankLat L']

/-- Restrict to another lattice via lattice map and regular endpoints, not
necessarily bottom or top. Subtract the value at the bottom. -/
def restrict (f : L' → L) (rb : D.reg (f ⊥)) (rt : D.reg (f ⊤))
    (fi : ∀ x y, f (x ⊓ y) = f x ⊓ f y)
    (fs : ∀ x y, f (x ⊔ y) = f x ⊔ f y) : MatrixDegree P L' :=
  of (fun x => D.reg (f x)) (fun x => D.d (f x) - D.d (f ⊥)) rb rt
    (fun hx hy => by rw [fi]; exact D.reg_inf hx hy)
    (fun hx hy => by rw [fs]; exact D.reg_sup hx hy)
    (sub_self _) (fun hx hy => by
      rw [fi, fs, sub_add_sub_comm, sub_add_sub_comm (D.d (_ ⊓ _))]
      exact sub_le_sub (D.supermod hx hy) le_rfl) (by
      obtain ⟨C,hC⟩ := D.bdd
      exact ⟨C - D.d (f ⊥), fun _ hx => sub_le_sub (hC _ hx) le_rfl⟩)

@[simp] lemma reg_restrict (f : L' → L) (rb rt fi fs) :
    (D.restrict f rb rt fi fs).reg = fun x => D.reg (f x) := rfl

lemma d_restrict {f : L' → L} {rb rt fi fs} {x} (hx : D.reg (f x)) :
    (D.restrict f rb rt fi fs).d x = D.d (f x) - D.d (f ⊥) :=
  d_of hx

set_option backward.isDefEq.respectTransparency false in
lemma view_restrict (hX : 0 ≤ X) (f : L' → L) (rb rt fi fs) :
    (D.restrict f rb rt fi fs).view X = (D.view X).restrict f rb rt fi fs := by
  refine Degree.ext _ _ (fun x => Iff.rfl) (fun x hx => ?_)
  rw [Degree.d_restrict _ hx, d_view _ hX, d_restrict _ hx]
  simp only [d_view _ hX, dot_sub_right]

variable {a b : L} [Fact (a ≤ b)]

/-- The degree induced on an interval with regular endpoints. -/
def interval (ha : D.reg a) (hb : D.reg b) : MatrixDegree P (Icc a b) :=
  D.restrict Subtype.val ha hb (fun _ _ => rfl) (fun _ _ => rfl)

@[simp] lemma reg_interval (ha hb) :
    (D.interval (a := a) (b := b) ha hb).reg = fun x => D.reg x.val := rfl

lemma d_interval {ha hb} {x : Icc a b} (hx : D.reg x.val) :
    (D.interval ha hb).d x = D.d x.val - D.d a :=
  D.d_restrict hx

lemma view_interval (hX : 0 ≤ X) {ha : D.reg a} {hb : D.reg b} :
    (D.interval ha hb).view X = (D.view X).interval ha hb :=
  D.view_restrict hX _ _ _ _ _

end

/-! ## Shifts -/

section
open scoped Matrix

private lemma herm_upper {ι : Type} [Fintype ι] (A : Herm ι ℝ) :
    ∃ B, 0 ≤ B ∧ A ≤ B := by
  classical
  let B := A.matᴴ * A.mat + 1
  have hB : B.PosSemidef :=
    (Matrix.posSemidef_conjTranspose_mul_self _).add Matrix.PosSemidef.one
  refine ⟨⟨B,hB.isHermitian⟩, Herm.nonneg_iff.mpr hB, ?_⟩
  change (B - A.mat).PosSemidef
  have e : (2 : ℝ) • (B - A.mat) = B + (A.mat - 1)ᴴ * (A.mat - 1) := by
    unfold B
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, show A.matᴴ = A.mat from A.herm,
      two_smul ℝ]
    noncomm_ring
  have h := hB.add (Matrix.posSemidef_conjTranspose_mul_self (A.mat - 1))
  rw [← e] at h
  simpa only [inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)] using h.smul
    (show 0 ≤ (2 : ℝ)⁻¹ by norm_num)

end

/-- Shift slopes by a constant swatch. -/
def shift (z : P.Swatch) : MatrixDegree P L :=
  D.addRegular (fun x => len x • z) (by simp) (fun x y => by
    simp only [← add_smul, len_val, le_refl]) (by
      choose z' hz hz' using fun i => herm_upper (z i)
      let w : P.Swatch := z'
      refine ⟨total L • w, fun x => P.le_iff_probe.mpr (fun i y => ?_)⟩
      rw [dot_smul_right, dot_smul_right]
      exact mul_le_mul_of_nonneg_left (P.le_iff_probe.mp hz' i y) (len_nonneg x) |>.trans
        (mul_le_mul_of_nonneg_right (len_le_total x) (P.nonneg_iff_probe.mp hz i y)))

@[simp] lemma reg_shift (z : P.Swatch) : (D.shift z).reg = D.reg := rfl

lemma d_shift {x} (hx : D.reg x) (z : P.Swatch) :
    (D.shift z).d x = D.d x + len x • z :=
  D.d_addRegular hx

lemma shift_shift (z z' : P.Swatch) : (D.shift z).shift z' = D.shift (z + z') := by
  refine MatrixDegree.ext _ _ (fun _ => Iff.rfl) (fun x hx => ?_)
  rw [d_shift (D.shift z) hx, d_shift D hx, d_shift D hx, smul_add, add_assoc]

@[simp] lemma shift_zero : D.shift 0 = D := by
  refine MatrixDegree.ext _ _ (fun _ => Iff.rfl) (fun x hx => ?_)
  rw [d_shift D hx, smul_zero, add_zero]

lemma view_shift (hX : 0 ≤ X) (z : P.Swatch) :
    (D.shift z).view X = (D.view X).shift (X ⬝ₘ z) := by
  refine Degree.ext _ _ (fun x => Iff.rfl) (fun x hx => ?_)
  rw [Degree.d_shift (D.view X) hx, d_view _ hX, d_shift D hx, d_view _ hX, dot_add_right,
    dot_smul_right, mul_comm (len x)]

/-! ## Means -/

/-- Degree of the whole divided by length (zero if trivial). -/
def mean : P.Swatch := (total L)⁻¹ • D.d ⊤

/-- Subtract the mean slope. -/
def center : MatrixDegree P L := D.shift (-D.mean)

lemma total_smul_mean : total L • D.mean = D.d ⊤ := by
  by_cases h : total L = 0
  · rw [h, zero_smul, len_eq_zero.mp h, d_bot]
  exact smul_inv_smul₀ h _

@[simp] lemma reg_center : D.center.reg = D.reg := rfl

lemma d_center {x} (hx : D.reg x) :
    D.center.d x = D.d x - len x • D.mean := by
  rw [center, d_shift _ hx, smul_neg, sub_eq_add_neg]

@[simp] lemma d_center_top : D.center.d ⊤ = 0 := by
  rw [d_center _ D.reg_top, show len (⊤ : L) = total L from rfl, total_smul_mean, sub_self]

lemma mean_view (hX : 0 ≤ X) :
    (D.view X).mean = X ⬝ₘ D.mean := by
  rw [Degree.mean, d_view _ hX, mean, dot_smul_right, div_eq_inv_mul]

lemma view_center (hX : 0 ≤ X) :
    D.center.view X = (D.view X).center := by
  rw [center, Degree.center, view_shift _ hX, mean_view _ hX, dot_neg_right]

/-! ## Graded systems -/

variable {g : Grading L}

/-- Regular endpoints (all vertices regular). -/
def GradingRegular (g : Grading L) : Prop :=
  ∀ i, D.reg (g.lo i) ∧ D.reg (g.hi i)

/-- MatrixDegree P on one step of the grading. -/
def cell (hg : D.GradingRegular g) (i : g.I) : MatrixDegree P (g.Cell i) :=
  D.interval (hg i).1 (hg i).2

/-- Associated graded system. -/
def graded (hg : D.GradingRegular g) : MatrixDegree P g.Gr :=
  pi (D.cell hg)

/-- Mean slope on a step (intended on regular endpoints). -/
def cellMean (g : Grading L) (i : g.I) : P.Swatch :=
  (total (g.Cell i))⁻¹ • (D.d (g.hi i) - D.d (g.lo i))

variable {i : g.I}

@[simp] lemma reg_cell {hg : D.GradingRegular g} {x : g.Cell i} :
    (D.cell hg i).reg x ↔ D.reg (x : L) := Iff.rfl

lemma d_cell {hg : D.GradingRegular g} {x : g.Cell i} (hx : D.reg (x : L)) :
    (D.cell hg i).d x = D.d x - D.d (g.lo i) :=
  D.d_interval hx

@[simp] lemma d_cell_top (hg : D.GradingRegular g) (i : g.I) :
    (D.cell hg i).d ⊤ = D.d (g.hi i) - D.d (g.lo i) :=
  D.d_cell (hg i).2

@[simp] lemma mean_cell (hg : D.GradingRegular g) (i : g.I) :
    (D.cell hg i).mean = D.cellMean g i := by
  rw [mean, d_cell_top, cellMean]

lemma total_smul_cellMean (g : Grading L) (i : g.I) :
    total (g.Cell i) • D.cellMean g i = D.d (g.hi i) - D.d (g.lo i) := by
  by_cases h : total (g.Cell i) = 0
  · have : g.hi i = g.lo i := congrArg Subtype.val (len_eq_zero.mp h)
    rw [h, zero_smul, this, sub_self]
  exact smul_inv_smul₀ h _

@[simp] lemma reg_graded {hg : D.GradingRegular g} {x : g.Gr} :
    (D.graded hg).reg x ↔ ∀ i, D.reg (x i : L) := Iff.rfl

lemma d_graded {hg : D.GradingRegular g} {x : g.Gr} (hx : (D.graded hg).reg x) :
    (D.graded hg).d x = ∑ i, (D.d (x i) - D.d (g.lo i)) := by
  rw [graded, d_pi _ hx]
  exact Finset.sum_congr rfl fun i _ => D.d_cell (hx i)

@[simp] lemma d_graded_top (hg : D.GradingRegular g) :
    (D.graded hg).d ⊤ = D.d ⊤ := by
  apply P.eq_of_dot_left
  intro X
  simpa only [graded, d_pi_top, d_cell_top, dot_sum_right, dot_sub_right,
    d_bot, dot_zero_right, sub_zero] using g.tele (fun y => X ⬝ₘ D.d y)

lemma reg_grade (hg : D.GradingRegular g) {x : L} (hx : D.reg x) :
    (D.graded hg).reg (g.grade x) :=
  fun i => D.reg_sup (hg i).1 (D.reg_inf (hg i).2 hx)

@[simp] lemma gradingRegular_view (X : P.Swatch) :
    (D.view X).GradingRegular g ↔ D.GradingRegular g := Iff.rfl

lemma cellMean_view (hX : 0 ≤ X) (g : Grading L) (i : g.I) :
    (D.view X).cellMean g i = X ⬝ₘ D.cellMean g i := by
  rw [Degree.cellMean, d_view _ hX, d_view _ hX, cellMean, dot_smul_right, dot_sub_right,
    div_eq_inv_mul]

lemma view_cell (hX : 0 ≤ X) (hg : D.GradingRegular g) (i : g.I) :
    (D.cell hg i).view X = (D.view X).cell hg i :=
  D.view_interval hX

lemma view_graded (hX : 0 ≤ X) (hg : D.GradingRegular g) :
    (D.graded hg).view X = (D.view X).graded hg := by
  simp only [graded, Degree.graded, view_pi _ hX, view_cell _ hX]

/-- Grading weakly increases degree. -/
lemma d_le_grade (hg : D.GradingRegular g) {x : L} (hx : D.reg x) :
    D.d x ≤ (D.graded hg).d (g.grade x) := by
  rw [P.le_iff_probe]
  intro j y
  have hX := P.probe_nonneg j y
  rw [← d_view _ hX, ← d_view _ hX, view_graded _ hX]
  exact (D.view _).d_le_grade hg hx

/-! ## Moments of the step means -/

/-- Second moments bilinear form. The sum is over steps (mass-weighted),
the two arguments are tests (or arbitrary signed swatches). -/
def cellCov (g : Grading L) : P.Swatch →ₗ[ℝ] P.Swatch →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun X Y => ∑ i, total (g.Cell i) * (X ⬝ₘ D.cellMean g i) * (Y ⬝ₘ D.cellMean g i))
    (by intros; simp only [dot_add_left, mul_add, add_mul, Finset.sum_add_distrib])
    (by intros; rw [smul_eq_mul, Finset.mul_sum]; simp only [dot_smul_left]
        exact Finset.sum_congr rfl (fun i _ => by ring))
    (by intros; simp only [dot_add_left, mul_add, Finset.sum_add_distrib])
    (by intros; rw [smul_eq_mul, Finset.mul_sum]; simp only [dot_smul_left]
        exact Finset.sum_congr rfl (fun i _ => by ring))

lemma cellCov_apply (g : Grading L) (X Y : P.Swatch) :
    D.cellCov g X Y = ∑ i, total (g.Cell i) * (X ⬝ₘ D.cellMean g i) * (Y ⬝ₘ D.cellMean g i) :=
  rfl

lemma cellCov_comm (g : Grading L) (X Y : P.Swatch) :
    D.cellCov g X Y = D.cellCov g Y X := by
  rw [cellCov_apply, cellCov_apply]
  exact Finset.sum_congr rfl (fun i _ => by ring)

/-- Square of the step-means vector. -/
def squareMean (g : Grading L) (X : P.Swatch) : ℝ :=
  ∑ i, total (g.Cell i) * (X ⬝ₘ D.cellMean g i)^2

lemma cellCov_self (g : Grading L) (X : P.Swatch) :
    D.cellCov g X X = D.squareMean g X := by
  rw [cellCov_apply, squareMean]
  exact Finset.sum_congr rfl (fun i _ => by ring)

lemma squareMean_nonneg (g : Grading L) (X : P.Swatch) :
    0 ≤ D.squareMean g X :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (len_nonneg _) (sq_nonneg _)

@[simp] lemma squareMean_zero (g : Grading L) : D.squareMean g 0 = 0 := by
  simp [squareMean]

lemma squareMean_smul (g : Grading L) (a : ℝ) (X : P.Swatch) :
    D.squareMean g (a • X) = a^2 * D.squareMean g X := by
  rw [← cellCov_self, ← cellCov_self, map_smul, map_smul, LinearMap.smul_apply,
    smul_eq_mul, smul_eq_mul, ← mul_assoc, sq]

end OAI.NumberTheory.BSD.Paints.MatrixDegree
