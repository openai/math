module

public import OAI.NumberTheory.BSD.C07.Rays.Growth
public import OAI.NumberTheory.BSD.C06.Pair.Coords
public import OAI.NumberTheory.BSD.C06.Ice.Adjust
import OAI.NumberTheory.BSD.AG.Widths.Scale
import OAI.NumberTheory.BSD.AG.FMat.Order
import OAI.NumberTheory.BSD.C13.CashRat

set_option autoImplicit false
set_option maxSynthPendingDepth 2

noncomputable section
namespace OAI.NumberTheory.BSD.C07.Rays
open C06.Pair FMat
open scoped ComplexOrder BSD.CashRat

public section

structure Scene (B : Box) (Y : Scope) (η : Type) where
  D : Envelope B
  y : Focus Y
  h : Focus η
  s : ℤˣ

namespace Scene

variable {B : Box} {Y Z : Scope} {η : Type} (R : Scene B Y η) (z : η ≃ Z)

/-- Coefficient for a signed direction. -/
@[expose] def c : ℂ := ((R.s : ℤ) : ℂ)

lemma c_norm : Complex.normSq R.c = 1 := by
  rcases Int.units_eq_one_or R.s with h|h <;> simp [c, h]

@[expose] def v : MarkRow := R.c • R.y.i.val.row + R.y.j.val.row

@[expose] def w : MarkRow := R.c • (z R.h.i).val.row + (z R.h.j).val.row

/-- Small diagonal size. -/
@[expose] def small : ℚ := 4 * R.D.L

/-- Base diagonal size. -/
@[expose] def base : ℚ := 8 * R.D.L

/-- Wide diagonal size. -/
@[expose] def wide (t : ℚ) : ℚ := 3*R.base + 2*(2*R.base+t)

/-- Diagonal after shearing. -/
@[expose] def tilted (t : ℚ) : η → ℚ :=
  R.h.edit (fun _ => R.base) (3*R.base) (2*R.base+t)

/-- Vertical ray width. -/
def V (t : ℚ) : Width :=
  diagW (fun _ : Y => R.base) + (t : ℝ) • outer R.v

/-- Horizontal tilted width. -/
def W (t : ℚ) : Width :=
  diagW ((R.h.edit (fun _ => R.base) (3*R.base) 0) ∘ z.symm) +
    ((2*R.base+t : ℚ) : ℝ) • outer (R.w z)

/-- Combined path. -/
@[expose] def path (t : ℚ) : Width := R.V t + R.W z t

/-- Diagonal width (both components). -/
@[expose] def diag (Y Z : Scope) (a : ℚ) : Width :=
  diagW (fun _ : Y => a) + diagW (fun _ : Z => a)

lemma V_eq (t) :
    R.V t = diagW (fun _ : Y => R.base) + (t : ℝ) • outer R.v := by rw [V]

lemma path_increment (t : ℚ) :
    R.path z t = R.path z 0 +
      (t : ℝ) • outer R.v + (t : ℝ) • outer (R.w z) := by
  unfold path V W
  rw [Rat.cast_add, add_smul, add_zero, Rat.cast_zero, zero_smul, add_zero]
  abel

lemma small_pos : 0 < R.small := by cash only [R.D.pos] unfold [small]

lemma base_pos : 0 < R.base := by cash only [R.D.pos] unfold [base]

lemma small_lt : R.small < R.base := by cash only [R.D.pos] unfold [small, base]

lemma base_le_wide {t} (ht : 0 ≤ t) : R.base ≤ R.wide t := by
  cash only [R.base_pos, ht] unfold [wide]

lemma tilted_j (t) : R.tilted t R.h.j = 2*R.base+t := R.h.edit_j

lemma tilted_pos {t} (ht : 0 ≤ t) (i) : 0 < R.tilted t i := by
  have h := R.base_pos
  exact R.h.edit_pos _ (fun _ => h) (by positivity) (by positivity) i

/-! ## Vertical geometry -/

variable {cv ch : Color}

lemma v_good (hy : Uniform Y cv) : GoodRowIn Y cv R.v :=
  R.y.dir_int_good (Row.ofEquiv hy (Equiv.refl _)) _

lemma V_good (hy : Uniform Y cv) (t) : GoodWidthIn Y (R.V t) := by
  rw [V, Rat.cast_smul_eq_qsmul]
  exact (GoodWidthIn.diagW hy.2).add ((R.v_good hy).outer.qsmul hy.2 _)

lemma base_le_V {t} (ht : 0 ≤ t) : diagW (fun _ : Y => R.base) ≤ R.V t :=
  le_add_of_nonneg_right (smul_nonneg (Rat.cast_nonneg.mpr ht) (outer_nonneg _))

private lemma edit_le {ι : Type} (f : Focus ι) {b x y w : ℚ}
    (hb : b ≤ w) (hx : x ≤ w) (hy : y ≤ w) (i) :
    f.edit (fun _ => b) x y i ≤ w := by
  refine f.cases i ?_ ?_ ?_
  · rwa [Focus.edit_i]
  · rwa [Focus.edit_j]
  · intro i hi
    rwa [f.edit_off hi]

lemma V_le_wide (hy : Uniform Y cv) {t} (ht : 0 ≤ t) :
    R.V t ≤ diagW (fun _ : Y => R.wide t) := by
  have h := R.y.ray_le_diag (Row.ofEquiv hy (Equiv.refl _)) (fun _ => R.base)
    R.c_norm (d := R.base) ht
  rw [Focus.ray_eq, Row.ofEquiv_refl_diag, Row.ofEquiv_refl_diag,
    show R.y.edit (fun _ => R.base) R.base R.base = _ from R.y.edit_self _] at h
  have hw : R.base + 2*t ≤ R.wide t := by cash only [R.base_pos] unfold [wide]
  exact h.trans (diagW_le.mpr (edit_le R.y (R.base_le_wide ht) hw hw))

/-! ## Horizontal geometry -/

lemma w_good (hz : Uniform Z ch) : GoodRowIn Z ch (R.w z) :=
  R.h.dir_int_good (Row.ofEquiv hz z) _

private lemma W_tilt (hz : Uniform Z ch) (t) :
    R.W z t = R.h.tilt (Row.ofEquiv hz z) R.c (fun _ => R.base) R.base t := by
  rw [W, Focus.tilt_eq, Row.ofEquiv_diag]
  rfl

lemma W_good (hz : Uniform Z ch) (t) : GoodWidthIn Z (R.W z t) := by
  rw [R.W_tilt z hz]
  exact R.h.tilt_good _ _ _ _ (R.w_good z hz)

lemma W_eq (hz : Uniform Z ch) (t) :
    pullW (R.h.shear (Row.ofEquiv hz z) R.c) (diagW (R.tilted t ∘ z.symm)) = R.W z t := by
  rw [R.W_tilt z hz, ← Focus.pull_tilt, Row.ofEquiv_diag, tilted]

private lemma W_lower (hz : Uniform Z ch) (t : ℚ) :
    diagW (fun _ : Z => R.base) + (t : ℝ) • outer (R.w z) ≤ R.W z t := by
  rw [R.W_tilt z hz]
  refine le_trans ?_ (R.h.ray_le_tilt _ _ R.c_norm R.base_pos.le)
  rw [Focus.ray_eq, Row.ofEquiv_diag,
    show R.h.edit (fun _ => R.base) R.base R.base = _ from R.h.edit_self _]
  exact le_rfl

lemma base_le_W (hz : Uniform Z ch) {t} (ht : 0 ≤ t) :
    diagW (fun _ : Z => R.base) ≤ R.W z t := by
  refine le_trans ?_ (R.W_lower z hz t)
  exact le_add_of_nonneg_right (smul_nonneg (Rat.cast_nonneg.mpr ht) (outer_nonneg _))

lemma W_le_wide (hz : Uniform Z ch) {t} (ht : 0 ≤ t) :
    R.W z t ≤ diagW (fun _ : Z => R.wide t) := by
  rw [R.W_tilt z hz]
  refine (R.h.tilt_le_diag _ _ R.c_norm R.base_pos.le ht).trans ?_
  rw [Row.ofEquiv_diag, diagW_le]
  exact fun _ => edit_le R.h (R.base_le_wide ht) le_rfl
    (by cash only [R.base_pos] unfold [wide]) _

/-! ## Positivity and margin -/

lemma V_pd (hy : Uniform Y cv) {t} (ht : 0 ≤ t) : (R.V t).PD Y :=
  (diagW_pd.mpr fun _ => R.base_pos).mono (R.V_good hy t).2 (R.base_le_V ht)

lemma W_pd (hz : Uniform Z ch) {t} (ht : 0 ≤ t) : (R.W z t).PD Z :=
  (diagW_pd.mpr fun _ => R.base_pos).mono (R.W_good z hz t).2 (R.base_le_W z hz ht)

lemma path_good (hy : Uniform Y cv) (hz : Uniform Z ch) (t) :
    GoodWidthIn (Y ∪ Z) (R.path z t) :=
  ((R.V_good hy t).mono Finset.subset_union_left).add
    ((R.W_good z hz t).mono Finset.subset_union_right)

lemma diag_good (hy : Uniform Y cv) (hz : Uniform Z ch) (a) :
    GoodWidthIn (Y ∪ Z) (diag Y Z a) :=
  ((GoodWidthIn.diagW hy.2).mono Finset.subset_union_left).add
    ((GoodWidthIn.diagW hz.2).mono Finset.subset_union_right)

lemma margin (hy : Uniform Y cv) (hz : Uniform Z ch) {t} (ht : 0 ≤ t) :
    (R.path z t - diag Y Z R.small).PD (Y ∪ Z) := by
  have h : (diag Y Z R.base - diag Y Z R.small).PD (Y ∪ Z) := by
    unfold diag
    rw [add_sub_add_comm, ← diagW_sub, ← diagW_sub]
    exact (diagW_pd.mpr fun _ => sub_pos.mpr R.small_lt).add_union
      (diagW_pd.mpr fun _ => sub_pos.mpr R.small_lt)
  exact h.mono ((R.path_good z hy hz t).2.sub (diag_good hy hz _).2)
    (sub_le_sub_right (add_le_add (R.base_le_V ht) (R.base_le_W z hz ht)) _)

lemma V_real (t) : RealMatrix (R.V t) := by
  have row (i j : Axis) : (i.row j).im = 0 := by
    rw [Axis.row, Finsupp.single_apply]
    split <;> simp
  have vr (i : Axis) : (R.v i).im = 0 := by
    simp [v, c, row, Complex.mul_im]
  refine RealMatrix.diagW.add (.smul ?_ _)
  intro i j
  simp [outer_apply, Complex.mul_im, vr]

lemma W_sub_pd (hz : Uniform Z ch) {t} (ht : R.D.Large t) :
    (R.W z t - (2 * (R.D.L : ℝ)) • outer (R.w z)).PD Z := by
  refine (show (diagW (fun _ : Z => R.base)).PD Z from
    diagW_pd.mpr fun _ => R.base_pos).mono
      ((R.W_good z hz t).2.sub ((R.w_good z hz).outer.2.smul _)) ?_
  rw [le_sub_iff_add_le]
  refine le_trans (add_le_add le_rfl ?_) (R.W_lower z hz t)
  rw [← sub_nonneg, ← sub_smul]
  exact smul_nonneg (by cash only [ht.depth]) (outer_nonneg _)

end Scene
end
end OAI.NumberTheory.BSD.C07.Rays
