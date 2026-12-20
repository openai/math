module

public import OAI.NumberTheory.BSD.C06.Ice.Mix
public import OAI.NumberTheory.BSD.AG.Widths.Unimodular
import OAI.NumberTheory.BSD.AG.FMat.Order
import OAI.NumberTheory.BSD.C06.Pair.Row
import OAI.NumberTheory.BSD.AG.Widths.Scale
import OAI.NumberTheory.BSD.AG.Widths.Cross
import OAI.NumberTheory.BSD.AG.Widths.Pull

/-!
# Widths with a large component along a two-axis direction

For the proof of Ice and Rays. The width `ray` is a square-direction
adjustment to a focused diagonal; `tilt` is built to dominate it, still
with the same direction, but diagonalizable in a basis adapted to that
direction. We'll use tilt on the horizontal side to get packet lengths
by shearing.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2

noncomputable section
namespace OAI.NumberTheory.BSD.C06.Pair.Focus
open scoped ComplexOrder
open FMat

public section

variable {c : Color} {ι : Type} (f : Focus ι) (r : Row c ι) {z : ℂ}

private lemma outer_sub_le (x y : MarkRow) :
    outer (x - y) ≤ (2 : ℝ) • (outer x + outer y) :=
  calc
    _ ≤ outer (x - y) + outer (x + y) := le_add_of_nonneg_right (outer_nonneg _)
    _ = _ := by rw [outer_sub, outer_add, two_smul]; abel

private lemma outer_scale (x : MarkRow) (hz : Complex.normSq z = 1) :
    outer (z • x) = outer x := by
  rw [outer_smul, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
    hz, Complex.ofReal_one, one_smul]

lemma outer_dir_le (hz : Complex.normSq z = 1) :
    outer (f.dir r z) ≤ (2 : ℝ) • ((r f.i).sq + (r f.j).sq) := by
  have := outer_sub_le (z • (r f.i).row) (-(r f.j).row)
  rw [sub_neg_eq_add, outer_scale _ hz, outer_neg] at this
  exact this

lemma sq_i_le (hz : Complex.normSq z = 1) :
    (r f.i).sq ≤ (2 : ℝ) • (outer (f.dir r z) + (r f.j).sq) := by
  have := outer_sub_le (z • (r f.i).row + (r f.j).row) (r f.j).row
  rw [add_sub_cancel_right, outer_scale _ hz] at this
  exact this

lemma sq_j_le (hz : Complex.normSq z = 1) :
    (r f.j).sq ≤ (2 : ℝ) • (outer (f.dir r z) + (r f.i).sq) := by
  have := outer_sub_le (z • (r f.i).row + (r f.j).row) (z • (r f.i).row)
  rw [add_sub_cancel_left, outer_scale _ hz] at this
  exact this

section edits
variable (a : ι → ℚ)

lemma edit_pos (ha : ∀ i, 0 < a i) {d e : ℚ} (hd : 0 < d) (he : 0 < e) (i) :
    0 < f.edit a d e i := by
  refine f.cases i ?_ ?_ ?_
  · rw [edit_i]; assumption
  · rw [edit_j]; assumption
  · intro j hj
    rw [edit_off _ hj]
    exact ha j

lemma smul_edit (q d e : ℚ) :
    q • (f.edit a d e) = f.edit (q • a) (q * d) (q * e) :=
  f.map_edit (q * ·)

lemma diag_edit_add (d e x y : ℚ) :
    r.diag (f.edit a (d + x) (e + y)) =
      r.diag (f.edit a d e) + ((x : ℝ) • (r f.i).sq + (y : ℝ) • (r f.j).sq) := by
  classical
  rw [← Row.diag_single, ← Row.diag_single, ← Row.diag_add, ← Row.diag_add]
  refine congrArg _ (funext fun k => f.cases k ?_ ?_ ?_)
  · simp [f.ne]
  · simp [f.ne.symm]
  · intro j hj
    rw [Pi.add_apply, edit_off _ hj, edit_off _ hj]
    rw [mem_pair, not_or] at hj
    simp [hj]

lemma diag_edit (d e : ℚ) :
    r.diag (f.edit a d e) =
      r.diag (f.edit a 0 0) + ((d : ℝ) • (r f.i).sq + (e : ℝ) • (r f.j).sq) := by
  rw [← diag_edit_add, zero_add, zero_add]
end edits

variable (z) (a : ι → ℚ) (d t : ℚ)

/-- Focused base diagonal `d`, plus a component `t` along the direction. -/
def ray : Width :=
  r.diag (f.edit a d d) + (t : ℝ) • outer (f.dir r z)

/-- Sheared focused diagonal with large last entry. -/
def tilt : Width :=
  r.diag (f.edit a (3*d) 0) + (((2*d+t : ℚ) : ℝ)) • outer (f.dir r z)

lemma ray_eq :
    f.ray r z a d t = r.diag (f.edit a d d) + (t : ℝ) • outer (f.dir r z) :=
  by unfold ray; exact Eq.refl _

lemma tilt_eq :
    f.tilt r z a d t =
      r.diag (f.edit a (3*d) 0) + (((2*d+t : ℚ) : ℝ)) • outer (f.dir r z) :=
  by unfold tilt; exact Eq.refl _

lemma tilt_add (u : ℚ) :
    f.tilt r z a d (t + u) = f.tilt r z a d t + (u : ℝ) • outer (f.dir r z) := by
  rw [tilt, tilt, ← add_assoc (2*d), Rat.cast_add, add_smul, ← add_assoc]

lemma smul_ray (q : ℚ) :
    (q : ℝ) • f.ray r z a d t = f.ray r z (q • a) (q*d) (q*t) := by
  rw [ray, ray, smul_add, ← r.diag_smul, smul_edit, Rat.cast_mul, mul_smul]

lemma smul_tilt (q : ℚ) :
    (q : ℝ) • f.tilt r z a d t = f.tilt r z (q • a) (q*d) (q*t) := by
  rw [tilt, tilt, smul_add, ← r.diag_smul, smul_edit, mul_zero, mul_left_comm q 3,
    mul_left_comm 2 q, ← mul_add, Rat.cast_mul, mul_smul]

variable {z d t}

lemma diag_le_ray (ht : 0 ≤ t) :
    r.diag (f.edit a d d) ≤ f.ray r z a d t :=
  le_add_of_nonneg_right (smul_nonneg (Rat.cast_nonneg.mpr ht) (outer_nonneg _))

lemma ray_le_tilt (hz : Complex.normSq z = 1) (hd : 0 ≤ d) :
    f.ray r z a d t ≤ f.tilt r z a d t := by
  rw [ray, diag_edit, tilt, f.diag_edit r a (3*d), Rat.cast_zero, zero_smul, add_zero]
  rw [Rat.cast_add, add_smul, ← add_assoc _ _ ((t : ℝ) • outer _)]
  rw [add_le_add_iff_right, add_assoc, add_le_add_iff_left]
  push_cast
  calc
    _ ≤ (d : ℝ) • (r f.i).sq +
        (d : ℝ) • ((2 : ℝ) • (outer (f.dir r z) + (r f.i).sq)) :=
      add_le_add le_rfl (smul_le_smul_of_nonneg_left (f.sq_j_le r hz) (by exact_mod_cast hd))
    _ = _ := by module

private lemma bumped_le_diag (hz : Complex.normSq z = 1) (x y : ℚ) (ht : 0 ≤ t) :
    r.diag (f.edit a x y) + (t : ℝ) • outer (f.dir r z) ≤
      r.diag (f.edit a (x+2*t) (y+2*t)) := by
  rw [diag_edit_add, add_le_add_iff_left, ← smul_add, mul_comm 2 t, Rat.cast_mul,
    Rat.cast_ofNat, mul_smul]
  exact smul_le_smul_of_nonneg_left (f.outer_dir_le r hz) (Rat.cast_nonneg.mpr ht)

lemma ray_le_diag (hz : Complex.normSq z = 1) (ht : 0 ≤ t) :
    f.ray r z a d t ≤ r.diag (f.edit a (d+2*t) (d+2*t)) :=
  f.bumped_le_diag r a hz _ _ ht

lemma tilt_le_diag (hz : Complex.normSq z = 1) (hd : 0 ≤ d) (ht : 0 ≤ t) :
    f.tilt r z a d t ≤ r.diag (f.edit a (3*d+2*(2*d+t)) (2*(2*d+t))) := by
  have := f.bumped_le_diag r a hz (3*d) 0 (show 0 ≤ 2*d+t by positivity)
  rw [zero_add] at this
  exact this


/-! ## The shear substitution -/

def shear (z : ℂ) : Width :=
  shearW r.scope (r f.j) (z • (r f.i).row)

private lemma axis_agRow (k : ι) : AGRow false c (r k).row := by
  have h : AGRow false _ (r k).row := (r k).agRow
  rw [r.color] at h
  exact h

lemma dir_agRow (hz : z ∈ ZI) (he : c = .E → z.im = 0) :
    AGRow false c (f.dir r z) :=
  ((axis_agRow r f.i).csmul hz he).add (axis_agRow r f.j)

lemma shear_unimod (hz : z ∈ ZI) (he : c = .E → z.im = 0) :
    IntegralUnimod r.scope r.scope (f.shear r z) := by
  refine .shearW (r.mem_scope _) ?_ ?_ ?_
  · rw [r.color]
    exact (axis_agRow r f.i).csmul hz he
  · exact (Finsupp.support_smul.trans (Axis.support_row_subset (r.mem_scope _)))
  · simp [Axis.row_apply, r.inj.ne f.ne.symm]

lemma shear_j :
    (f.shear r z).vecMul (r f.j).row = f.dir r z := by
  rw [shear, Axis.row_vecMul_shearW _ (r.mem_scope _), add_comm, dir]

lemma shear_off {k} (h : k ≠ f.j) :
    (f.shear r z).vecMul (r k).row = (r k).row := by
  rw [shear, vecMul_shearW (Axis.support_row_subset (r.mem_scope _)),
    Axis.row_apply, ite_eq_right (r.inj.ne h.symm), zero_smul, add_zero]

private lemma pull_fixed (h : a f.j = 0) :
    pullW (f.shear r z) (r.diag a) = r.diag a := by
  let := r.fintype
  rw [Row.diag, Row.diagR_sum, pullW_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pullW_smul, pullW_outer]
  by_cases hk : k = f.j
  · rw [hk, h, Rat.cast_zero, zero_smul, zero_smul]
  rw [f.shear_off r hk]

lemma pull_tilt :
    pullW (f.shear r z) (r.diag (f.edit a (3*d) (2*d+t))) =
      f.tilt r z a d t := by
  have h := f.diag_edit_add r a (3*d) 0 0 (2*d+t)
  rw [add_zero, zero_add, Rat.cast_zero, zero_smul, zero_add] at h
  rw [h, pullW_add, pull_fixed _ _ _ f.edit_j, pullW_smul,
    pullW_outer, shear_j, tilt]

section
variable (d t)

lemma ray_good (hz : GoodRowIn r.scope c (f.dir r z)) :
    GoodWidthIn r.scope (f.ray r z a d t) := by
  rw [ray_eq, Rat.cast_smul_eq_qsmul]
  exact (r.diag_goodIn _).add (hz.outer.qsmul r.allDiv _)

lemma tilt_good (hz : GoodRowIn r.scope c (f.dir r z)) :
    GoodWidthIn r.scope (f.tilt r z a d t) := by
  rw [tilt_eq, Rat.cast_smul_eq_qsmul]
  exact (r.diag_goodIn _).add (hz.outer.qsmul r.allDiv _)
end

end
end OAI.NumberTheory.BSD.C06.Pair.Focus
