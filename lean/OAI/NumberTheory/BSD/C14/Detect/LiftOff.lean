module

public import OAI.NumberTheory.BSD.C14.Detect.Flight
public import OAI.NumberTheory.BSD.AG.Widths.Shear
import OAI.NumberTheory.BSD.C15.Mixed.ShapeAPI
import OAI.NumberTheory.BSD.C15.Drop.Young
import OAI.NumberTheory.BSD.AG.FMat.Spectral

/-!
# Width inequalities for transfer

Along each partial sum or single coordinate in the triangle argument,
even the cost at output width is paid by half the source marker block.
Thus a pair of costs at depths up to output width leaves a positive
semidefinite residual block. On full shapes one gets
a PSD comparison after inserting an auxiliary correction of zero
energy.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped ComplexOrder

namespace OAI.NumberTheory.BSD.C14.Detect.Flight
open FMat Mixed

variable {ι : Type} [Fintype ι] (f : Flight ι)

lemma Zgood {a : ℚ} (ha : 0 < a) : (f.Zat a).Good := by
  rw [f.Z_eq]
  exact .sum_univ (fun i => (f.pv i).good _ ha)
    (fun _ _ h => (f.apart h).line)

lemma Ygood : f.Y.Good := f.yv.good 0 f.U_pos
lemma extra_good : f.extra.Good := f.zv.good 0 f.U_pos
lemma out_good : f.out.Good := f.zv.good _ f.w_pos

lemma src_good : f.src.Good :=
  ((f.Zgood f.A_pos).add f.Ygood f.ZY_apart).add f.extra_good f.extra_apart

lemma half_apart :
    (f.Zat (f.A/2)).Apart (f.y.line 0 (f.U/2)) :=
  f.ZY_apart.congr (f.Zsame _ _) (Pair.line_same ..)

lemma rest_good : f.rest.Good :=
  (f.Zgood (half_pos f.A_pos)).add (f.yv.good _ (half_pos f.U_pos)) f.half_apart

lemma join_ZY : f.Z.Join f.Y (f.Z + f.Y) :=
  (f.Zgood f.A_pos).join f.Ygood.toValid f.ZY_apart

lemma join_src : (f.Z + f.Y).Join f.extra f.src :=
  f.join_ZY.valid.join f.extra_good.toValid f.extra_apart

lemma join_rest : (f.Zat (f.A/2)).Join (f.y.line 0 (f.U/2)) f.rest :=
  (f.Zgood (half_pos f.A_pos)).join (f.yv.line ..) f.half_apart

lemma join_out : f.rest.Join f.out (f.rest + f.out) :=
  f.rest_good.join f.out_good.toValid f.rest_apart

/-- Full energy before halving. -/
private def stock (r : ι → MarkRow) : Width :=
  (∑ i, f.A • outer (r i)) + f.U • outer f.y.z.row + f.U • outer f.z.z.row

private lemma coeff_sq {t : ℚ} (ht : |t| ≤ f.s.M) : t^2 ≤ (f.s.M:ℚ)^2 := by
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ht _

private lemma budget {a : ℚ} {n : ℕ} (ha : 0 < a)
    (hn : n * (8*f.w*f.s.M^2) ≤ a) :
    n * ((f.s.M:ℚ)^2 / (a/2)) ≤ 1/(4*f.w) := by
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (half_pos ha) (mul_pos (by decide) f.w_pos)).mpr
  linarith only [hn]

private lemma single (x : MarkRow) {t : ℚ} (ht : |t| ≤ f.s.M) :
    YoungW (1/(4*f.w)) (t • x) ((f.U/2) • outer x) := by
  have hu := half_pos f.U_pos
  refine (YoungW.single_scale hu t x).mono ?_ le_rfl
  refine (div_le_div_of_nonneg_right (f.coeff_sq ht) hu.le).trans ?_
  have hn : (1:ℕ) * (8*f.w*f.s.M^2) ≤ f.U := by simpa using f.U_large
  simpa using f.budget f.U_pos hn

private lemma series (I : Finset ι) (r : ι → MarkRow) (b : ι → ℚ)
    (hb : ∀ i, |b i| ≤ f.s.M) :
    YoungW (1/(4*f.w)) (∑ i ∈ I, b i • r i)
      (∑ i, (f.A/2) • outer (r i)) := by
  have ha := half_pos f.A_pos
  refine (YoungW.sum (s := I) (fun i _ => YoungW.single_scale ha (b i) (r i))).mono ?_ ?_
  · calc
      _ ≤ ∑ _ ∈ I, (f.s.M:ℚ)^2 / (f.A/2) := Finset.sum_le_sum fun i _ =>
        div_le_div_of_nonneg_right (f.coeff_sq (hb i)) ha.le
      _ = I.card * ((f.s.M:ℚ)^2 / (f.A/2)) := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ Fintype.card ι * ((f.s.M:ℚ)^2 / (f.A/2)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ I)
          (div_nonneg (sq_nonneg _) ha.le)
      _ ≤ _ := f.budget f.A_pos f.large
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
      (fun _ _ _ => smul_nonneg ha.le (outer_nonneg _))

private lemma major (I : Finset ι) (r : ι → MarkRow) (b : ι → ℚ)
    (hb : ∀ i, |b i| ≤ f.s.M) {y z : ℚ}
    (hy : |y| ≤ f.s.M) (hz : |z| ≤ f.s.M) (d : MarkRow) :
    f.w • outer ((y • f.y.z.row + (∑ i ∈ I, b i • r i)) + z • f.z.z.row + d) ≤
      (1/2 : ℚ) • f.stock r + (4*f.w) • outer d := by
  have hw : 0 < 4*f.w := mul_pos (by decide) f.w_pos
  have h := (((f.single f.y.z.row hy).add (f.series I r b hb)).add
    (f.single f.z.z.row hz)).add (YoungW.single hw d)
  refine (h.bound f.w_pos.le ?_).trans_eq ?_
  · exact le_of_eq (by field_simp [f.w_pos.ne']; ring)
  · rw [stock, smul_add, smul_add, Finset.smul_sum]
    simp only [smul_smul, one_div_mul_eq_div]
    rw [add_comm ((f.U/2) • outer f.y.z.row)]

private lemma zero_leM : |(0:ℚ)| ≤ f.s.M := by simp

private lemma one_leM : |(1:ℚ)| ≤ f.s.M := by
  rw [abs_one]
  exact_mod_cast (Nat.succ_le_of_lt f.s.M_pos)

private lemma nat_leM : |(f.s.M:ℚ)| ≤ f.s.M := by simp

private lemma coeff_leM (i : ι) : |(f.coeff i:ℚ)| ≤ f.s.M := by
  exact_mod_cast f.coeff_bound i

private lemma src_width : f.src.w = f.stock (fun i => (f.p i).row (f.b i)) := by
  rw [f.join_src.w, f.join_ZY.w, Z, f.Z_eq, Shape.sum_w]
  simp only [Y, extra, Pair.line_w, Pair.row_zero, stock]

private lemma rest_le : f.rest.w ≤ (1/2 : ℚ) • f.src.w := by
  rw [f.src_width, stock, smul_add]
  refine le_add_of_le_of_nonneg ?_ (smul_nonneg (by norm_num)
    (smul_nonneg f.U_pos.le (outer_nonneg _)))
  rw [f.join_rest.w, f.Z_eq, Shape.sum_w]
  simp only [Pair.line_w, Pair.row_zero, smul_add, Finset.smul_sum, smul_smul,
    one_div_mul_eq_div, le_refl]

/-- PSD comparison with correction. -/
lemma target_le : f.target.w ≤ f.src.w + f.correction := by
  have hm : f.w • outer f.translated ≤ (1/2:ℚ) • f.src.w + f.correction := by
    rw [f.translated_eq, f.src_width]
    simpa only [one_smul, correction] using
      f.major Finset.univ (fun i => (f.p i).row (f.b i)) _
        f.coeff_leM f.nat_leM f.one_leM f.residual
  refine (add_le_add f.rest_le hm).trans_eq ?_
  rw [← add_assoc, ← add_smul, add_halves, one_smul]

private lemma src_marker : f.src.marker = f.stock (fun i => (f.p i).z.row) := by
  rw [f.join_src.marker, f.join_ZY.marker, Z, f.Z_eq,
      Shape.marker_sum_univ (fun i => (f.pv i).line ..) (fun _ _ h => (f.apart h).line)]
  simp_rw [(f.pv _).marker]
  rw [Y, f.yv.marker, extra, f.zv.marker]
  rfl

/-- A row paid from half the marker block. -/
def Paid (x : MarkRow) : Prop :=
  f.w • outer x ≤ (1/2:ℚ) • f.src.marker

private lemma marker_major (I : Finset ι) (b : ι → ℚ)
    (hb : ∀ i, |b i| ≤ f.s.M) {y z : ℚ}
    (hy : |y| ≤ f.s.M) (hz : |z| ≤ f.s.M) :
    f.w • outer ((y • f.y.z.row + (∑ i ∈ I, b i • (f.p i).z.row)) + z • f.z.z.row) ≤
      (1/2 : ℚ) • f.src.marker := by
  rw [f.src_marker]
  simpa only [outer_zero, smul_zero, add_zero] using
    f.major I (fun i => (f.p i).z.row) b hb hy hz 0

lemma paid_z : f.Paid f.z.z.row := by
  unfold Paid
  simpa only [zero_smul, Finset.sum_empty, zero_add, one_smul] using
    f.marker_major ∅ _ f.coeff_leM f.zero_leM f.one_leM

lemma paid_bit (i : ι) : f.Paid (f.p i).z.row := by
  unfold Paid
  simpa only [zero_smul, Finset.sum_singleton, zero_add, one_smul, add_zero] using
    f.marker_major {i} _ (fun _ => f.one_leM) f.zero_leM f.zero_leM

lemma paid_tor : f.Paid f.tor := by
  unfold Paid
  simpa only [zero_smul, Finset.sum_empty, add_zero, Nat.cast_smul_eq_nsmul, tor] using
    f.marker_major ∅ _ f.coeff_leM f.nat_leM f.zero_leM

lemma paid_coord (I : Finset ι) : f.Paid (f.coord I) := by
  unfold Paid
  simpa only [Nat.cast_smul_eq_nsmul, one_smul, Int.cast_smul_eq_zsmul,
    coord, offset, tor] using
    f.marker_major I _ f.coeff_leM f.nat_leM f.one_leM

namespace Paid
variable {f} {x y : MarkRow} {a b : ℚ}

private lemma reduce (hx : f.Paid x) (ha : a ≤ f.d) :
    a • outer x ≤ (1/2:ℚ) • f.src.marker :=
  (smul_le_smul_of_nonneg_right (ha.trans f.d_lt.le) (outer_nonneg _)).trans hx

lemma pair (hx : f.Paid x) (hy : f.Paid y) (ha : a ≤ f.d) (hb : b ≤ f.d) :
    a • outer x + b • outer y ≤ f.src.marker :=
  (add_le_add (hx.reduce ha) (hy.reduce hb)).trans_eq
    (by rw [← add_smul, add_halves, one_smul])

end Paid

lemma r_le : f.s.r ≤ f.d :=
  (le_add_of_nonneg_right f.s.h_pos.le).trans (f.depth_empty ▸ f.depth_le ∅)

lemma h_le : f.s.h ≤ f.d :=
  (le_add_of_nonneg_left f.s.r_pos.le).trans (f.depth_empty ▸ f.depth_le ∅)

lemma chip_le (i : ι) : f.chip ≤ f.d := by
  classical
  refine (le_add_of_nonneg_left (f.depth_pos ∅).le).trans ?_
  rw [← f.depth_insert (Finset.notMem_empty i)]
  exact f.depth_le _

/-! ## The shear -/

abbrev shift : MarkRow := f.offset Finset.univ

lemma shift_zero : f.shift f.z.z = 0 := by
  by_contra h
  exact Finset.disjoint_left.mp f.rest_apart.z
    ((f.offset_good _).2 (Finsupp.mem_support_iff.mpr h))
    (Finset.mem_singleton_self _)

lemma shear_z {J : Scope} (hm : f.z.z ∈ J) :
    vecMul f.z.z.row (shearW J f.z.z f.shift) = f.ξ := by
  ext i : 1
  simp only [Axis.row_vecMul, rf_apply, shearW, projW, FMat.add_apply, proj_apply,
    rowAt_apply, hm, ξ, coord, Finsupp.add_apply, Axis.row_apply, ite_true, true_and]
  rw [add_comm]
  simp only [shift, eq_comm (a := f.z.z)]

private lemma shear_out :
    vecMul (f.z.row f.c) (shearW f.src.scope f.z.z f.shift) = f.translated := by
  rw [Pair.row, sub_vecMul, smul_vecMul, f.shear_z (f.src.sub_z f.z_mem), Axis.row_vecMul]
  congr 2
  ext i : 1
  simp [shearW, projW, proj_apply, rowAt_apply, f.src.sub_u f.z_u_mem, f.zv.ne.symm,
    Axis.row_apply]
  simp only [eq_comm (a := f.z.u)]

private lemma shear_rest :
    pullW (shearW f.src.scope f.z.z f.shift) f.rest.w = f.rest.w := by
  refine Eq.trans (f.rest_good.valid.2.pullW_congr ?_)
    f.rest_good.valid.2.pullW_proj
  intro i hi j
  have hn : i ≠ f.z.z := Finset.disjoint_iff_ne.mp f.rest_apart i hi _ f.z.z_mem
  have hm : i ∈ f.src.scope := by
    rw [← f.product_same.scope, Shape.add_scope]
    exact Finset.mem_union_left _ hi
  simp [shearW, projW, proj_apply, rowAt_apply, hn, hi, hm]

lemma shear_width :
    f.target.w = pullW (shearW (f.rest+f.out).scope f.z.z f.shift) (f.rest+f.out).w := by
  rw [f.product_same.scope, f.join_out.w, pullW_add, f.shear_rest,
    out, Pair.line_w, pullW_smul, pullW_outer, f.shear_out]
  rfl

end OAI.NumberTheory.BSD.C14.Detect.Flight
