module
public import OAI.NumberTheory.BSD.RADCOM.Region.Defs
public import OAI.NumberTheory.BSD.RADCOM.HMat.Support
public import OAI.NumberTheory.BSD.RADCOM.QMat.Rank.Graded

/-!
# Tangent projection in a region

Independent of the capacity theory. Algebraic properties of `tproj`,
`tcompress`, `tinv`, without a positivity assumption on width.
-/

public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.HMat
open scoped Quaternion

variable {ι κ : Type} {I J C D W Z : HMat ι}

/-! ## Cost combinators -/

theorem isCost_zero (hi : 0 ≤ I) : I.IsCost 0 :=
  ⟨hi, le_rfl, QMat.zero_rowLE _⟩

theorem isCost_self (hi : 0 ≤ I) : I.IsCost I :=
  ⟨hi, hi, QMat.RowLE.refl _⟩

theorem IsCost.trans (h : I.IsCost J) (k : J.IsCost C) : I.IsCost C :=
  ⟨h.ref_nonneg, k.nonneg, k.rowLE.trans h.rowLE⟩

theorem isCost_of_le (hc : 0 ≤ C) (hle : C ≤ I) : I.IsCost C := by
  have hi := hc.trans hle
  refine ⟨hi, hc, QMat.rowLE_iff_kernel.mpr fun x hx => (quad_eq_zero hc).mp ?_⟩
  exact le_antisymm ((quad_le hle x).trans_eq ((quad_eq_zero hi).mpr hx)) (quad_nonneg hc x)

theorem IsCost.add (h : I.IsCost C) (k : I.IsCost D) : I.IsCost (C + D) :=
  ⟨h.ref_nonneg, add_nonneg h.nonneg k.nonneg, h.rowLE.add k.rowLE⟩

theorem IsCost.add_add (h : I.IsCost C) (k : J.IsCost D) : (I + J).IsCost (C + D) :=
  ((isCost_of_le h.ref_nonneg (le_add_of_nonneg_right k.ref_nonneg)).trans h).add
    ((isCost_of_le k.ref_nonneg (le_add_of_nonneg_left h.ref_nonneg)).trans k)

theorem IsCost.smul (h : I.IsCost C) {s : ℝ} (hs : 0 ≤ s) : I.IsCost (s • C) :=
  ⟨h.ref_nonneg, smul_nonneg hs h.nonneg, h.rowLE.smul s⟩

theorem isCost_sq (hi : 0 ≤ I) {v : QMat κ ι} (hv : v.RowLE I.mat) : I.IsCost v.sq :=
  ⟨hi, v.sq_nonneg, hv.mul_left _⟩

theorem pull_region_rowLE (hi : 0 ≤ I) (hw : W.mat.RowLE I.mat) (X : QMat ι κ) :
    (W.pull X).mat.RowLE (I.pull X).mat := by
  refine QMat.rowLE_iff_kernel.mpr fun x hx => ?_
  have h0 := (quad_eq_zero (pull_nonneg hi X)).mpr hx
  rw [pull_quad] at h0
  rw [mat_pull, QMat.mul_assoc, QMat.mul_assoc, hw.mul_eq_zero ((quad_eq_zero hi).mp h0),
    QMat.mul_zero]

theorem IsCost.pull (h : I.IsCost C) (X : QMat ι κ) : (I.pull X).IsCost (C.pull X) :=
  ⟨pull_nonneg h.ref_nonneg _, pull_nonneg h.nonneg _, pull_region_rowLE h.ref_nonneg h.rowLE X⟩

/-! ## Restricted orders and congruences -/

theorem TLe.pull_le (h : C.TLe W Z) {X : QMat ι κ} (hx : C.mat * X = 0) :
    W.pull X ≤ Z.pull X :=
  le_iff.mpr fun _ => by
    rw [pull_quad, pull_quad]
    exact h (by rw [← QMat.mul_assoc, hx, QMat.zero_mul])

theorem TEq.pull_eq (h : C.TEq W Z) {X : QMat ι κ} (hx : C.mat * X = 0) :
    W.pull X = Z.pull X :=
  le_antisymm (h.tle.pull_le hx) (h.symm.tle.pull_le hx)

theorem TLe.pull (h : C.TLe W Z) (hc : 0 ≤ C) (X : QMat ι κ) :
    (C.pull X).TLe (W.pull X) (Z.pull X) := by
  intro x hx
  rw [pull_quad, pull_quad]
  apply h
  apply (quad_eq_zero hc).mp
  rw [← pull_quad]
  exact (quad_eq_zero (pull_nonneg hc X)).mpr hx

theorem TEq.pull (h : C.TEq W Z) (hc : 0 ≤ C) (X : QMat ι κ) :
    (C.pull X).TEq (W.pull X) (Z.pull X) :=
  (h.tle.pull hc X).antisymm (h.symm.tle.pull hc X)

theorem pull_eq_support (hw : W.mat.RowLE I.mat) {X Y : QMat ι κ}
    (he : I.mat * X = I.mat * Y) : W.pull X = W.pull Y := by
  have h := hw.mul_eq he
  have h' := congrArg QMat.adj h
  rw [QMat.adj_mul, QMat.adj_mul, adj_mat] at h'
  exact ext (by rw [mat_pull, mat_pull, h', QMat.mul_assoc, h, ← QMat.mul_assoc])

theorem quad_eq_support (hw : W.mat.RowLE I.mat) {x y : QCol ι}
    (he : I.mat * x = I.mat * y) : W.quad x = W.quad y :=
  congrArg (fun A : HMat Unit => A.mat.tr) (pull_eq_support hw he)

/-! ## Tangent projection -/

theorem adj_tproj (I C : HMat ι) : (I.tproj C).adj = I.tproj C := by
  rw [tproj, QMat.adj_sub, QMat.adj_rowProj, QMat.adj_rowProj]

theorem IsCost.tproj_rowLE (h : I.IsCost C) : (I.tproj C).RowLE I.mat :=
  (QMat.mul_rowLE _ _).sub (h.rowLE.mul_left _)

theorem IsCost.tproj_colLE (h : I.IsCost C) : (I.tproj C).ColLE I.mat := by
  simpa only [adj_tproj, adj_mat] using h.tproj_rowLE.adj

theorem IsCost.tproj_tangent (h : I.IsCost C) : C.mat * I.tproj C = 0 := by
  rw [tproj, QMat.mul_sub, h.rowLE.mul_rowProj, QMat.mul_rowProj, sub_self]

theorem IsCost.tproj_orthogonal (h : I.IsCost C) : I.tproj C * C.mat = 0 := by
  simpa only [QMat.adj_mul, adj_tproj, adj_mat, QMat.adj_zero] using
    congrArg QMat.adj h.tproj_tangent

theorem tproj_mul_tangent (I : HMat ι) {X : QMat ι κ} (ht : C.mat * X = 0) :
    I.tproj C * X = I.mat.colProj * X := by
  have hir := I.mat.rowProj_adj
  rw [adj_mat] at hir
  rw [tproj, QMat.sub_mul, hir, QMat.rowProj, QMat.mul_assoc, ht, QMat.mul_zero, sub_zero]

theorem tproj_mul {X : QMat ι κ} (hs : X.ColLE I.mat) (ht : C.mat * X = 0) :
    I.tproj C * X = X := by
  rw [tproj_mul_tangent _ ht, hs.colProj_mul]

theorem tproj_mul_same (I : HMat ι) {X : QMat ι κ} (ht : C.mat * X = 0) :
    I.mat * (I.tproj C * X) = I.mat * X := by
  have hir := I.mat.rowProj_adj
  rw [adj_mat] at hir
  rw [tproj_mul_tangent _ ht, ← hir, ← QMat.mul_assoc, QMat.mul_rowProj]

theorem IsCost.tproj_idem (h : I.IsCost C) : I.tproj C * I.tproj C = I.tproj C :=
  tproj_mul h.tproj_colLE h.tproj_tangent

theorem IsCost.colLE_tproj (h : I.IsCost C) {X : QMat ι κ} :
    X.ColLE (I.tproj C) ↔ X.ColLE I.mat ∧ C.mat * X = 0 :=
  ⟨fun hx => ⟨hx.trans h.tproj_colLE, hx.mul_eq_zero h.tproj_tangent⟩,
   fun ⟨hs, ht⟩ => ⟨X, (tproj_mul hs ht).symm⟩⟩

theorem IsCost.disjoint_tproj (h : I.IsCost C) :
    Disjoint C.mat.rowSpace (I.tproj C).rowSpace := by
  rw [Submodule.disjoint_def]
  intro x hx hy
  have hx' := QMat.rowLE_iff_mem.mpr hx
  have hy' := QMat.rowLE_iff_mem.mpr hy
  obtain ⟨Y, hy'⟩ := hy'
  have eq : x * I.tproj C = x := by rw [hy', QMat.mul_assoc, h.tproj_idem]
  exact eq.symm.trans (hx'.mul_eq_zero h.tproj_tangent)

theorem IsCost.tproj_pinv (h : I.IsCost C) : (I.tproj C).pinv = I.tproj C :=
  QMat.IsPinv.pinv_eq (by constructor <;> simp only [h.tproj_idem, adj_tproj])

theorem IsCost.tproj_rowProj (h : I.IsCost C) : (I.tproj C).rowProj = I.tproj C := by
  rw [QMat.rowProj, h.tproj_pinv, h.tproj_idem]

theorem tproj_zero (I : HMat ι) : I.tproj 0 = I.mat.rowProj := by
  rw [tproj, mat_zero, QMat.rowProj_zero, sub_zero]

theorem tproj_self (I : HMat ι) : I.tproj I = 0 :=
  sub_self _

/-! ## Compression -/

theorem tcompress_rowLE_tproj (I C W : HMat ι) :
    (I.tcompress C W).mat.RowLE (I.tproj C) :=
  QMat.mul_rowLE _ _

theorem IsCost.tcompress_rowLE (h : I.IsCost C) (W : HMat ι) :
    (I.tcompress C W).mat.RowLE I.mat :=
  (tcompress_rowLE_tproj ..).trans h.tproj_rowLE

theorem IsCost.disjoint_tcompress (h : I.IsCost C) (W : HMat ι) :
    Disjoint C.mat.rowSpace (I.tcompress C W).mat.rowSpace :=
  h.disjoint_tproj.mono_right (tcompress_rowLE_tproj ..).space_le

theorem IsCost.tcompress_orthogonal (h : I.IsCost C) (W : HMat ι) :
    (I.tcompress C W).mat * C.mat = 0 :=
  (tcompress_rowLE_tproj ..).mul_eq_zero h.tproj_orthogonal

theorem IsCost.tcompress_idem (h : I.IsCost C) (W : HMat ι) :
    I.tcompress C (I.tcompress C W) = I.tcompress C W := by
  rw [tcompress, tcompress, ← pull_mul, h.tproj_idem]

theorem teq_tcompress (C : HMat ι) (hw : W.mat.RowLE I.mat) :
    C.TEq (I.tcompress C W) W := by
  intro x hx
  rw [tcompress, pull_quad]
  exact quad_eq_support hw (tproj_mul_same I hx)

theorem IsCost.tcompress_mono (h : I.IsCost C) (hle : C.TLe W Z) :
    I.tcompress C W ≤ I.tcompress C Z :=
  hle.pull_le h.tproj_tangent

theorem IsCost.tcompress_congr (h : I.IsCost C) (he : C.TEq W Z) :
    I.tcompress C W = I.tcompress C Z :=
  he.pull_eq h.tproj_tangent

theorem IsCost.tle_iff_tcompress (h : I.IsCost C)
    (hw : W.mat.RowLE I.mat) (hz : Z.mat.RowLE I.mat) :
    C.TLe W Z ↔ I.tcompress C W ≤ I.tcompress C Z :=
  ⟨h.tcompress_mono,
   fun hle => (teq_tcompress C hw).symm.tle.trans
     ((TLe.of_le hle).trans (teq_tcompress C hz).tle)⟩

theorem IsCost.teq_iff_tcompress (h : I.IsCost C)
    (hw : W.mat.RowLE I.mat) (hz : Z.mat.RowLE I.mat) :
    C.TEq W Z ↔ I.tcompress C W = I.tcompress C Z :=
  ⟨h.tcompress_congr, fun he => ((h.tle_iff_tcompress hw hz).mpr he.le).antisymm
    ((h.tle_iff_tcompress hz hw).mpr he.ge)⟩

theorem teq_zero_cost : (0 : HMat ι).TEq W Z ↔ W = Z := by
  constructor
  · intro h
    exact le_antisymm (le_iff.mpr fun _ => (h (by simp)).le)
      (le_iff.mpr fun _ => (h (by simp)).ge)
  · rintro rfl
    exact TEq.refl ..

theorem tcompress_zero_cost (hw : W.mat.RowLE I.mat) : I.tcompress 0 W = W :=
  teq_zero_cost.mp (teq_tcompress 0 hw)

/-! ## Tangent inverse -/

theorem mat_tinv (I C W : HMat ι) :
    (I.tinv C W).mat = (I.tcompress C W).mat.pinv := by
  rw [tinv, mat_herm, ← QMat.pinv_adj, adj_mat,
    ← two_smul ℝ, inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]

theorem tinv_rowSpace (I C W : HMat ι) :
    (I.tinv C W).mat.rowSpace = (I.tcompress C W).mat.rowSpace := by
  rw [mat_tinv, QMat.rowSpace_pinv, adj_mat]

theorem tinv_rowLE_tproj (I C W : HMat ι) :
    (I.tinv C W).mat.RowLE (I.tproj C) := by
  rw [QMat.rowLE_iff_space_le, tinv_rowSpace]
  exact (tcompress_rowLE_tproj ..).space_le

theorem tinv_colLE_tproj (I C W : HMat ι) :
    (I.tinv C W).mat.ColLE (I.tproj C) := by
  simpa only [adj_mat, adj_tproj] using (tinv_rowLE_tproj I C W).adj

theorem IsCost.tinv_rowLE (h : I.IsCost C) (W : HMat ι) :
    (I.tinv C W).mat.RowLE I.mat :=
  (tinv_rowLE_tproj ..).trans h.tproj_rowLE

theorem IsCost.tinv_colLE (h : I.IsCost C) (W : HMat ι) :
    (I.tinv C W).mat.ColLE I.mat :=
  (tinv_colLE_tproj ..).trans h.tproj_colLE

theorem IsCost.tinv_tangent (h : I.IsCost C) (W : HMat ι) :
    C.mat * (I.tinv C W).mat = 0 :=
  (tinv_colLE_tproj ..).mul_eq_zero h.tproj_tangent

theorem IsCost.tinv_orthogonal (h : I.IsCost C) (W : HMat ι) :
    (I.tinv C W).mat * C.mat = 0 :=
  (tinv_rowLE_tproj ..).mul_eq_zero h.tproj_orthogonal

theorem IsCost.tproj_mul_tinv (h : I.IsCost C) (W : HMat ι) :
    I.tproj C * (I.tinv C W).mat = (I.tinv C W).mat :=
  tproj_mul (h.tinv_colLE W) (h.tinv_tangent W)

theorem IsCost.tinv_mul_tproj (h : I.IsCost C) (W : HMat ι) :
    (I.tinv C W).mat * I.tproj C = (I.tinv C W).mat := by
  simpa only [QMat.adj_mul, adj_mat, adj_tproj] using congrArg QMat.adj (h.tproj_mul_tinv W)

theorem IsCost.tcompress_tinv (h : I.IsCost C) (W : HMat ι) :
    I.tcompress C (I.tinv C W) = I.tinv C W :=
  ext (by rw [tcompress, mat_pull, adj_tproj, h.tproj_mul_tinv, h.tinv_mul_tproj])

theorem IsCost.tinv_tinv (h : I.IsCost C) (W : HMat ι) :
    I.tinv C (I.tinv C W) = I.tcompress C W :=
  ext (by rw [mat_tinv, h.tcompress_tinv, mat_tinv, QMat.pinv_pinv])

theorem IsCost.tinv_tcompress (h : I.IsCost C) (W : HMat ι) :
    I.tinv C (I.tcompress C W) = I.tinv C W :=
  ext (by rw [mat_tinv, h.tcompress_idem, mat_tinv])

theorem IsCost.tinv_congr (h : I.IsCost C) (he : C.TEq W Z) :
    I.tinv C W = I.tinv C Z :=
  ext (by rw [mat_tinv, mat_tinv, h.tcompress_congr he])

theorem tinv_smul (I C W : HMat ι) (s : ℝ) :
    I.tinv C (s • W) = s⁻¹ • I.tinv C W := by
  apply ext
  rw [mat_tinv, mat_smul, mat_tinv, tcompress, tcompress, smul_pull,
    mat_smul, QMat.pinv_smul]

theorem tinv_zero_cost (hw : W.mat.RowLE I.mat) :
    (I.tinv 0 W).mat = W.mat.pinv := by
  rw [mat_tinv, tcompress_zero_cost hw]

/-! ## Dependence on region and cost support only -/

theorem tproj_change (hi : I.mat.rowSpace = J.mat.rowSpace)
    (hc : C.mat.rowSpace = D.mat.rowSpace) :
    I.tproj C = J.tproj D := by
  rw [tproj, tproj, QMat.rowSpace_eq_iff_proj.mp hi, QMat.rowSpace_eq_iff_proj.mp hc]

theorem tcompress_change (hi : I.mat.rowSpace = J.mat.rowSpace)
    (hc : C.mat.rowSpace = D.mat.rowSpace) (W : HMat ι) :
    I.tcompress C W = J.tcompress D W := by
  rw [tcompress, tcompress, tproj_change hi hc]

theorem tinv_change (hi : I.mat.rowSpace = J.mat.rowSpace)
    (hc : C.mat.rowSpace = D.mat.rowSpace) (W : HMat ι) :
    I.tinv C W = J.tinv D W :=
  ext (by rw [mat_tinv, mat_tinv, tcompress_change hi hc])

/-! ## Coefficient control -/

section

variable {S : Type} [SetLike S ℍ] [SubringClass S ℍ] [StarMemClass S ℍ] [InvMemClass S ℍ]
variable {R : S} {α : Type} {K : α → S} {c : ι → α}

theorem EntriesIn.tproj (hi : I.EntriesIn R) (hc : C.EntriesIn R) :
    (I.tproj C).EntriesIn R :=
  hi.mat.rowProj.sub hc.mat.rowProj

theorem EntriesIn.tcompress (hi : I.EntriesIn R) (hc : C.EntriesIn R) (hw : W.EntriesIn R) :
    (I.tcompress C W).EntriesIn R :=
  hw.pull (hi.tproj hc)

theorem EntriesIn.tinv (hi : I.EntriesIn R) (hc : C.EntriesIn R) (hw : W.EntriesIn R) :
    (I.tinv C W).EntriesIn R := by
  rw [EntriesIn, mat_tinv]
  exact (hi.tcompress hc hw).mat.pinv

theorem Graded.tproj (hi : I.Graded K c) (hc : C.Graded K c) :
    (I.tproj C).Graded K c c :=
  hi.mat.rowProj.sub hc.mat.rowProj

theorem Graded.tcompress (hi : I.Graded K c) (hc : C.Graded K c) (hw : W.Graded K c) :
    (I.tcompress C W).Graded K c :=
  hw.pull (hi.tproj hc)

theorem Graded.tinv (hi : I.Graded K c) (hc : C.Graded K c) (hw : W.Graded K c) :
    (I.tinv C W).Graded K c := by
  rw [Graded, mat_tinv]
  exact (hi.tcompress hc hw).mat.pinv

end

end OAI.NumberTheory.BSD.RADCOM.HMat
