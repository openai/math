module
public import OAI.NumberTheory.BSD.RADCOM.HMat.Complex
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Width
import OAI.NumberTheory.BSD.RADCOM.QMat.Coords

/-!
# Elementary moves on integral width matrices

Matrix ingredients for Euler characteristic induction:

* The determinant changes by the smaller determinant on incrementing
  one diagonal entry.
* We can reach the zero matrix by diagonal steps and integral involutions:
  shift a diagonal to 1, shear to isolate it, then shift it to 0.
-/

open scoped Quaternion Matrix

namespace OAI.NumberTheory.BSD.RADCOM.RRAux

open QMat

variable {ι : Type}

section Det

open Matrix

private theorem det_row [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (j : ι) (h : ∀ i, i ≠ j → M j i = 0) :
    M.det = M j j * (M.submatrix (Subtype.val : {i // i ≠ j} → ι) Subtype.val).det := by
  let l : {i // i = j} → ι := Subtype.val
  let r : {i // i ≠ j} → ι := Subtype.val
  let e := Equiv.sumCompl (· = j)
  have H : M.submatrix e e =
      fromBlocks (M.submatrix l l) 0 (M.submatrix r l) (M.submatrix r r) := by
    apply Matrix.ext
    rintro (i|i) (k|k)
    · rfl
    · change M i.val k.val = 0
      rw [i.prop]
      exact h _ k.prop
    · rfl
    · rfl
  rw [← det_submatrix_equiv_self e, H, det_fromBlocks_zero₁₂,
    det_eq_elem_of_subsingleton (M.submatrix l l) ⟨j,rfl⟩]
  rfl

private theorem det_step [Fintype ι] [DecidableEq ι] (j : ι) (M N : Matrix ι ι ℂ)
    (h : ∀ i k, N i k = M i k + if i = j ∧ k = j then 1 else 0) :
    N.det = M.det + (N.submatrix (Subtype.val : {i // i ≠ j} → ι) Subtype.val).det := by
  let u : ι → ℂ := fun k => if k = j then 1 else 0
  have L : N = M.updateRow j (M j + u) := by
    refine Matrix.ext fun i k => ?_
    rw [h]
    by_cases hi : i = j
    · subst i; simp [u]
    · rw [updateRow_ne hi]
      simp [hi]
  have R : (M.updateRow j u).submatrix
      (Subtype.val : {i // i ≠ j} → ι) (Subtype.val : {i // i ≠ j} → ι) =
      N.submatrix Subtype.val Subtype.val := by
    refine Matrix.ext fun i k => ?_
    rw [submatrix_apply, submatrix_apply, updateRow_ne i.prop, h]
    simp [i.prop]
  have hx : (M.updateRow j u) j j = 1 := by rw [updateRow_self]; simp [u]
  have hz : ∀ i, i ≠ j → (M.updateRow j u) j i = 0 := by
    intro i hi
    rw [updateRow_self]
    simp [u, hi]
  conv_lhs => rw [L]
  rw [det_updateRow_add, updateRow_eq_self, det_row _ j hz, hx, R, _root_.one_mul]

private theorem row_sq_apply [DecidableEq ι] (j i k : ι) :
    (unitRow j).sq i k = if i = j ∧ k = j then 1 else 0 := by
  rw [HMat.mat_sq, adj_unitRow, unitCol_mul_unitRow, QMat.single_apply]

public theorem complexDet_step [Finite ι] (W : HMat ι) (j : ι) :
    (W + (unitRow j).sq).complexDet = W.complexDet +
      ((W + (unitRow j).sq).select (Subtype.val : {i // i ≠ j} → ι)).complexDet := by
  classical
  let := Fintype.ofFinite ι
  have hsel (V : HMat ι) :
      (V.select (Subtype.val : {i // i ≠ j} → ι)).mat.complex =
        V.mat.complex.submatrix Subtype.val Subtype.val := by
    apply Matrix.ext
    intro i k
    simp
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add, HMat.complexDet_eq, HMat.complexDet_eq,
    HMat.complexDet_eq, hsel]
  refine det_step _ _ _ (fun i k => ?_)
  rw [HMat.mat_add, complex_add, Matrix.add_apply, complex_apply (unitRow j).sq.mat,
    row_sq_apply]
  split <;> rfl

end Det

section Integral

variable {g : Prop} {c : ι → Color}

private theorem re_int {d : Color} {x : ℍ} (h : x ∈ d.intCoeff g) :
    ∃ n : ℤ, (n : ℝ) = x.re := by
  have hy : x ∈ qIntI := by
    cases d with
    | E => exact qInt_le _ h
    | M =>
      by_cases hg : g
      · rwa [Color.intCoeff_M hg] at h
      · rw [Color.intCoeff_of_not hg] at h
        exact qInt_le _ h
  obtain ⟨n,m,rfl⟩ := mem_qIntI.mp hy
  exact ⟨n, by simp⟩

public theorem diagonal_int {W : HMat ι} (h : W.Integral g c) (j : ι) :
    ∃ n : ℤ, (n : ℝ) = W.diagonal j :=
  re_int (h.mem j j)

public theorem sq_integral (j : ι) : (unitRow j).sq.Integral g c :=
  (Graded.unitRow _).sq

private theorem zsq_zero {j k : ι} (h : k ≠ j) (n : ℤ) :
    (n • (unitRow j).sq).mat * unitCol k = 0 := by
  classical
  rw [HMat.mat_int_smul, ← Int.cast_smul_eq_zsmul ℝ, QMat.smul_mul,
    HMat.mat_sq, QMat.mul_assoc, unitRow_mul_unitCol, ite_eq_right (Ne.symm h),
    QMat.mul_zero, smul_zero]

private theorem sq_zero {j k : ι} (h : k ≠ j) :
    (unitRow j).sq.mat * unitCol k = 0 := by
  simpa only [one_smul] using zsq_zero h 1

private theorem shift_pivot {W : HMat ι} (h : W.Integral g c) (j : ι) :
    ∃ n : ℤ, (W + n • (unitRow j).sq) j j = 1 := by
  classical
  obtain ⟨n,hn⟩ := diagonal_int h j
  refine ⟨1-n, ?_⟩
  rw [HMat.mat_add, HMat.mat_int_smul, add_apply, zsmul_apply, row_sq_apply,
    ← W.coe_diagonal, ← hn]
  have hn' : ((n : ℝ) : ℍ) = (n : ℍ) := map_intCast (algebraMap ℝ ℍ) n
  simp [hn', add_sub_cancel]

variable [Finite ι]

private theorem isolate {W : HMat ι} (h : W.Integral g c) (j : ι) (hj : W j j = 1) :
    ∃ B : QMat ι ι, B.Integral g c c ∧ B * B = 1 ∧
      ((W.pull B) - (unitRow j).sq).mat * unitCol j = 0 ∧
      ∀ k ≠ j, W.mat * unitCol k = 0 → ((W.pull B) - (unitRow j).sq).mat * unitCol k = 0 := by
  classical
  let r := unitRow j * W.mat
  have hp : r * unitCol j = 1 := by
    rw [show r = unitRow j * W.mat from rfl, ← scalar_entry, hj, scalar_one]
  let B := 1 - unitCol j * (unitRow j + r)
  have hB : B.Integral g c c :=
    Graded.one.sub ((Graded.unitCol j).mul
      ((Graded.unitRow j).add ((Graded.unitRow j).mul h.mat)))
  have hb : B * unitCol j = -unitCol j := by
    dsimp only [B]
    rw [QMat.sub_mul, QMat.one_mul, QMat.mul_assoc, QMat.add_mul, hp,
      unitRow_mul_unitCol_self, QMat.mul_add, QMat.mul_one]
    abel
  refine ⟨B, hB, ?_, ?_, ?_⟩
  · calc
      B * B = B - B * unitCol j * (unitRow j + r) := by
        rw [QMat.mul_assoc]
        simpa only [QMat.mul_one] using QMat.mul_sub B 1 (unitCol j * (unitRow j + r))
      _ = 1 := by
        rw [hb, QMat.neg_mul]
        dsimp only [B]
        abel
  · have hr : r * B = -unitRow j := by
      dsimp only [B]
      rw [QMat.mul_sub, QMat.mul_one, ← QMat.mul_assoc, hp, QMat.one_mul]
      abel
    have ha := congrArg QMat.adj hr
    dsimp only [r] at ha
    rw [adj_mul, adj_mul, W.adj_mat, adj_neg, adj_unitRow, ← QMat.mul_assoc] at ha
    rw [HMat.mat_sub, QMat.sub_mul, HMat.mat_pull, QMat.mul_assoc, hb, QMat.mul_neg,
      ha, HMat.mat_sq, QMat.mul_assoc, unitRow_mul_unitCol_self, QMat.mul_one,
      adj_unitRow, neg_neg, sub_self]
  · intro k hk hz
    have hr : r * unitCol k = 0 := by
      rw [show r = unitRow j * W.mat from rfl, QMat.mul_assoc, hz, QMat.mul_zero]
    have hk' : B * unitCol k = unitCol k := by
      dsimp only [B]
      rw [QMat.sub_mul, QMat.one_mul, QMat.mul_assoc, QMat.add_mul, hr,
        unitRow_mul_unitCol, ite_eq_right (Ne.symm hk), add_zero, QMat.mul_zero, sub_zero]
    rw [HMat.mat_sub, QMat.sub_mul, sq_zero hk, sub_zero, HMat.mat_pull,
      QMat.mul_assoc, hk', QMat.mul_assoc, hz, QMat.mul_zero]

/-- Induction on integral width matrices: diagonal steps and involutions suffice. -/
public theorem integral_induction (P : HMat ι → Prop)
    (zero : P 0)
    (step : ∀ W : HMat ι, W.Integral g c → ∀ j : ι, P W ↔ P (W + (unitRow j).sq))
    (move : ∀ W : HMat ι, W.Integral g c → ∀ B : QMat ι ι,
      B.Integral g c c → B * B = 1 → P (W.pull B) → P W)
    (W : HMat ι) (hW : W.Integral g c) : P W := by
  classical
  let := Fintype.ofFinite ι
  have steps (V : HMat ι) (h : V.Integral g c) (j : ι) (n : ℤ) :
      P V ↔ P (V + n • (unitRow j).sq) := by
    have s (m : ℤ) : P (V + m • (unitRow j).sq) ↔
        P (V + (m+1) • (unitRow j).sq) := by
      rw [add_smul, one_smul, ← add_assoc]
      exact step _ (h.add ((sq_integral j).zsmul _)) _
    induction n using Int.induction_on with
    | zero => simp
    | succ i ih => exact ih.trans (s _)
    | pred i ih =>
      refine ih.trans ?_
      simpa only [sub_add_cancel] using (s (-(i:ℤ)-1)).symm
  suffices ∀ s : Finset ι, ∀ V : HMat ι, V.Integral g c →
      (∀ k ∉ s, V.mat * unitCol k = 0) → P V from
    this Finset.univ W hW (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro V _ hz
    have : V = 0 := HMat.ext <| ext_col fun k => by rw [hz k (by simp), HMat.mat_zero, QMat.zero_mul]
    rwa [this]
  | @insert j s _ ih =>
    intro V h hz
    obtain ⟨n, hp⟩ := shift_pivot h j
    apply (steps V h j n).mpr
    let X := V + n • (unitRow j).sq
    have hx : X.Integral g c := h.add ((sq_integral j).zsmul _)
    obtain ⟨B,hB,hbb,hj,ho⟩ := isolate hx j hp
    apply move X hx B hB hbb
    have hy := (hx.pull hB).sub (sq_integral j)
    rw [← sub_add_cancel (X.pull B) (unitRow j).sq, ← step _ hy]
    apply ih _ hy
    intro k hk
    by_cases he : k = j
    · subst k; exact hj
    apply ho k he
    dsimp only [X]
    rw [HMat.mat_add, QMat.add_mul, hz k (by simp [he,hk]), zsq_zero he, add_zero]

public theorem complexDet_move (W : HMat ι) {B : QMat ι ι}
    (h : B.Integral g c c) (hbb : B * B = 1) :
    (W.pull B).complexDet = W.complexDet := by
  have hc : B.EntriesIn qComplex := h.coeff.tint.entriesIn Color.tintCoeff_le_qComplex
  have hv : B.vol = 1 := by
    rw [vol_complex hc, pow_two, ← norm_mul, ← complexDet_mul_of_left hc,
      hbb, complexDet_one, norm_one]
  rw [HMat.complexDet_pull _ hc, hv, _root_.mul_one]

public theorem complexDet_zero [Nonempty ι] : (0 : HMat ι).complexDet = 0 := by
  classical
  let := Fintype.ofFinite ι
  apply Complex.ofReal_injective
  rw [HMat.complexDet_eq, HMat.mat_zero, complex_zero, Matrix.det_zero, Complex.ofReal_zero]

public theorem complexDet_empty [IsEmpty ι] (W : HMat ι) : W.complexDet = 1 := by
  have : W = 1 := HMat.ext_apply fun i => isEmptyElim i
  rw [this, HMat.complexDet_one]

end Integral

end OAI.NumberTheory.BSD.RADCOM.RRAux
