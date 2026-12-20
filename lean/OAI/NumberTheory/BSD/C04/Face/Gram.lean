module

public import OAI.NumberTheory.BSD.C04.Face.Cap
import OAI.NumberTheory.BSD.C04.Herm.Reindex
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Tangent Gram factors on appending a wall

Work in row coordinates. Split off a wall `w` with normal `p`.
Let `N` be the old normals matrix, `T` a tangent basis after appending.
We complete both bases by one row:

* `[N,p]` is the new normals matrix;
* `[x,T]` is an old tangent basis, with `x` any old tangent row
  pairing with `p` to 1.

Then
`Gram([x,T])*Gram([N,p]) = Gram(T)*Gram(N)`.
Indeed, the matrix of pairings of `[N,x,T]` and `[N,p,T]` is block
upper-triangular with diagonal blocks `N*Nᵀ`, 1, `T*Tᵀ`.
Equate its squared determinant to the product of the two full-Gram
determinants, which each split orthogonally.

This file thus treats the normalization part of appending a wall;
one can then simply work in coordinates `[x,T]`.
-/

public section

namespace OAI.NumberTheory.BSD.Face

open Matrix

variable {ι κ σ R K : Type*} [Field K]

section GramDet
variable [StarRing K]

lemma gramDet_reindex [Finite ι] [Finite κ] [Finite σ] (U : Matrix κ ι K)
    (e : κ ≃ σ) :
    gramDet (Matrix.reindex e (.refl _) U) = gramDet U := by
  rw [gramDet, ← Herm.reindex_push, Herm.det_reindex, gramDet]

variable [TrivialStar K] [Fintype ι] [Fintype κ] [Fintype σ]

lemma gramDet_mul_gramDet [DecidableEq κ] (U V : Matrix κ ι K)
    (h : Nat.card κ = Nat.card ι) :
    gramDet U * gramDet V = (U * Vᵀ).det ^ 2 := by
  obtain ⟨e⟩ := Finite.card_eq.mp h
  have aux (A B : Matrix κ ι K) :
      (A * Bᵀ).det = (A.submatrix id e).det * (B.submatrix id e).det := by
    have eq : A.submatrix id e * (B.submatrix id e)ᵀ = A * Bᵀ :=
      submatrix_mul_equiv A Bᵀ id e id
    rw [← eq, det_mul, det_transpose]
  rw [gramDet_eq, gramDet_eq, aux U U, aux V V, aux U V]
  ring

private lemma gramDet_fromRows (U : Matrix κ ι K) (V : Matrix σ ι K) (h : V * Uᵀ = 0) :
    gramDet (U.fromRows V) = gramDet U * gramDet V := by
  classical
  rw [gramDet_eq, gramDet_eq, gramDet_eq, transpose_fromRows, fromRows_mul_fromCols, h,
      det_fromBlocks_zero₂₁]

omit [TrivialStar K] in
private lemma gramDet_assoc {τ : Type*} [Fintype τ] (N : Matrix κ ι K)
    (P : Matrix σ ι K) (T : Matrix τ ι K) :
    gramDet (N.fromRows (P.fromRows T)) = gramDet ((N.fromRows P).fromRows T) := by
  rw [← gramDet_reindex _ (Equiv.sumAssoc κ σ τ)]
  congr 1
  ext (i|i) j
  · rfl
  · cases i <;> rfl

private lemma gramDet_step {τ : Type*} [Fintype τ]
    (N : Matrix σ ι K) (T : Matrix κ ι K) (P X : Matrix τ ι K)
    [DecidableEq τ]
    (hc : Nat.card (σ ⊕ τ ⊕ κ) = Nat.card ι)
    (hnt : T * Nᵀ = 0) (hpt : T * Pᵀ = 0) (hnx : X * Nᵀ = 0) (hpx : X * Pᵀ = 1)
    (hn : gramDet N ≠ 0) (ht : gramDet T ≠ 0) :
    gramDet (X.fromRows T) * gramDet (N.fromRows P) = gramDet T * gramDet N := by
  classical
  have hl : (X.fromRows T) * Nᵀ = 0 := by rw [fromRows_mul, hnx, hnt, fromRows_zero]
  have hr : T * (N.fromRows P)ᵀ = 0 := by
    rw [transpose_fromRows, mul_fromCols, hnt, hpt, fromCols_zero]
  have h := gramDet_mul_gramDet (N.fromRows (X.fromRows T)) (N.fromRows (P.fromRows T)) hc
  rw [gramDet_fromRows _ _ hl, gramDet_assoc, gramDet_fromRows _ _ hr,
      transpose_fromRows, fromRows_mul_fromCols, hl, det_fromBlocks_zero₂₁,
      transpose_fromRows, fromRows_mul_fromCols, hpt, hpx, det_fromBlocks_zero₂₁,
      det_one, one_mul, ← gramDet_eq, ← gramDet_eq] at h
  apply mul_left_cancel₀ (mul_ne_zero ht hn)
  simpa only [sq, mul_assoc, mul_left_comm, mul_comm] using h

end GramDet


variable [Zero R] [LinearOrder R]

private lemma gramDet_normals_add [Finite ι] [StarRing K]
    {F : Face ι R} {w} (hw : F.Free w) {s} (hs : 0 < s) :
    gramDet ((F.add w s).normals K) =
      gramDet ((F.normals K).fromRows (replicateRow Unit (w.col.vec K))) := by
  let f : F.support ⊕ Unit → (F.add w s).support :=
    Sum.elim (fun i => ⟨i.1, (hw.mem_support_add hs).mpr (.inr i.2)⟩)
      (fun _ => ⟨w,(hw.mem_support_add hs).mpr (.inl rfl)⟩)
  have hf : Function.Bijective f := by
    constructor
    · rintro (⟨i,hi⟩ | ⟨⟩) (⟨j,hj⟩ | ⟨⟩) h
      · obtain rfl : i = j := congrArg Subtype.val h; rfl
      · obtain rfl : i = w := congrArg Subtype.val h; exact (hw.notMem hi).elim
      · obtain rfl : w = j := congrArg Subtype.val h; exact (hw.notMem hj).elim
      · rfl
    · rintro ⟨i,hi⟩
      rcases (hw.mem_support_add hs).mp hi with rfl | hi'
      · exact ⟨.inr (),rfl⟩
      · exact ⟨.inl ⟨i,hi'⟩,rfl⟩
  rw [← gramDet_reindex _ (Equiv.ofBijective f hf).symm]
  congr 1
  ext (i|i) j <;> rfl


private lemma row_indep_more [Fintype ι] [Finite κ] {T : Matrix κ ι K} {x p : ι → K}
    (h : LinearIndependent K T.row) (ht : T *ᵥ p = 0) (hx : x ⬝ᵥ p = 1) :
    LinearIndependent K ((replicateRow Unit x).fromRows T).row := by
  rw [row_indep_iff] at h ⊢
  intro v
  obtain ⟨y,hy⟩ := h (v ∘ Sum.inr)
  use y + (v (.inl ()) - x ⬝ᵥ y) • p
  rw [fromRows_mulVec, T.mulVec_add, hy, mulVec_smul, ht, smul_zero, _root_.add_zero]
  ext (u|i)
  · cases u
    change x ⬝ᵥ _ = _
    rw [dotProduct_add, dotProduct_smul, hx, smul_eq_mul, mul_one, add_sub_cancel]
  · rfl


variable [Fintype ι] [Finite κ] [CharZero K] [StarRing K] [TrivialStar K]

/-- Adjoining one tangent row. Also controls the Gram factors. -/
lemma Free.extend_tangent [DecidableEq κ]
    {F : Face ι R} {w} (hw : F.Free w) {s} (hs : 0 < s)
    {T : Matrix κ ι K} (ht : (F.add w s).IsTangent T)
    (hn : gramDet (F.normals K) ≠ 0) (ht' : gramDet T ≠ 0) :
    ∃ U : Matrix (Unit ⊕ κ) ι K,
      F.IsTangent U ∧ U.submatrix Sum.inr id = T ∧
      U *ᵥ w.col.vec K = Pi.single (.inl ()) 1 ∧
      gramDet U * gramDet ((F.add w s).normals K) = gramDet T * gramDet (F.normals K) := by
  classical
  let := Fintype.ofFinite κ
  have hw' := (hw.mem_support_add hs).mpr (.inl rfl)
  have hsub := (F.subset_add w s).support
  have htw := ht.orth w hw'
  obtain ⟨x,hx⟩ := row_indep_iff.mp ((F.add w s).normals_indep K)
    (fun i => if i.1 = w then 1 else 0)
  have hxw : x ⬝ᵥ w.col.vec K = 1 := by
    rw [dotProduct_comm]; exact (congrFun hx ⟨w,hw'⟩).trans (ite_eq_left rfl)
  have hxn (v) (hv : v ∈ F.support) : x ⬝ᵥ v.col.vec K = 0 := by
    rw [dotProduct_comm]
    exact (congrFun hx ⟨v,hsub hv⟩).trans (ite_eq_right (by change v ≠ w; rintro rfl; exact hw.notMem hv))
  have hc : Nat.card (Unit ⊕ κ) = F.dim := by
    rw [Nat.card_sum, ht.card, Nat.card_unique, Nat.add_comm, hw.dim_add hs]
  refine ⟨(replicateRow Unit x).fromRows T,
    (isTangent_iff ..).mpr ⟨row_indep_more ht.indep htw hxw, ?_, hc⟩, rfl, ?_, ?_⟩
  · intro v hv
    ext (u|i)
    · exact hxn v hv
    · exact congrFun (ht.orth v (hsub hv)) i
  · ext (u|i)
    · cases u
      rw [Pi.single_eq_same]
      exact hxw
    · rw [Pi.single_eq_of_ne (by simp)]
      exact congrFun htw i
  · rw [gramDet_normals_add hw hs]
    refine gramDet_step _ _ _ _ ?_ ?_ ?_ ?_ ?_ hn ht'
    · rw [Nat.card_sum, hc, Nat.card_eq_finsetCard, Nat.add_comm, F.dim_add_card]
    · ext i v; exact congrFun (ht.orth v.1 (hsub v.2)) i
    · ext i u; exact congrFun htw i
    · ext u v; exact hxn v.1 v.2
    · ext ⟨⟩ ⟨⟩; rw [one_apply_eq]; exact hxw

end OAI.NumberTheory.BSD.Face
