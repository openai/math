module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.Tensor
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Direct sums of twisted bundles
-/

@[expose] public section
noncomputable section
open CategoryTheory OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry.Scheme
namespace TB
open Matrix Function
variable {X Y Z : Scheme.{0}}
variable {i j k : Type} [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j]
  [Fintype k] [DecidableEq k]

variable {l : Type} [Fintype l] [DecidableEq l]
variable (A : X.TB i) (B : X.TB j) (C : X.TB k) (D : X.TB l)

lemma _root_.Matrix.IsEquiv.fromBlocks {R : Type*} [CommRing R]
    {F : Matrix k i R} {G : Matrix l j R} (hF : F.IsEquiv) (hG : G.IsEquiv) :
    (fromBlocks F 0 0 G).IsEquiv := by
  obtain ⟨U,a,b⟩ := hF.exists_inv
  obtain ⟨V,c,d⟩ := hG.exists_inv
  apply IsEquiv.of_inverse (Matrix.fromBlocks U 0 0 V)
  · simp [fromBlocks_multiply,a,c,fromBlocks_one]
  · simp [fromBlocks_multiply,b,d,fromBlocks_one]

def sum : X.TB (i ⊕ j) := ⟨fromBlocks A.mat 0 0 B.mat,A.equiv.fromBlocks B.equiv⟩

@[simp] lemma mat_sum : (A.sum B).mat = fromBlocks A.mat 0 0 B.mat := rfl

@[simp] lemma sum_one_one : (1 : X.TB i).sum (1 : X.TB j) = 1 :=
  ext fromBlocks_one

@[simp] lemma pull_sum (f : Y ⟶ X) : (A.sum B).pull f = (A.pull f).sum (B.pull f) :=
  ext (by simp [fromBlocks_map])

lemma tw_sum (L) : (A.sum B).tw L = (A.tw L).sum (B.tw L) :=
  ext (by simp [fromBlocks_smul])

@[simp] lemma dual_sum : (A.sum B).dual = A.dual.sum B.dual := by
  apply ext
  have h : (A.sum B).mat⁻¹ = fromBlocks A.mat⁻¹ 0 0 B.mat⁻¹ :=
    inv_eq_left_inv (by simp [fromBlocks_multiply,A.equiv.inv_mul,B.equiv.inv_mul,fromBlocks_one])
  rw [mat_dual,h,fromBlocks_transpose,transpose_zero,transpose_zero]
  rfl

@[simp] lemma det_sum : (A.sum B).det = A.det * B.det :=
  TL.ext (by simp [det_fromBlocks_zero₂₁])

variable {A B C D} {g : X.Gerb}

lemma charge_sum : (A.sum B).Charge g ↔ A.Charge g ∧ B.Charge g := by
  simp [Charge,fromBlocks_map,fromBlocks_multiply,fromBlocks_smul]

lemma Charge.sum (hA : A.Charge g) (hB : B.Charge g) : (A.sum B).Charge g :=
  charge_sum.mpr ⟨hA,hB⟩

lemma Neutral.sum (hA : A.Neutral) (hB : B.Neutral) : (A.sum B).Neutral :=
  Charge.sum hA hB

lemma reg_sum {s} :
    (A.sum B).Reg s ↔ A.Reg (s ∘ Sum.inl) ∧ B.Reg (s ∘ Sum.inr) := by
  rw [Reg,mat_sum,fromBlocks_mulVec,zero_mulVec,zero_mulVec,add_zero,zero_add]
  simp only [Reg,funext_iff,Sum.forall]
  rfl

lemma Reg.elim {s t} (hs : A.Reg s) (ht : B.Reg t) :
    (A.sum B).Reg (Sum.elim s t) := reg_sum.mpr ⟨hs,ht⟩

lemma hom_fromCols {F G} :
    (A.sum B).Hom C (fromCols F G) ↔ A.Hom C F ∧ B.Hom C G := by
  rw [Hom,fromCols_map,fromCols_map,mat_sum,fromCols_mul_fromBlocks,mul_fromCols,fromCols_ext_iff]
  simp [Hom]

lemma hom_fromRows {F G} :
    C.Hom (A.sum B) (fromRows F G) ↔ C.Hom A F ∧ C.Hom B G := by
  rw [Hom,fromRows_map,fromRows_map,mat_sum,fromBlocks_mul_fromRows,fromRows_mul,fromRows_ext_iff]
  simp [Hom]

lemma hom_sum_left {F} :
    (A.sum B).Hom C F ↔ A.Hom C F.toCols₁ ∧ B.Hom C F.toCols₂ := by
  rw [← hom_fromCols,fromCols_toCols]

lemma hom_sum_right {F} :
    C.Hom (A.sum B) F ↔ C.Hom A F.toRows₁ ∧ C.Hom B F.toRows₂ := by
  rw [← hom_fromRows,fromRows_toRows]

lemma Hom.fromCols {F G} (hF : A.Hom C F) (hG : B.Hom C G) :
    (A.sum B).Hom C (fromCols F G) :=
  hom_fromCols.mpr ⟨hF,hG⟩

lemma Hom.fromRows {F G} (hF : C.Hom A F) (hG : C.Hom B G) :
    C.Hom (A.sum B) (fromRows F G) :=
  hom_fromRows.mpr ⟨hF,hG⟩

lemma hom_fromBlocks {F G H I} :
    (A.sum B).Hom (C.sum D) (fromBlocks F G H I) ↔
    A.Hom C F ∧ B.Hom C G ∧ A.Hom D H ∧ B.Hom D I := by
  rw [← fromRows_fromCols_eq_fromBlocks,hom_fromRows,hom_fromCols,hom_fromCols,and_assoc]

lemma Iso.sum {F G} (hF : A.Iso C F) (hG : B.Iso D G) :
    (A.sum B).Iso (C.sum D) (fromBlocks F 0 0 G) :=
  ⟨hom_fromBlocks.mpr ⟨hF.hom, hom_zero .., hom_zero .., hG.hom⟩, hF.equiv.fromBlocks hG.equiv⟩

lemma Frame.sum {F G} (hF : A.Frame F) (hG : B.Frame G) :
    (A.sum B).Frame (fromBlocks F 0 0 G) := by
  simpa using Iso.sum hF hG

lemma Isomorphic.sum (hA : A.Isomorphic C) (hB : B.Isomorphic D) :
    (A.sum B).Isomorphic (C.sum D) :=
  let ⟨_,hA⟩ := hA; let ⟨_,hB⟩ := hB
  (hA.sum hB).isomorphic

variable (A B C)

lemma hom_inl : A.Hom (A.sum B) (fromRows 1 0) :=
  A.hom_id.fromRows (hom_zero ..)

lemma hom_inr : B.Hom (A.sum B) (fromRows 0 1) :=
  (hom_zero ..).fromRows B.hom_id

lemma hom_fst : (A.sum B).Hom A (fromCols 1 0) :=
  A.hom_id.fromCols (hom_zero ..)

lemma hom_snd : (A.sum B).Hom B (fromCols 0 1) :=
  (hom_zero ..).fromCols B.hom_id

lemma reindex_sum_comm :
    (A.sum B).reindex (Equiv.sumComm ..) = B.sum A := by
  refine ext (Matrix.ext fun x y ↦ ?_)
  cases x <;> cases y <;> rfl

lemma reindex_sum_assoc :
    ((A.sum B).sum C).reindex (Equiv.sumAssoc ..) = A.sum (B.sum C) := by
  apply ext
  apply Matrix.ext
  rintro (_ | _ | _) (_ | _ | _) <;> rfl

lemma reindex_sum_tensor :
    ((A.sum B).tensor C).reindex (Equiv.sumProdDistrib ..) =
      (A.tensor C).sum (B.tensor C) := by
  apply ext
  simp only [mat_tensor,mat_sum,mat_reindex]
  ext (x|x) (y|y) <;> simp

lemma reindex_tensor_sum :
    (A.tensor (B.sum C)).reindex (Equiv.prodSumDistrib ..) =
      (A.tensor B).sum (A.tensor C) := by
  apply ext
  simp only [mat_tensor,mat_sum,mat_reindex]
  ext (x|x) (y|y) <;> simp

lemma sum_comm : (A.sum B).Isomorphic (B.sum A) :=
  isomorphic_of_reindex _ (reindex_sum_comm ..)

lemma sum_assoc : ((A.sum B).sum C).Isomorphic (A.sum (B.sum C)) :=
  isomorphic_of_reindex _ (reindex_sum_assoc ..)

lemma sum_tensor : ((A.sum B).tensor C).Isomorphic ((A.tensor C).sum (B.tensor C)) :=
  isomorphic_of_reindex _ (reindex_sum_tensor ..)

lemma tensor_sum : (A.tensor (B.sum C)).Isomorphic ((A.tensor B).sum (A.tensor C)) :=
  isomorphic_of_reindex _ (reindex_tensor_sum ..)

end TB

namespace TB
open Matrix Function
variable {X Y : Scheme.{0}}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {i j : ι → Type} [∀ a, Fintype (i a)] [∀ a, DecidableEq (i a)]
  [∀ a, Fintype (j a)] [∀ a, DecidableEq (j a)]
variable {k : Type} [Fintype k] [DecidableEq k]

lemma _root_.Matrix.isEquiv_blockDiagonal' {R : Type*} [CommRing R]
    {F : ∀ a, Matrix (j a) (i a) R} (h : ∀ a, (F a).IsEquiv) :
    (blockDiagonal' F).IsEquiv := by
  choose G h₁ h₂ using fun a ↦ (h a).exists_inv
  apply IsEquiv.of_inverse (blockDiagonal' G)
  · rw [← blockDiagonal'_mul]
    simp only [h₁]
    exact blockDiagonal'_one
  · rw [← blockDiagonal'_mul]
    simp only [h₂]
    exact blockDiagonal'_one

variable (A : ∀ a, X.TB (i a)) (B : ∀ a, X.TB (j a)) (C : X.TB k)

def dsum : X.TB (Sigma i) :=
  ⟨blockDiagonal' fun a ↦ (A a).mat,isEquiv_blockDiagonal' fun a ↦ (A a).equiv⟩

@[simp] lemma mat_dsum : (dsum A).mat = blockDiagonal' fun a ↦ (A a).mat := rfl

@[simp] lemma dsum_one : dsum (fun a ↦ (1 : X.TB (i a))) = 1 :=
  ext blockDiagonal'_one

@[simp] lemma pull_dsum (f : Y ⟶ X) :
    (dsum A).pull f = dsum (fun a ↦ (A a).pull f) :=
  ext (blockDiagonal'_map (fun a ↦ (A a).mat) f.r1 (map_zero _))

lemma tw_dsum (L) : (dsum A).tw L = dsum (fun a ↦ (A a).tw L) :=
  ext (blockDiagonal'_smul L.mat (fun a ↦ (A a).mat)).symm

@[simp] lemma dual_dsum : (dsum A).dual = dsum (fun a ↦ (A a).dual) := by
  have h : (dsum A).mat⁻¹ = blockDiagonal' (fun a ↦ (A a).mat⁻¹) := by
    apply inv_eq_left_inv
    rw [mat_dsum,← blockDiagonal'_mul]
    simp only [fun a ↦ (A a).equiv.inv_mul]
    exact blockDiagonal'_one
  exact ext (by rw [mat_dual,h,blockDiagonal'_transpose]; rfl)

lemma charge_dsum {g} : (dsum A).Charge g ↔ ∀ a, (A a).Charge g := by
  rw [Charge,mat_dsum,blockDiagonal'_map _ _ (map_zero _),
    blockDiagonal'_map _ _ (map_zero _),blockDiagonal'_map _ _ (map_zero _),
    ← blockDiagonal'_mul,← blockDiagonal'_smul,blockDiagonal'_inj,funext_iff]
  rfl

lemma neutral_dsum : (dsum A).Neutral ↔ ∀ a, (A a).Neutral := charge_dsum A

omit [∀ a, DecidableEq (i a)] [∀ a, Fintype (j a)] [∀ a, DecidableEq (j a)] in
lemma _root_.Matrix.blockDiagonal'_mulVec_apply {R : Type*} [CommRing R]
    (F : ∀ a, Matrix (j a) (i a) R) (s : Sigma i → R) (a : ι) (x : j a) :
    (blockDiagonal' F *ᵥ s) ⟨a,x⟩ = (F a *ᵥ (s ∘ Sigma.mk a)) x := by
  rw [mulVec_apply_eq_sum,Fintype.sum_sigma,Finset.sum_eq_single a]
  · simp only [blockDiagonal'_apply_eq,mulVec_apply_eq_sum,Function.comp_apply]
  · intro b _ h; simp only [blockDiagonal'_apply_ne _ _ _ (Ne.symm h),zero_mul,Finset.sum_const_zero]
  · simp

variable {A B C}

lemma reg_dsum {s} :
    (dsum A).Reg s ↔ ∀ a, (A a).Reg (s ∘ Sigma.mk a) := by
  simp only [Reg,mat_dsum,funext_iff,Sigma.forall,blockDiagonal'_mulVec_apply]
  rfl

lemma hom_dsum_right {F} :
    C.Hom (dsum A) F ↔ ∀ a, C.Hom (A a) (F.submatrix (Sigma.mk a) id) := by
  simp only [Hom,mat_dsum,← Matrix.ext_iff,Sigma.forall]
  refine forall_congr' fun a ↦ forall_congr' fun x ↦ forall_congr' fun y ↦ ?_
  change (_ = (blockDiagonal' _ *ᵥ (F.map X.v0).col y) ⟨a,x⟩) ↔ _
  rw [blockDiagonal'_mulVec_apply]; rfl

lemma hom_dual_iff {l : Type} [Fintype l] [DecidableEq l] {D : X.TB l} {F} :
    C.Hom D F ↔ D.dual.Hom C.dual Fᵀ :=
  ⟨Hom.dual,fun h ↦ by simpa using h.dual⟩

lemma hom_dsum_left {F} :
    (dsum A).Hom C F ↔ ∀ a, (A a).Hom C (F.submatrix id (Sigma.mk a)) := by
  rw [hom_dual_iff,dual_dsum,hom_dsum_right]
  exact forall_congr' fun a ↦ hom_dual_iff.symm

lemma hom_dsum_pr (A : ∀ a, X.TB (i a)) (a : ι) :
    (dsum A).Hom (A a) ((1 : Matrix (Sigma i) (Sigma i) X.R0).submatrix (Sigma.mk a) id) :=
  hom_dsum_right.mp (dsum A).hom_id a

lemma hom_dsum_in (A : ∀ a, X.TB (i a)) (a : ι) :
    (A a).Hom (dsum A) ((1 : Matrix (Sigma i) (Sigma i) X.R0).submatrix id (Sigma.mk a)) :=
  hom_dsum_left.mp (dsum A).hom_id a

lemma hom_dsum {F} :
    (dsum A).Hom (dsum B) (blockDiagonal' F) ↔ ∀ a, (A a).Hom (B a) (F a) := by
  rw [Hom,mat_dsum,mat_dsum,blockDiagonal'_map _ _ (map_zero _),
      blockDiagonal'_map _ _ (map_zero _),← blockDiagonal'_mul,← blockDiagonal'_mul,
      blockDiagonal'_inj,funext_iff]
  rfl

lemma iso_dsum {F : ∀ a, Matrix (j a) (i a) X.R0} (h : ∀ a, (A a).Iso (B a) (F a)) :
    (dsum A).Iso (dsum B) (blockDiagonal' F) :=
  ⟨hom_dsum.mpr (fun a ↦ (h a).hom),isEquiv_blockDiagonal' fun a ↦ (h a).equiv⟩

lemma isomorphic_dsum (h : ∀ a, (A a).Isomorphic (B a)) :
    (dsum A).Isomorphic (dsum B) := by
  choose F hF using h
  exact (iso_dsum hF).isomorphic

lemma frame_dsum {F : ∀ a, Matrix (i a) (i a) X.R0} (h : ∀ a, (A a).Frame (F a)) :
    (dsum A).Frame (blockDiagonal' F) := by
  simpa using iso_dsum h

lemma dsum_gauge {F : ∀ a, Matrix (j a) (i a) X.R0} (h : ∀ a, (F a).IsEquiv) :
    dsum (fun a ↦ (A a).gauge (h a)) = (dsum A).gauge (isEquiv_blockDiagonal' h) :=
  (iso_dsum fun a ↦ (A a).iso_gauge (h a)).unique_target (iso_gauge _ _).hom

variable (C)

/-- ι copies, first coordinate copy index. -/
abbrev copies (C : X.TB k) (ι : Type) [Fintype ι] [DecidableEq ι] :=
  (1 : X.TB ι).tensor C

lemma copies_eq :
    C.copies ι = (dsum fun _ : ι ↦ C).reindex (Equiv.sigmaEquivProd ..) := by
  apply ext; ext ⟨a,x⟩ ⟨b,y⟩
  obtain rfl|h := eq_or_ne a b
  · simp [copies]
  · simp [copies,h,blockDiagonal'_apply_ne]

lemma pull_copies (f : Y ⟶ X) :
    (C.copies ι).pull f = (C.pull f).copies ι := by simp [copies]

lemma tw_copies (L) : (C.copies ι).tw L = (C.tw L).copies ι :=
  (tensor_tw_right ..).symm

lemma dual_copies : (C.copies ι).dual = C.dual.copies ι := by simp [copies]

variable {C}

lemma reg_copies {s} :
    (C.copies ι).Reg s ↔ ∀ a, C.Reg (s ∘ Prod.mk a) := by
  rw [copies_eq,reg_reindex,reg_dsum]
  rfl

lemma charge_copies [Nonempty ι] {g} :
    (C.copies ι).Charge g ↔ C.Charge g := by
  rw [copies_eq, ← (isomorphic_reindex ..).charge_iff, charge_dsum]
  simp

lemma Charge.copies {g} (h : C.Charge g) (ι : Type) [Fintype ι] [DecidableEq ι] :
    (C.copies ι).Charge g := by
  simpa [copies] using Charge.tensor (neutral_one (i := ι)) h

lemma Neutral.copies (h : C.Neutral) (ι : Type) [Fintype ι] [DecidableEq ι] :
    (C.copies ι).Neutral :=
  Charge.copies h ι

variable {l : Type} [Fintype l] [DecidableEq l] {D : X.TB l}

lemma hom_reindex_left {e : k ≃ ι} {F} :
    (C.reindex e).Hom D F ↔ C.Hom D (F.submatrix id e) := by
  constructor
  · intro h
    have d := h.reindex e.symm (.refl _)
    simpa using d
  · intro h
    have d := h.reindex e (.refl _)
    simpa [submatrix_submatrix] using d

lemma hom_reindex_right {e : k ≃ ι} {F} :
    D.Hom (C.reindex e) F ↔ D.Hom C (F.submatrix e id) := by
  constructor
  · intro h
    have d := h.reindex (.refl _) e.symm
    simpa using d
  · intro h
    have d := h.reindex (.refl _) e
    simpa [submatrix_submatrix] using d

lemma hom_copies_left {F} :
    (C.copies ι).Hom D F ↔ ∀ a, C.Hom D (F.submatrix id (Prod.mk a)) := by
  rw [copies_eq,hom_reindex_left,hom_dsum_left]
  rfl

lemma hom_copies_right {F} :
    D.Hom (C.copies ι) F ↔ ∀ a, D.Hom C (F.submatrix (Prod.mk a) id) := by
  rw [copies_eq,hom_reindex_right,hom_dsum_right]
  rfl

lemma Isomorphic.copies (h : C.Isomorphic D) (ι : Type) [Fintype ι] [DecidableEq ι] :
    (C.copies ι).Isomorphic (D.copies ι) :=
  (Isomorphic.refl _).tensor h

attribute [simp] copies

end TB
end AlgebraicGeometry.Scheme
