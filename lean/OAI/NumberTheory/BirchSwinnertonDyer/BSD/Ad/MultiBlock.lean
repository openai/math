module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Blocks
public import Mathlib.Topology.Instances.Matrix

/-!
# Many blocks

`multiBlock f` for matrices `f i`: copies indexed by I **first**,
i.e. wire spaces indexed by I × α. Opposite convention to mathlib
`Matrix.blockDiagonal`. For constant families, this agrees
with taking an identity matrix tensored with a given matrix
(`kronecker`).

`Labels.pack` bundles many copies into labels on I × α.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open Matrix
variable {I J K α β γ : Type*}

namespace Labels

/-- Bundle many copies into labels on I × α. -/
def pack (b : I × α → Band) :
    (∀ i, Labels (fun a ↦ b (i,a))) ≃+ Labels b where
  toFun x p := x p.1 p.2
  invFun x i a := x (i,a)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp] lemma pack_apply (b : I × α → Band) (x) (i : I) (a : α) :
    pack b x (i,a) = x i a := rfl

@[simp] lemma pack_symm_apply (b : I × α → Band) (x) (i : I) (a : α) :
    (pack b).symm x i a = x (i,a) := rfl

end Labels

namespace Multi

/-- Splitting copies by an index equivalence. Orient toward the whole;
for the reverse orientation take `.symm`. -/
def weave (e : J ⊕ K ≃ I) (α : Type*) : J × α ⊕ K × α ≃ I × α :=
  (Equiv.sumProdDistrib ..).symm.trans (Equiv.prodCongr e (Equiv.refl _))

@[simp] lemma weave_inl (e : J ⊕ K ≃ I) (p : J × α) :
    weave e α (.inl p) = (e (.inl p.1), p.2) := rfl
@[simp] lemma weave_inr (e : J ⊕ K ≃ I) (p : K × α) :
    weave e α (.inr p) = (e (.inr p.1), p.2) := rfl

end Multi

section

variable {R : Type*} [DecidableEq I]

def multiBlock [Zero R] (f : I → Matrix α β R) : Matrix (I × α) (I × β) R :=
  reindex (Equiv.prodComm ..) (Equiv.prodComm ..) (blockDiagonal f)

lemma multiBlock_apply [Zero R] (f : I → Matrix α β R) (u v) :
    multiBlock f u v = if u.1 = v.1 then f u.1 u.2 v.2 else 0 := rfl

@[simp] lemma multiBlock_same [Zero R] (f : I → Matrix α β R) (i a b) :
    multiBlock f (i,a) (i,b) = f i a b := by simp [multiBlock_apply]

lemma multiBlock_unique [Zero R] [Unique I] (f : I → Matrix α β R) :
    reindex (Equiv.uniqueProd ..) (Equiv.uniqueProd ..) (multiBlock f) = f default :=
  Matrix.ext fun _ _ ↦ multiBlock_same _ _ _ _

lemma multiBlock_reindex [Zero R] [DecidableEq J] (f : I → Matrix α β R)
    (e : I ≃ J) {α' β' : Type*} (a : α ≃ α') (b : β ≃ β') :
    reindex (Equiv.prodCongr e a) (Equiv.prodCongr e b) (multiBlock f)
      = multiBlock (fun j ↦ reindex a b (f (e.symm j))) := by
  ext ⟨j,x⟩ ⟨k,y⟩
  simp [multiBlock_apply, reindex_apply]

lemma multiBlock_weave [Field R] [DecidableEq J] [DecidableEq K]
    (f : I → Matrix α β R) (e : J ⊕ K ≃ I) :
    reindex (Multi.weave e α).symm (Multi.weave e β).symm (multiBlock f)
      = blockSum (multiBlock (fun j ↦ f (e (.inl j)))) (multiBlock (fun k ↦ f (e (.inr k)))) := by
  ext x y
  cases x <;> cases y <;> simp [blockSum,multiBlock_apply,reindex_apply]

lemma multiBlock_curry [Zero R] [DecidableEq J] (f : I × J → Matrix α β R) :
    reindex (Equiv.prodAssoc ..) (Equiv.prodAssoc ..) (multiBlock f) =
      multiBlock (fun i ↦ multiBlock (fun j ↦ f (i,j))) := by
  ext ⟨i,j,a⟩ ⟨k,l,b⟩
  by_cases h : i=k <;> simp [h,multiBlock_apply,reindex_apply]

lemma multiBlock_const [Semiring R] (f : Matrix α β R) :
    multiBlock (fun _ : I ↦ f) = kronecker (1 : Matrix I I R) f := by
  ext x y
  simp [one_apply,multiBlock_apply,kroneckerMap_apply]

@[simp] lemma multiBlock_zero [Zero R] :
    multiBlock (fun _ : I ↦ (0 : Matrix α β R)) = 0 := by
  ext; simp [multiBlock_apply]

@[simp] lemma multiBlock_one [Semiring R] [DecidableEq α] :
    multiBlock (fun _ : I ↦ (1 : Matrix α α R)) = 1 := by
  rw [multiBlock_const,kronecker, one_kronecker_one]

lemma multiBlock_mul [Fintype I] [Fintype β] [Semiring R]
    (f : I → Matrix α β R) (g : I → Matrix β γ R) :
    multiBlock f * multiBlock g = multiBlock (fun i ↦ f i * g i) := by
  simp only [multiBlock,reindex_apply,blockDiagonal_mul]
  exact submatrix_mul_equiv ..

lemma multiBlock_mulVec [Fintype I] [Fintype β] [Semiring R]
    (f : I → Matrix α β R) (x : I × β → R) (p) :
    (multiBlock f *ᵥ x) p = (f p.1 *ᵥ (fun b ↦ x (p.1,b))) p.2 := by
  simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,multiBlock_apply,Finset.sum_ite_irrel]

lemma transpose_multiBlock [Zero R] (f : I → Matrix α β R) :
    (multiBlock f)ᵀ = multiBlock (fun i ↦ (f i)ᵀ) := by
  ext ⟨i,x⟩ ⟨j,y⟩
  by_cases h : i=j
  · subst j; simp
  · simp [multiBlock_apply,h,Ne.symm h]

lemma conjTranspose_multiBlock [Semiring R] [StarRing R] (f : I → Matrix α β R) :
    (multiBlock f)ᴴ = multiBlock (fun i ↦ (f i)ᴴ) := by
  ext ⟨i,x⟩ ⟨j,y⟩
  by_cases h : i=j
  · subst j; simp
  · simp [multiBlock_apply,h,Ne.symm h]

@[fun_prop] lemma continuous_multiBlock [Zero R] [TopologicalSpace R] :
    Continuous (multiBlock : (I → Matrix α β R) → _) := by
  apply continuous_matrix
  intro x y
  simp only [multiBlock_apply]
  split <;> fun_prop

lemma multiBlock_fromBlocks [Zero R] {δ : Type*}
    (A : I → Matrix α β R) (B : I → Matrix α δ R)
    (C : I → Matrix γ β R) (D : I → Matrix γ δ R) :
    reindex (Equiv.prodSumDistrib ..) (Equiv.prodSumDistrib ..)
      (multiBlock (fun i ↦ fromBlocks (A i) (B i) (C i) (D i))) =
        fromBlocks (multiBlock A) (multiBlock B) (multiBlock C) (multiBlock D) := by
  ext x y
  cases x <;> cases y <;> simp [reindex_apply,multiBlock_apply]

lemma multiBlock_blockSum [Field R] {δ : Type*}
    (A : I → Matrix α β R) (B : I → Matrix γ δ R) :
    reindex (Equiv.prodSumDistrib ..) (Equiv.prodSumDistrib ..)
      (multiBlock (fun i ↦ blockSum (A i) (B i))) =
        blockSum (multiBlock A) (multiBlock B) := by
  simp only [blockSum,multiBlock_fromBlocks,multiBlock_zero]

variable [DecidableEq α]

lemma multiBlock_shear [Field R] [DecidableEq β] (A : I → Matrix α β R) :
    reindex (Equiv.prodSumDistrib ..) (Equiv.prodSumDistrib ..)
      (multiBlock (fun i ↦ shearMatrix (A i))) =
        shearMatrix (multiBlock A) := by
  simp only [shearMatrix,multiBlock_fromBlocks,multiBlock_zero,multiBlock_one]

lemma multiBlock_upper [Field R] [DecidableEq β] (A : I → Matrix α β R) :
    reindex (Equiv.prodSumDistrib ..) (Equiv.prodSumDistrib ..)
      (multiBlock (fun i ↦ upperMatrix (A i))) =
        upperMatrix (multiBlock A) := by
  simp only [upperMatrix,multiBlock_fromBlocks,multiBlock_zero,multiBlock_one]

variable [Fintype I] [Fintype α]

@[simp] lemma det_multiBlock [CommRing R] (f : I → Matrix α α R) :
    (multiBlock f).det = ∏ i, (f i).det := by
  rw [multiBlock,det_reindex_self,det_blockDiagonal]

lemma det_multiBlock_ne [Field R] {f : I → Matrix α α R} (h : ∀ i, (f i).det ≠ 0) :
    (multiBlock f).det ≠ 0 := by
  rw [det_multiBlock]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ h i

lemma inv_multiBlock [Field R] {f : I → Matrix α α R} (h : ∀ i, (f i).det ≠ 0) :
    (multiBlock f)⁻¹ = multiBlock (fun i ↦ (f i)⁻¹) := by
  apply Matrix.inv_eq_left_inv
  rw [multiBlock_mul]
  simp only [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (h _)),multiBlock_one]

end

lemma GridMap.multi {r : I × α → ℤ} {s : I × β → ℤ} {M : I → Matrix β α ℝ}
    [DecidableEq I] (h : ∀ i, GridMap (M i) (r ∘ Prod.mk i) (s ∘ Prod.mk i)) :
    GridMap (multiBlock M) r s := by
  rintro ⟨i,x⟩ ⟨j,y⟩
  by_cases e : i=j
  · subst j
    rw [multiBlock_same]
    exact h i x y
  · simp [multiBlock_apply,e]

lemma PassBands.multi {b : I × α → Band} {c : I × β → Band} {M : I → Matrix β α ℝ}
    [DecidableEq I] (h : ∀ i, PassBands (M i) (b ∘ Prod.mk i) (c ∘ Prod.mk i)) :
    PassBands (multiBlock M) b c :=
  ⟨.multi (fun i ↦ (h i).low),.multi (fun i ↦ (h i).high)⟩

section
variable [DecidableEq I] [Fintype I] [DecidableEq α] [Fintype α]

lemma GridIso.multi {r s : I × α → ℤ} {g : I → Matrix α α ℝ}
    (h : ∀ i, GridIso (g i) (r ∘ Prod.mk i) (s ∘ Prod.mk i)) :
    GridIso (multiBlock g) r s :=
  ⟨det_multiBlock_ne (fun i ↦ (h i).det),.multi (fun i ↦ (h i).fwd),by
    rw [inv_multiBlock (fun i ↦ (h i).det)]
    exact .multi (fun i ↦ (h i).bwd)⟩

lemma FitsBands.multi {b c : I × α → Band} {g : I → Matrix α α ℝ}
    (h : ∀ i, FitsBands (g i) (b ∘ Prod.mk i) (c ∘ Prod.mk i)) :
    FitsBands (multiBlock g) b c :=
  ⟨.multi (fun i ↦ (h i).low),.multi (fun i ↦ (h i).high)⟩

end

namespace Labels

lemma run_multi [DecidableEq I] [Fintype I] [Fintype α]
    (b : I × α → Band) (c : I × β → Band) (M : I → Matrix β α ℝ) (x) :
    run b c (multiBlock M) (pack b x) =
      pack c (fun i ↦ run (b ∘ Prod.mk i) (c ∘ Prod.mk i) (M i) (x i)) :=
  funext fun p ↦ by rw [run,encode_apply,multiBlock_mulVec]; rfl

lemma extract_pack (b c : I × α → Band) (x) :
    extract c b (pack b x) =
      pack c (fun i ↦ extract (c ∘ Prod.mk i) (b ∘ Prod.mk i) (x i)) := rfl

end Labels
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
