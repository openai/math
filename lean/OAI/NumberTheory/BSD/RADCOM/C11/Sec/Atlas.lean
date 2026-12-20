module

public import OAI.NumberTheory.BSD.RADCOM.EC.C11.Twist
public import OAI.NumberTheory.BSD.RADCOM.C05.EI.SymMat

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11
open C11EC Energy AG AG.Space

/-- Data of line widths. -/
@[ext]
structure Atlas (I Λ : Type) [Fintype I] where
  L : Λ → Line (mp I)
  T : Λ → Matrix I I ℤ
  isMat i : IsMat (L i) (T i)

namespace Atlas

variable {I Λ I₁ Λ₁ I₂ Λ₂ : Type} [Fintype I] [Fintype I₁] [Fintype I₂]
  (A B : Atlas I Λ) (i : Λ) (x : I → ℤ)

lemma symm : (A.T i).IsSymm := (A.isMat i).symm

def l : SymMat I where
  mat := (A.T i).map (↑)
  isSymm := A.symm i |>.map _

def width : ℤ := qval (A.T i) x

lemma l_mat : (A.l i).mat = (A.T i).map (↑) := rfl

lemma width_eq : A.width i x = qval (A.T i) x := rfl

lemma l_ev : (A.l i).ev (fun j ↦ x j) (fun j ↦ x j) = A.width i x := by
  simp [SymMat.ev_eq, l_mat, width, qval, Matrix.mulVec, dotProduct]

@[simp] lemma width_zero : A.width i 0 = 0 := qval_zero _
@[simp] lemma width_neg : A.width i (-x) = A.width i x := qval_neg _ _

lemma width_zsmul (n : ℤ) : A.width i (n • x) = n^2 * A.width i x := qval_smul _ _ _

lemma width_nsmul (n : ℕ) : A.width i (n • x) = (n : ℤ)^2 * A.width i x := by
  simpa only [natCast_zsmul] using A.width_zsmul i x n

instance : Zero (Atlas I Λ) := ⟨⟨0, 0, fun _ ↦ .zero⟩⟩
instance : Add (Atlas I Λ) :=
  ⟨fun A B ↦ ⟨A.L + B.L, A.T + B.T, fun i ↦ (A.isMat i).add (B.isMat i)⟩⟩
instance : Neg (Atlas I Λ) := ⟨fun A ↦ ⟨-A.L, -A.T, fun i ↦ (A.isMat i).neg⟩⟩
instance : Sub (Atlas I Λ) :=
  ⟨fun A B ↦ ⟨A.L - B.L, A.T - B.T, fun i ↦ (A.isMat i).sub (B.isMat i)⟩⟩
instance : SMul ℕ (Atlas I Λ) := ⟨fun n A ↦ ⟨n • A.L, n • A.T, fun i ↦ (A.isMat i).nsmul _⟩⟩
instance : SMul ℤ (Atlas I Λ) := ⟨fun n A ↦ ⟨n • A.L, n • A.T, fun i ↦ (A.isMat i).zsmul _⟩⟩

instance : AddCommGroup (Atlas I Λ) := fast_instance%
  Function.Injective.addCommGroup (fun A : Atlas I Λ ↦ (A.L, A.T))
    (fun _ _ h ↦ Atlas.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

def lHom (i : Λ) : Atlas I Λ →+ SymMat I where
  toFun A := A.l i
  map_zero' := SymMat.ext (Matrix.ext fun _ _ ↦ Int.cast_zero)
  map_add' A B := by
    ext j k
    exact Int.cast_add _ _

def widthHom (i : Λ) (x : I → ℤ) : Atlas I Λ →+ ℤ where
  toFun A := A.width i x
  map_zero' := zero_qval _
  map_add' _ _ := add_qval _ _ _

def LHom (i : Λ) : Atlas I Λ →+ Line (mp I) where
  toFun A := A.L i
  map_zero' := rfl
  map_add' _ _ := rfl

def THom (i : Λ) : Atlas I Λ →+ Matrix I I ℤ where
  toFun A := A.T i
  map_zero' := rfl
  map_add' _ _ := rfl

lemma LHom_apply : LHom i A = A.L i := rfl

@[simp] lemma zero_L : (0 : Atlas I Λ).L i = 0 :=
  map_zero (LHom (I := I) i)

@[simp] lemma add_L : (A + B).L i = A.L i + B.L i :=
  map_add (LHom i) A B

@[simp] lemma sub_L : (A - B).L i = A.L i - B.L i :=
  map_sub (LHom i) A B

@[simp] lemma neg_L : (-A).L i = -A.L i :=
  map_neg (LHom i) A

lemma nsmul_L (n : ℕ) : (n • A).L i = n • A.L i :=
  map_nsmul (LHom i) n A

lemma zsmul_L (n : ℤ) : (n • A).L i = n • A.L i :=
  map_zsmul (LHom i) n A

lemma sum_L {J : Type*} (s : Finset J) (f : J → Atlas I Λ) :
    (∑ j ∈ s, f j).L i = ∑ j ∈ s, (f j).L i :=
  map_sum (LHom i) f s

lemma THom_apply : THom i A = A.T i := rfl

@[simp] lemma zero_T : (0 : Atlas I Λ).T i = 0 :=
  map_zero (THom (I := I) i)

@[simp] lemma add_T : (A + B).T i = A.T i + B.T i :=
  map_add (THom i) A B

@[simp] lemma sub_T : (A - B).T i = A.T i - B.T i :=
  map_sub (THom i) A B

@[simp] lemma neg_T : (-A).T i = -A.T i :=
  map_neg (THom i) A

lemma nsmul_T (n : ℕ) : (n • A).T i = n • A.T i :=
  map_nsmul (THom i) n A

lemma zsmul_T (n : ℤ) : (n • A).T i = n • A.T i :=
  map_zsmul (THom i) n A

lemma sum_T {J : Type*} (s : Finset J) (f : J → Atlas I Λ) :
    (∑ j ∈ s, f j).T i = ∑ j ∈ s, (f j).T i :=
  map_sum (THom i) f s

lemma lHom_apply : lHom i A = A.l i := rfl

@[simp] lemma zero_l : (0 : Atlas I Λ).l i = 0 :=
  map_zero (lHom (I := I) i)

@[simp] lemma add_l : (A + B).l i = A.l i + B.l i :=
  map_add (lHom i) A B

@[simp] lemma sub_l : (A - B).l i = A.l i - B.l i :=
  map_sub (lHom i) A B

@[simp] lemma neg_l : (-A).l i = -A.l i :=
  map_neg (lHom i) A

lemma nsmul_l (n : ℕ) : (n • A).l i = n • A.l i :=
  map_nsmul (lHom i) n A

lemma zsmul_l (n : ℤ) : (n • A).l i = n • A.l i :=
  map_zsmul (lHom i) n A

lemma sum_l {J : Type*} (s : Finset J) (f : J → Atlas I Λ) :
    (∑ j ∈ s, f j).l i = ∑ j ∈ s, (f j).l i :=
  map_sum (lHom i) f s

lemma widthHom_apply : widthHom i x A = A.width i x := rfl

@[simp] lemma zero_width : (0 : Atlas I Λ).width i x = 0 :=
  map_zero (widthHom i x)

@[simp] lemma add_width : (A + B).width i x = A.width i x + B.width i x :=
  map_add (widthHom i x) A B

@[simp] lemma sub_width : (A - B).width i x = A.width i x - B.width i x :=
  map_sub (widthHom i x) A B

@[simp] lemma neg_width : (-A).width i x = -A.width i x :=
  map_neg (widthHom i x) A

lemma nsmul_width (n : ℕ) : (n • A).width i x = n • A.width i x :=
  map_nsmul (widthHom i x) n A

lemma zsmul_width (n : ℤ) : (n • A).width i x = n • A.width i x :=
  map_zsmul (widthHom i x) n A

lemma sum_width {J : Type*} (s : Finset J) (f : J → Atlas I Λ) :
    (∑ j ∈ s, f j).width i x = ∑ j ∈ s, (f j).width i x :=
  map_sum (widthHom i x) f s

section reindex
variable (A₁ : Atlas I₁ Λ₁) (e : I₁ ≃ I) (s : Λ → Λ₁)

def reindex : Atlas I Λ where
  L i := (A₁.L (s i)).pull (rename e)
  T i := (A₁.T (s i)).submatrix e.symm e.symm
  isMat i := (A₁.isMat (s i)).pull_rename_equiv e (by ext; simp)

lemma reindex_L (i : Λ) :
    (A₁.reindex e s).L i = (A₁.L (s i)).pull (rename e) := rfl

lemma reindex_T (i : Λ) :
    ((A₁.reindex e s).T i).submatrix e e = A₁.T (s i) := by
  ext; simp [reindex]

lemma reindex_l (i : Λ) :
    ((A₁.reindex e s).l i).mat.submatrix e e = (A₁.l (s i)).mat :=
  by ext; simp [reindex, l]

lemma reindex_width (i : Λ) (x : I → ℤ) :
    (A₁.reindex e s).width i x = A₁.width (s i) (x ∘ e) :=
  qval_reindex e (reindex_T _ _ _ _) x

end reindex

section prod
variable (A₁ : Atlas I₁ Λ₁) (A₂ : Atlas I₂ Λ₂) (e : I₁ ⊕ I₂ ≃ I) (s : Λ → Λ₁ × Λ₂)

def prod : Atlas I Λ where
  L i := (A₁.L (s i).1).pull (rename (e ∘ Sum.inl)) +
    (A₂.L (s i).2).pull (rename (e ∘ Sum.inr))
  T i := (Matrix.fromBlocks (A₁.T (s i).1) 0 0 (A₂.T (s i).2)).submatrix e.symm e.symm
  isMat i := isMat_outer_sum_block (A₁.isMat _) (A₂.isMat _) e (by ext; simp)

lemma prod_L (i : Λ) :
    (A₁.prod A₂ e s).L i =
      (A₁.L (s i).1).pull (rename (e ∘ Sum.inl)) +
        (A₂.L (s i).2).pull (rename (e ∘ Sum.inr)) := rfl

lemma prod_T (i : Λ) :
    ((A₁.prod A₂ e s).T i).submatrix e e =
      Matrix.fromBlocks (A₁.T (s i).1) 0 0 (A₂.T (s i).2) := by
  ext; simp [prod]

lemma prod_l (i : Λ) :
    ((A₁.prod A₂ e s).l i).mat.submatrix e e =
      Matrix.fromBlocks (A₁.l (s i).1).mat 0 0 (A₂.l (s i).2).mat := by
  ext j k; cases j <;> cases k <;> simp [prod, l]

lemma prod_width (i : Λ) (x : I → ℤ) :
    (A₁.prod A₂ e s).width i x =
      A₁.width (s i).1 (x ∘ e ∘ Sum.inl) + A₂.width (s i).2 (x ∘ e ∘ Sum.inr) :=
  qval_blocks e (prod_T _ _ _ _ _) x

lemma eq_prod
    (hL : ∀ i, A.L i = (A₁.L (s i).1).pull (rename (e ∘ Sum.inl)) +
        (A₂.L (s i).2).pull (rename (e ∘ Sum.inr)))
    (hT : ∀ i, (A.T i).submatrix e e =
      Matrix.fromBlocks (A₁.T (s i).1) 0 0 (A₂.T (s i).2)) :
    A = A₁.prod A₂ e s := by
  apply Atlas.ext
  · exact funext hL
  funext i
  ext j k
  obtain ⟨j,rfl⟩ := e.surjective j
  obtain ⟨k,rfl⟩ := e.surjective k
  exact Matrix.ext_iff.mpr ((hT i).trans (prod_T _ _ e _ _).symm) j k

end prod
end Atlas
end OAI.NumberTheory.BSD.RADCOM.C11
