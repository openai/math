module
public import OAI.NumberTheory.BSD.AG.Nary.Coherence
public import OAI.NumberTheory.BSD.AG.VB.TensorDefs

/-!
# Recognizing permutations of coordinates

To prove that two composites of isomorphisms agree it often suffices
to show that both act by a permutation matrix, provided, for example, one end
is a line bundle.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG.VB

variable {X Y : Space} {I : Type}

namespace Iso

variable {E F G : VB X}

/-- Acts on fibers by this permutation of coordinates. -/
def Perm (f : E ≃ᵥ F) (e : E.ι ≃ F.ι) : Prop :=
  ∀ p v i, f.hom.fiber p v i = v (e.symm i)

def IsPerm (f : E ≃ᵥ F) : Prop := ∃ e, f.Perm e

section
variable {f f' : E ≃ᵥ F} {g : F ≃ᵥ G} {e : E.ι ≃ F.ι} {d : F.ι ≃ G.ι}

theorem Perm.isPerm (h : f.Perm e) : f.IsPerm := ⟨e, h⟩

theorem Perm.unique (h : f.Perm e) (h' : f'.Perm e) : f = f' :=
  Iso.ext (Hom.ext fun p => LinearMap.ext fun v =>
    funext fun i => (h p v i).trans (h' p v i).symm)

theorem Perm.symm (h : f.Perm e) : f.symm.Perm e.symm := by
  intro p v i
  have a := h p (f.inv.fiber p v) (e i)
  rw [e.symm_apply_apply, ← LinearMap.comp_apply, ← Hom.comp_fiber, f.hom_inv] at a
  exact a.symm

theorem Perm.trans (h : f.Perm e) (k : g.Perm d) : (f.trans g).Perm (e.trans d) :=
  fun p v i => (k p (f.hom.fiber p v) i).trans (h p v _)

theorem Perm.refl (E : VB X) : (Iso.refl E).Perm (Equiv.refl _) := fun _ _ _ => rfl

theorem Perm.pull (h : f.Perm e) (k : AG.Hom Y X) : (f.pull k).Perm e :=
  fun p => h (k.point p)

theorem perm_iff_mat :
    f.Perm e ↔ ∀ i j, f.hom.mat i j = if e.symm i = j then 1 else 0 := by
  constructor
  · intro h i j
    ext R x
    change LinearMap.toMatrix' (f.hom.fiber ⟨R,x⟩) i j = _
    rw [LinearMap.toMatrix'_apply, h, Pi.single_apply]
    split <;> rfl
  · intro h p v i
    rw [← Matrix.toLin'_toMatrix' (f.hom.fiber p), ← Hom.mat_eval]
    simp [Matrix.mulVec, dotProduct, h, apply_ite (Val.eval p.x)]

theorem Perm.mat (h : f.Perm e) (i j) :
    f.hom.mat i j = if e.symm i = j then 1 else 0 :=
  perm_iff_mat.mp h i j

theorem IsPerm.refl (E : VB X) : (Iso.refl E).IsPerm := (Perm.refl E).isPerm

theorem IsPerm.symm (h : f.IsPerm) : f.symm.IsPerm := by
  obtain ⟨_, h⟩ := h; exact h.symm.isPerm

theorem IsPerm.trans (h : f.IsPerm) (k : g.IsPerm) : (f.trans g).IsPerm := by
  obtain ⟨_, h⟩ := h; obtain ⟨_, k⟩ := k; exact (h.trans k).isPerm

theorem IsPerm.pull (h : f.IsPerm) (k : AG.Hom Y X) : (f.pull k).IsPerm := by
  obtain ⟨_, h⟩ := h; exact (h.pull k).isPerm

theorem IsPerm.unique (h : f.IsPerm) (h' : f'.IsPerm) (hs : Subsingleton E.ι) :
    f = f' := by
  obtain ⟨_, h⟩ := h
  obtain ⟨_, h'⟩ := h'
  refine Iso.ext (Hom.ext fun p => LinearMap.ext fun v => funext fun i => ?_)
  rw [h, h']
  exact congrArg v (Subsingleton.elim _ _)

theorem IsPerm.unique' (h : f.IsPerm) (h' : f'.IsPerm) (hs : Subsingleton F.ι) :
    f = f' :=
  congrArg Iso.symm (h.symm.unique h'.symm hs)

end

theorem line_isPerm_iff {L M : Line X} (f : L.vb ≃ᵥ M.vb) :
    f.IsPerm ↔ f.hom.mat () () = 1 := by
  constructor
  · rintro ⟨_, h⟩
    rw [h.mat, ite_eq_left (by rfl)]
  · intro h
    refine ⟨Equiv.refl Unit, perm_iff_mat.mpr fun _ _ => ?_⟩
    rwa [ite_eq_left (by rfl)]

variable [Finite I] {E F : I → VB X}
variable {f : ∀ i, E i ≃ᵥ F i} {e : ∀ i, (E i).ι ≃ (F i).ι}

theorem Perm.prodTensor (h : ∀ i, (f i).Perm (e i)) :
    (Iso.prodTensor f).Perm (Equiv.piCongrRight e) := by
  let := Fintype.ofFinite I
  rw [perm_iff_mat, prodTensor_hom, Hom.prodTensor_mat]
  intro x y
  simp [Tensor.mat_apply, (h _).mat, Fintype.prod_ite_zero]
  exact if_congr ((funext_iff (f := (Equiv.piCongrRight e).symm x)).symm) rfl rfl

theorem IsPerm.prodTensor (h : ∀ i, (f i).IsPerm) : (Iso.prodTensor f).IsPerm := by
  choose e he using h
  exact (Perm.prodTensor he).isPerm

end Iso

theorem FramePerm.iso_perm {E F : VB X} (f : FramePerm E F) :
    f.iso.Perm f.e := fun _ _ _ => rfl

theorem FramePerm.iso_isPerm {E F : VB X} (f : FramePerm E F) :
    f.iso.IsPerm := f.iso_perm.isPerm

theorem prodTensorEquiv_isPerm {J : Type} [Finite I] [Finite J]
    (e : I ≃ J) (E : J → VB X) :
    (prodTensorEquiv e E).IsPerm := (prodTensorEquivPerm e E).iso_isPerm

theorem prodTensorSigma_isPerm {J : I → Type} [Finite I] [∀ i, Finite (J i)]
    (E : Sigma J → VB X) :
    (prodTensorSigma E).IsPerm := (prodTensorSigmaPerm E).iso_isPerm

theorem prodTensorEmpty_isPerm [IsEmpty I] (E : I → VB X) :
    (prodTensorEmpty E).IsPerm := (prodTensorEmptyPerm E).iso_isPerm

theorem prodTensorOne_isPerm [Unique I] (E : I → VB X) :
    (prodTensorOne E).IsPerm := (prodTensorOnePerm E).iso_isPerm

theorem prodTensorUnit_isPerm (X : Space) (I : Type) [Finite I] :
    (prodTensorUnit X I).IsPerm := (prodTensorUnitPerm X I).iso_isPerm

theorem prodTensorBool_isPerm (E : Bool → VB X) :
    (prodTensorBool E).IsPerm := (prodTensorBoolPerm E).iso_isPerm

theorem prodTensorSplit_isPerm [Finite I] (i : I) (E : I → VB X) :
    (prodTensorSplit i E).IsPerm := (prodTensorSplitPerm i E).iso_isPerm

theorem prodTensorLine_isPerm [Fintype I] (L : I → Line X) :
    (prodTensorLine L).IsPerm := (prodTensorLinePerm L).iso_isPerm

/-! ## Comparison with binary tensor -/

theorem prodTensorBool_natural {E F : Bool → VB X} (f : ∀ i, E i ⟶ᵥ F i) :
    (prodTensorBool F).hom.comp (Hom.prodTensor f) =
    ((f false).tensor (f true)).comp (prodTensorBool E).hom := by
  apply FramePerm.square
  intro x y
  rw [Hom.tensor_mat, Hom.prodTensor_mat, Tensor.mat_apply, Fintype.prod_bool, mul_comm]
  rfl

theorem prodTensorSplit_natural [Finite I] {E F : I → VB X} (i : I)
    (f : ∀ j, E j ⟶ᵥ F j) :
    (prodTensorSplit i F).hom.comp (Hom.prodTensor f) =
    ((f i).tensor (Hom.prodTensor (fun j : {j // j ≠ i} => f j))).comp
      (prodTensorSplit i E).hom := by
  classical
  let := Fintype.ofFinite I
  apply FramePerm.square
  intro x y
  rw [Hom.tensor_mat, Matrix.kroneckerMap_apply, Hom.prodTensor_mat, Hom.prodTensor_mat,
    Tensor.mat_apply, Tensor.mat_apply, Fintype.prod_eq_mul_prod_subtype_ne _ i]
  rfl

namespace Iso

variable {E F E' F' : VB X} {f : E ≃ᵥ F} {g : E' ≃ᵥ F'} {e : E.ι ≃ F.ι} {d : E'.ι ≃ F'.ι}

theorem Perm.tensor (h : f.Perm e) (k : g.Perm d) :
    (f.tensor g).Perm (e.prodCongr d) := by
  rw [perm_iff_mat, tensor_hom, Hom.tensor_mat]
  rintro ⟨i,j⟩ ⟨x,y⟩
  change f.hom.mat i x * g.hom.mat j y = if (e.symm i, d.symm j) = (x,y) then 1 else 0
  by_cases hy : d.symm j = y <;> simp [h.mat, k.mat, hy]

theorem IsPerm.tensor (h : f.IsPerm) (k : g.IsPerm) : (f.tensor g).IsPerm := by
  obtain ⟨_, h⟩ := h; obtain ⟨_, k⟩ := k; exact (h.tensor k).isPerm

end Iso
end OAI.NumberTheory.BSD.AG.VB
