module
public import OAI.NumberTheory.BSD.AG.Nary.Defs

/-!
# Multilinearity and exactness of finite tensor products
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.AG.VB
namespace Hom

variable {X : Space} {I : Type} {E F G : I → VB X}

section Add
variable [Finite I]

theorem prodTensor_add (i : I) {f g h : ∀ i, E i ⟶ᵥ F i}
    (hi : f i = g i + h i) (he : ∀ j ≠ i, f j = g j ∧ f j = h j) :
    prodTensor f = prodTensor g + prodTensor h := by
  let := Fintype.ofFinite I
  apply mat_injective
  rw [add_mat, prodTensor_mat, prodTensor_mat, prodTensor_mat]
  refine Tensor.mat_add i ?_ (fun j hj => ⟨congrArg _ (he j hj).1, congrArg _ (he j hj).2⟩)
  rw [hi, add_mat]

theorem prodTensor_zero (i : I) {f : ∀ i, E i ⟶ᵥ F i} (hi : f i = 0) :
    prodTensor f = 0 := by
  let := Fintype.ofFinite I
  apply mat_injective
  rw [zero_mat, prodTensor_mat]
  exact Tensor.mat_eq_zero i (by rw [hi, zero_mat])

end Add

theorem prodTensor_osmul [Fintype I] (c : I → O X) (f : ∀ i, E i ⟶ᵥ F i) :
    prodTensor (fun i => c i • f i) = (∏ i, c i) • prodTensor f := by
  apply mat_injective
  rw [prodTensor_mat, osmul_mat, prodTensor_mat]
  simp only [osmul_mat]
  have h := Tensor.mat_smul (fun i => O.toVal (c i)) (fun i => (f i).mat)
  rw [← map_prod] at h
  exact h

section
variable {A : Type} [CommRing A] [Over A X]

theorem prodTensor_smul [Fintype I] (c : I → A) (f : ∀ i, E i ⟶ᵥ F i) :
    prodTensor (fun i => c i • f i) = (∏ i, c i) • prodTensor f := by
  have h := prodTensor_osmul (fun i => algebraMap A (O X) (c i)) f
  rw [← map_prod] at h
  exact h

theorem prodTensor_smul_single [Finite I] (i : I) (c : A) {f g : ∀ i, E i ⟶ᵥ F i}
    (hi : f i = c • g i) (he : ∀ j ≠ i, f j = g j) :
    prodTensor f = c • prodTensor g := by
  classical
  let := Fintype.ofFinite I
  have h : f = fun j => (if j = i then c else 1) • g j := by
    funext j
    split
    · subst j; exact hi
    · rw [one_smul]; exact he j ‹_›
  rw [h, prodTensor_smul]
  simp

variable (A E F)
def prodTensorMulti [Finite I] :
    MultilinearMap A (fun i => E i ⟶ᵥ F i)
      (VB.prodTensor E ⟶ᵥ VB.prodTensor F) where
  toFun := prodTensor
  map_update_add' _ i x y := prodTensor_add i (by simp) (fun j hj => by simp [hj])
  map_update_smul' _ i c x := prodTensor_smul_single i c (by simp) (fun j hj => by simp [hj])

end

variable [Finite I] {f : ∀ i, E i ⟶ᵥ F i} {g : ∀ i, F i ⟶ᵥ G i}

theorem prodTensor_surj (hf : ∀ i, (f i).Surj) : (prodTensor f).Surj := by
  classical
  let := Fintype.ofFinite I
  intro p
  rw [prodTensor_fiber]
  exact Tensor.lin_surjective fun i => hf i p

theorem prodTensor_bij (hf : ∀ i, (f i).Bij) : (prodTensor f).Bij := by
  classical
  let := Fintype.ofFinite I
  intro p
  rw [prodTensor_fiber]
  exact Tensor.lin_bijective fun i => hf i p

theorem prodTensor_ses (i : I) (hi : SES (f i) (g i))
    (hf : ∀ j ≠ i, (f j).Bij) (hg : ∀ j ≠ i, (g j).Bij) :
    SES (prodTensor f) (prodTensor g) := by
  classical
  let := Fintype.ofFinite I
  have aux (p : Point X) :
      Function.Injective ((prodTensor f).fiber p) ∧
      Function.Exact ((prodTensor f).fiber p) ((prodTensor g).fiber p) ∧
      Function.Surjective ((prodTensor g).fiber p) := by
    rw [prodTensor_fiber, prodTensor_fiber]
    exact Tensor.lin_ses i (hi.inj p) (hi.exact p) (hi.surj p)
      (fun j hj => hf j hj p) (fun j hj => hg j hj p)
  exact ⟨fun p => (aux p).1, fun p => (aux p).2.1, fun p => (aux p).2.2⟩

end Hom
end OAI.NumberTheory.BSD.AG.VB
