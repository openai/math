module
public import Mathlib.Data.Matrix.Mul
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Support.Preserved
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull

/-!
# PP inversion

A matrix sandwich rule: to admit `l ≫ f ≫ r` it suffices to admit `f`,
`l ≫ f` and `f ≫ r`. Write the action of the sandwich as a PP formula,
passing through a witness at the source of `f`. This implies closure
under generalized inverses with specified projectors.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open BSD.SharedCat

namespace BSD.P3.Support.PPSystem

attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type*} [Category* C] [Abelian C] [SubobjectComplete C] {X : C}
section
variable {I J K L : Type} [Finite I] [Finite J] [Finite K] [Finite L]

variable (P : PPSystem X)

/-- A matrix with admitted entries. -/
@[expose] def Entries (f : Power X I ⟶ Power X J) : Prop :=
  ∀ i j, P.Admits (biproduct.components f i j)

variable {P}

private lemma entry_sandwich (f : Power X I ⟶ Power X J)
    (l : X ⟶ Power X I) (r : Power X J ⟶ X)
    (hf : P.Entries f)
    (hl : ∀ j, P.Admits (l ≫ f ≫ biproduct.π (fun _ ↦ X) j))
    (hr : ∀ i, P.Admits (biproduct.ι (fun _ ↦ X) i ≫ f ≫ r)) :
    P.Admits (l ≫ f ≫ r) := by
  classical
  let a : Power X (Option I) ⟶ X := biproduct.π (fun _ ↦ X) none
  let b : Power X (Option I) ⟶ Power X I :=
    biproduct.lift (fun i ↦ biproduct.π (fun _ ↦ X) (some i))
  have bz : biproduct.ι (fun _ ↦ X) none ≫ b = 0 := by ext; simp [b]
  have bi (i) : biproduct.ι (fun _ ↦ X) (some i) ≫ b = biproduct.ι (fun _ ↦ X) i := by
    ext j; by_cases h : i = j <;> simp [b,h]
  let eqn := (a ≫ l ≫ f) - (b ≫ f)
  let out : Power X (Option I) ⟶ Power X Bool :=
    biproduct.lift fun k ↦ if k then b ≫ f ≫ r else a
  have eqnGood : P.Entries eqn := by
    rintro (_|i) j
    · simpa [biproduct.components,eqn,a,reassoc_of% bz] using hl j
    · simpa [biproduct.components,eqn,a,reassoc_of% bi] using (hf i j).neg
  have outGood : P.Entries out := by
    rintro (_|i) (_|_) <;> simp [biproduct.components,out,a, reassoc_of% bz, reassoc_of% bi, hr]
  suffices g : (kernelSubobject eqn).push out = graphRel (l ≫ f ≫ r) by
    rw [Admits, ← g]
    exact (good_kernel _ eqnGood).push _ outGood
  apply le_antisymm
  · rw [Subobject.push, image_le_graphRel]
    simpa [eqn,out,sub_eq_zero] using kernelSubobject_arrow_comp_assoc eqn r
  · let w : X ⟶ Power X (Option I) := biproduct.lift
      (fun k ↦ k.elim (𝟙 _) (fun i ↦ l ≫ biproduct.π (fun _ ↦ X) i))
    have wa : w ≫ a = 𝟙 _ := by simp [w,a]
    have wb : w ≫ b = l := by ext; simp [w,b]
    have wo : w ≫ out = graphMap (l ≫ f ≫ r) := by
      apply biproduct.hom_ext
      rintro (_|_) <;> simp [out,wa,reassoc_of% wb]
    rw [graphRel, ← congrArg (fun u => imageSubobject u) wo, Subobject.image_comp]
    apply Subobject.push_mono
    rw [Subobject.image_le_kernel_iff]
    simp [eqn,reassoc_of% wa,reassoc_of% wb]

variable {f : Power X I ⟶ Power X J}

theorem Entries.sandwich {l : Power X K ⟶ Power X I} {r : Power X J ⟶ Power X L}
    (hf : P.Entries f) (hl : P.Entries (l ≫ f)) (hr : P.Entries (f ≫ r)) :
    P.Entries (l ≫ f ≫ r) := by
  intro k s
  simp only [biproduct.components, Category.assoc]
  rw [← Category.assoc]
  exact entry_sandwich _ _ _ hf
    (fun j ↦ by simpa [biproduct.components] using hl k j)
    (fun i ↦ by simpa [biproduct.components] using hr i s)

theorem Entries.quasiInv {g : Power X J ⟶ Power X I}
    (hf : P.Entries f) (h₁ : P.Entries (f ≫ g)) (h₂ : P.Entries (g ≫ f))
    (eq : g ≫ f ≫ g = g) : P.Entries g :=
  eq ▸ hf.sandwich h₂ h₁
@[simp] theorem entries_id : P.Entries (𝟙 (Power X I)) := by
  classical
  intro i j
  by_cases h : i = j <;> simp [biproduct.components,h]

theorem Entries.inv [IsIso f] (hf : P.Entries f) : P.Entries (inv f) :=
  hf.quasiInv (by simp) (by simp) (by simp)

end

omit [SubobjectComplete C] in
private lemma entries_comp {I J K : Type} [Finite I] [Fintype J] [Finite K]
    (f : Power X I ⟶ Power X J) (g : Power X J ⟶ Power X K) (i k) :
    biproduct.components (f ≫ g) i k =
      ∑ j, biproduct.components f i j ≫ biproduct.components g j k := by
  conv_lhs => rw [← Category.id_comp g, ← biproduct.total]
  simp only [biproduct.components, Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]

variable {P : PPSystem X}

theorem Entries.comp {I J K : Type} [Finite I] [Finite J] [Finite K]
    {f : Power X I ⟶ Power X J} {g : Power X J ⟶ Power X K}
    (hf : P.Entries f) (hg : P.Entries g) : P.Entries (f ≫ g) := by
  let := Fintype.ofFinite J
  intro i k
  rw [entries_comp]
  exact admits_sum _ (fun j _ ↦ (hf i j).comp (hg j k))

section Matrix

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

private noncomputable def arr (f : Matrix I J (End X)) : Power X J ⟶ Power X I :=
  biproduct.matrix (fun j i ↦ (f i j).asHom)

private lemma entries_arr (f : Matrix I J (End X)) :
    P.Entries (arr f) ↔ ∀ i j, f i j ∈ P.maps := by
  simp only [Entries,arr,biproduct.matrix_components]
  exact forall_comm

omit [SubobjectComplete C] in
private lemma arr_mul (f : Matrix I J (End X)) (g : Matrix J K (End X)) :
    arr (f*g) = arr g ≫ arr f := by
  rw [← biproduct.components_matrix (arr g ≫ _)]
  simp only [arr, entries_comp, biproduct.matrix_components, Matrix.mul_apply]
  rfl

theorem matrix_sandwich (f : Matrix I J (End X)) (l : Matrix K I (End X))
    (r : Matrix J L (End X))
    (hf : ∀ i j, f i j ∈ P.maps)
    (hl : ∀ i j, (l*f) i j ∈ P.maps) (hr : ∀ i j, (f*r) i j ∈ P.maps) :
    ∀ i j, (l*f*r) i j ∈ P.maps := by
  rw [← entries_arr] at hf hl hr ⊢
  simp only [arr_mul] at hl hr ⊢
  exact hf.sandwich hr hl

theorem matrix_quasiInv (f : Matrix I J (End X)) (g : Matrix J I (End X))
    (eq : g*f*g = g)
    (hf : ∀ i j, f i j ∈ P.maps)
    (h₁ : ∀ i j, (f*g) i j ∈ P.maps) (h₂ : ∀ i j, (g*f) i j ∈ P.maps) :
    ∀ i j, g i j ∈ P.maps :=
  eq ▸ matrix_sandwich f g g hf h₂ h₁

end Matrix
end BSD.P3.Support.PPSystem

end OAI.NumberTheory.BirchSwinnertonDyer
