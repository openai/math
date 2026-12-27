module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.WiresDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.Multi

/-! Tensor products of sheets, in particular squares and powers of wires. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory SharedCat

universe v u
variable {C : Type u} [Category.{v} C] [Abelian C]
variable [MonoidalCategory C] [TensorExact C]
open MonoidalCategory Limits

attribute [local instance 2000] Preorder.smallCategory

namespace Sheet

section Binary
variable {I J : Type*} [SemilatticeInf I] [SemilatticeInf J]
variable (S : Sheet I C) (T : Sheet J C)

/-- Exterior tensor product. -/
@[instance_reducible] def tensor : Sheet (I × J) C where
  obj p := S.obj p.1 ⊗ T.obj p.2
  map f := S.incl (leOfHom f).1 ⊗ₘ T.incl (leOfHom f).2
  map_id _ := by simp
  map_comp _ _ := by rw [tensorHom_comp_tensorHom, incl_trans, incl_trans]
  mono f := inferInstanceAs (Mono (_ ⊗ₘ _))
  inf_cut {a b k} h h' := by
    rw [← Subobject.tensor_image, ← Subobject.tensor_image, ← Subobject.tensor_image,
      ← Subobject.tensor_inf_inf, ← cut_eq_image, ← cut_eq_image, ← cut_eq_image,
      ← cut_eq_image]
    rw [meet, meet]; rfl

lemma tensor_obj (p : I × J) : (S.tensor T).obj p = S.obj p.1 ⊗ T.obj p.2 := rfl

lemma tensor_incl {p q : I × J} (h : p ≤ q) :
    (S.tensor T).incl h = S.incl h.1 ⊗ₘ T.incl h.2 := rfl

lemma tensor_cut {p q : I × J} (h : p ≤ q) :
    (S.tensor T).cut h = (S.cut h.1).tensor (T.cut h.2) := (Subobject.tensor_image ..).symm

end Binary


variable {ι : Type*} [Finite ι] {I : ι → Type*} [∀ i, SemilatticeInf (I i)]
variable (S : ∀ i, Sheet (I i) C)

/-- Exterior tensor product of a finite family. -/
@[instance_reducible] def tensorAll : Sheet (∀ i, I i) C where
  obj p := tensorPi (fun i => (S i).obj (p i))
  map f := tensorPi.map (fun i => (S i).incl (leOfHom f i))
  map_id _ := by simp
  map_comp _ _ := by simp only [tensorPi.map_map, incl_trans]
  mono f := inferInstanceAs (Mono (tensorPi.map _))
  inf_cut {a b k} h h' := by
    simp only [← Subobject.tensorAll_image, ← cut_eq_image, ← Subobject.tensorAll_inf,
      meet]

lemma tensorAll_obj (p : ∀ i, I i) :
    (tensorAll S).obj p = tensorPi (fun i => (S i).obj (p i)) := rfl

lemma tensorAll_incl {p q : ∀ i, I i} (h : p ≤ q) :
    (tensorAll S).incl h = tensorPi.map (fun i => (S i).incl (h i)) := rfl

lemma tensorAll_cut {p q : ∀ i, I i} (h : p ≤ q) :
    (tensorAll S).cut h = Subobject.tensorAll (fun i => (S i).cut (h i)) :=
  (Subobject.tensorAll_image _).symm

end Sheet


namespace Wire

variable (W : Wire C)

/-- Two copies on crossing axes. -/
abbrev square : PairSheet C := W.tensor W

lemma square_obj (p : Pole × Pole) : W.square.obj p = W.obj p.1 ⊗ W.obj p.2 := rfl

lemma square_incl {p q : Pole × Pole} (h : p ≤ q) :
    W.square.incl h = W.incl h.1 ⊗ₘ W.incl h.2 := rfl

lemma square_cut {p q : Pole × Pole} (h : p ≤ q) :
    W.square.cut h = (W.cut h.1).tensor (W.cut h.2) := W.tensor_cut W h

/-- A finite set of copies on axes. -/
abbrev rect (ι : Type*) [Finite ι] : RectSheet ι C := Sheet.tensorAll (fun _ => W)

variable {ι : Type*} [Finite ι]

lemma rect_obj (p : ι → Pole) :
    (W.rect ι).obj p = tensorPi (fun i => W.obj (p i)) := rfl

lemma rect_incl {p q : ι → Pole} (h : p ≤ q) :
    (W.rect ι).incl h = tensorPi.map (fun i => W.incl (h i)) := rfl

lemma rect_cut {p q : ι → Pole} (h : p ≤ q) :
    (W.rect ι).cut h = Subobject.tensorAll (fun i => W.cut (h i)) :=
  Sheet.tensorAll_cut (fun _ => W) h

end Wire

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
