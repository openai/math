module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.End
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Column algebra

In a test category, we have an object S and columns out of S indexed by
vectors of V. A post asserts linearity (over scalars acting on S)
and that for any basis the columns present the object as copies of S.

Here we won't even require the scalar action to be linear. Our tower
test will supply a genuine central action.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
noncomputable section
open _root_.CategoryTheory CategoryTheory Limits SharedCat Module

section

variable {K : Type*} [Field K]
variable (V : Type*) [AddCommGroup V] [Module K V]
variable {C : Type*} [Category* C] [Preadditive C] {S : C}

def Displays {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : C} (u : ι → (S ⟶ X)) : Prop :=
  ∃ v : ι → (X ⟶ S),
    (∀ i j, u i ≫ v j = if i = j then 𝟙 _ else 0) ∧
    ∑ i, v i ≫ u i = 𝟙 _

/-- Presentation as copies of S with K coefficients. -/
structure Post (a : K → (S ⟶ S)) (X : C) where
  col : V → (S ⟶ X)
  add (v w) : col (v+w) = col v + col w
  smul (k : K) (v) : col (k • v) = a k ≫ col v
  displays {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι K V) :
    Displays (fun i => col (b i))

namespace Displays

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {X Y : C} {u : ι → (S ⟶ X)}

lemma ext (d : Displays u) {f g : X ⟶ Y}
    (h : ∀ i, u i ≫ f = u i ≫ g) : f = g := by
  obtain ⟨v,-,t⟩ := d
  rw [← Category.id_comp f, ← Category.id_comp g, ← t]
  simp only [Preadditive.sum_comp, Category.assoc, h]

lemma extend (d : Displays u) (z : ι → (S ⟶ Y)) :
    ∃ f : X ⟶ Y, ∀ i, u i ≫ f = z i := by
  obtain ⟨v,r,-⟩ := d
  refine ⟨∑ i, v i ≫ z i, fun i => ?_⟩
  rw [Preadditive.comp_sum]
  simp_rw [← Category.assoc,r]
  rw [Finset.sum_eq_single i] <;> simp
  exact fun j e => by simp [Ne.symm e]

end Displays

namespace Post

variable {V} {a : K → (S ⟶ S)} {X Y Z : C} (c : Post V a X) (d : Post V a Y)
  (e : Post V a Z)

def plus : V →+ (S ⟶ X) := AddMonoidHom.mk' c.col c.add

lemma zero : c.col 0 = 0 := map_zero c.plus

lemma sum {ι : Type*} (s : Finset ι) (u : ι → V) :
    c.col (∑ i ∈ s, u i) = ∑ i ∈ s, c.col (u i) :=
  map_sum c.plus _ _

variable [FiniteDimensional K V]

lemma ext {f g : X ⟶ Y} (h : ∀ v, c.col v ≫ f = c.col v ≫ g) : f = g :=
  (c.displays (finBasis K V)).ext fun _ => h _

lemma exists_move (u : Module.End K V) :
    ∃ f : X ⟶ Y, ∀ v, c.col v ≫ f = d.col (u v) := by
  let b := finBasis K V
  obtain ⟨f,h⟩ := (c.displays b).extend fun i => d.col (u (b i))
  refine ⟨f,fun v => ?_⟩
  rw [← b.sum_repr v]
  simp only [sum, smul, Preadditive.sum_comp, map_sum, map_smul, Category.assoc,h]

def move (u : Module.End K V) : X ⟶ Y := (c.exists_move d u).choose

@[reassoc]
lemma col_move (u v) :
    c.col v ≫ c.move d u = d.col (u v) :=
  (c.exists_move d u).choose_spec v

lemma move_one : c.move c 1 = 𝟙 _ := by
  apply c.ext
  simp [col_move]

@[reassoc]
lemma move_move (u w) :
    c.move d u ≫ d.move e w = c.move e (w * u) := by
  apply c.ext
  simp only [col_move, col_move_assoc]
  intro; rfl

lemma move_zero : c.move d 0 = 0 := by
  apply c.ext
  simp [col_move, zero]

lemma move_add (u w) :
    c.move d (u+w) = c.move d u + c.move d w := by
  apply c.ext
  simp [col_move, Preadditive.comp_add, add]

/-- Column identification. -/
def iso : X ≅ Y where
  hom := c.move d 1
  inv := d.move c 1
  hom_inv_id := by rw [move_move,one_mul,move_one]
  inv_hom_id := by rw [move_move,one_mul,move_one]

@[reassoc]
lemma col_hom (v) : c.col v ≫ (c.iso d).hom = d.col v :=
  c.col_move d 1 v

@[reassoc]
lemma col_inv (v) : d.col v ≫ (c.iso d).inv = c.col v :=
  d.col_move c 1 v

/-- Action of endomorphisms. -/
def speed : Module.End K V →+* CategoryTheory.End X where
  toFun := c.move c
  map_add' := c.move_add c
  map_zero' := c.move_zero c
  map_one' := c.move_one
  map_mul' _ _ := (c.move_move c c ..).symm

end Post

end

namespace Post

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable {C : Type*} [Category* C] [Abelian C]
variable {S X Y : C} {a : K → (S ⟶ S)}
variable (c : Post V a X) (d : Post V a Y)

/-- Extend a row on a subspace. -/
lemma extend {ι : Type} [Fintype ι] (P : Submodule K V)
    (b : Basis ι K P) (z : ι → (S ⟶ Y)) :
    ∃ f : X ⟶ Y, ∀ i, c.col (b i) ≫ f = z i := by
  classical
  obtain ⟨Q,h⟩ := P.exists_isCompl
  let b' := (b.prod (finBasis K Q)).map (P.prodEquivOfIsCompl Q h)
  obtain ⟨f,e⟩ := (c.displays b').extend (Sum.elim z (fun _ => 0))
  refine ⟨f,fun i => ?_⟩
  simpa [b'] using e (.inl i)

omit [FiniteDimensional K V] in
lemma col_ext {ι : Type} [Fintype ι] (P : Submodule K V)
    (b : Basis ι K P) {f g : X ⟶ Y}
    (h : ∀ i, c.col (b i) ≫ f = c.col (b i) ≫ g)
    (w : P) :
    c.col w ≫ f = c.col w ≫ g := by
  rw [← b.sum_repr w]
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, sum, smul,
    Preadditive.sum_comp, Category.assoc,h]

lemma rk_move [Length C] (u : Module.End K V) :
    rk (c.move d u) = finrank K (LinearMap.range u) * len S := by
  let P := LinearMap.range u
  let b := finBasis K P
  let Z := fun (_ : Fin (finrank K P)) => S
  obtain ⟨f,e⟩ := d.extend P b (biproduct.ι Z)
  let g : ⨁ Z ⟶ Y := biproduct.desc fun i => d.col (b i)
  have col (w : P) : d.col w ≫ f ≫ g = d.col w := by
    simpa only [Category.comp_id] using d.col_ext P b (f:=f ≫ g) (g:=𝟙 _)
      (fun i => by rw [← Category.assoc,e]; exact by simp [g]) w
  have t : c.move d u ≫ f ≫ g = c.move d u :=
    c.ext fun v => by
      rw [col_move_assoc,col_move]
      exact col ⟨_,v,rfl⟩
  have : Epi (c.move d u ≫ f) := by
    constructor
    intro W p q h
    refine biproduct.hom_ext' _ _ fun i => ?_
    obtain ⟨v,hv⟩ := (b i).property
    simpa only [Category.assoc,col_move_assoc,hv,reassoc_of% e] using
      congrArg (c.col v ≫ ·) h
  calc
    rk (c.move d u) = rk (c.move d u ≫ f) := by
      apply le_antisymm _ (rk_comp_le_left ..)
      nth_rw 1 [← t]
      rw [← Category.assoc]
      exact rk_comp_le_left ..
    _ = len (⨁ Z) := (rk_eq_len_target_iff _).mpr this
    _ = _ := by rw [len_biproduct]; simp [Z,P]

end Post

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
