import OAI.Geometry.Skein.SpatialAlgebra.Reflection

/-!
Weight assignments form an indexing category for graded diagrams. Forgetting the weights admits a
section at weight zero.
-/

namespace OAI.CategoryTheory.WeightedDiagram

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open DG _root_.CategoryTheory MonoidalCategory Category
open OAI.Algebra.BigradedComplex BigradedDG

universe v u
variable {J : Type u} [Category.{v} J] [HasProjections J]

inductive WeightIndex
  | base
  | weighted

namespace WeightIndex

inductive Hom : WeightIndex → WeightIndex → Type
  | ident (p : WeightIndex) : WeightIndex.Hom p p
  | includeZero : WeightIndex.Hom .base .weighted
  | forget : WeightIndex.Hom .weighted .base
  | project : WeightIndex.Hom .weighted .weighted
  | projectForget : WeightIndex.Hom .weighted .base
  | forgetInclude : WeightIndex.Hom .weighted .weighted
  | projectForgetInclude : WeightIndex.Hom .weighted .weighted

def Hom.seq :
    {p q r : WeightIndex} → WeightIndex.Hom p q → WeightIndex.Hom q r → WeightIndex.Hom p r
  | _,_,_,.ident _,b => b
  | _,_,_,a,.ident _ => a
  | _,_,_,.includeZero,.forget | _,_,_,.includeZero,.projectForget => .ident .base
  | _,_,_,.includeZero,.project | _,_,_,.includeZero,.forgetInclude | _,_,_,.includeZero,.projectForgetInclude => .includeZero
  | _,_,_,.forget,.includeZero => .forgetInclude
  | _,_,_,.project,.forget | _,_,_,.project,.projectForget => .projectForget
  | _,_,_,.project,.project => .project
  | _,_,_,.project,.forgetInclude | _,_,_,.project,.projectForgetInclude => .projectForgetInclude
  | _,_,_,.projectForget,.includeZero => .projectForgetInclude
  | _,_,_,.forgetInclude,.forget | _,_,_,.forgetInclude,.projectForget => .forget
  | _,_,_,.forgetInclude,.project | _,_,_,.forgetInclude,.forgetInclude | _,_,_,.forgetInclude,.projectForgetInclude => .forgetInclude
  | _,_,_,.projectForgetInclude,.forget | _,_,_,.projectForgetInclude,.projectForget => .projectForget
  | _,_,_,.projectForgetInclude,.project | _,_,_,.projectForgetInclude,.forgetInclude | _,_,_,.projectForgetInclude,.projectForgetInclude => .projectForgetInclude

instance : SmallCategory WeightIndex where
  Hom := WeightIndex.Hom
  id := .ident
  comp := Hom.seq
  id_comp f := by cases f <;> rfl
  comp_id f := by cases f <;> rfl
  assoc f g h := by cases f <;> cases g <;> cases h <;> rfl

abbrev includeZero : base ⟶ weighted := Hom.includeZero

/-- Evaluate preserving arrows. -/
abbrev forget : weighted ⟶ base := Hom.forget

/-- Keep only weight-preserving arrows (on pure objects). -/
abbrev project : weighted ⟶ weighted := Hom.project

lemma includeZero_forget : includeZero ≫ forget = 𝟙 base := rfl

variable {C : Type u} [Category.{v} C]

lemma map_includeZero_forget (D : WeightIndex ⥤ C) : D.map includeZero ≫ D.map forget = 𝟙 _ := by
  rw [← D.map_comp, includeZero_forget, D.map_id]

variable (a b : C)

def objs : WeightIndex → C
  | .base => a
  | .weighted => b

variable {a b} (i : a ⟶ b) (p : b ⟶ a) (k : b ⟶ b)

def maps : ∀ {x y}, WeightIndex.Hom x y → (objs a b x ⟶ objs a b y)
  | _, _, .ident _ => 𝟙 _
  | _, _, .includeZero => i
  | _, _, .forget => p
  | _, _, .project => k
  | _, _, .projectForget => k ≫ p
  | _, _, .forgetInclude => p ≫ i
  | _, _, .projectForgetInclude => k ≫ p ≫ i

def diagram (ip : i ≫ p = 𝟙 _) (ik : i ≫ k = i) (kk : k ≫ k = k) :
    WeightIndex ⥤ C where
  obj := objs a b
  map := maps i p k
  map_id _ := rfl
  map_comp f g := by
    have ip' {x} (h : a ⟶ x) : i ≫ p ≫ h = h := by rw [← assoc, ip, id_comp]
    have ik' {x} (h : b ⟶ x) : i ≫ k ≫ h = i ≫ h := by rw [← assoc, ik]
    have kk' {x} (h : b ⟶ x) : k ≫ k ≫ h = k ≫ h := by rw [← assoc, kk]
    change maps i p k (Hom.seq f g) = _
    change WeightIndex.Hom _ _ at f g
    cases f <;> cases g <;>
      simp only [Hom.seq, maps, objs, assoc, comp_id, id_comp, ip, ik, kk, ip', ik', kk']

end WeightIndex

attribute [local instance] DGCat.relativeDK

structure CompleteSegal (A : SplitDiagram J DG.DGCat) : Prop where
  segal : A.Segal
  split_surj {x y z : J} {p : x ⟶ y} {q : x ⟶ z} (c : Cuts p q) :
    Function.Surjective (A.split c).obj
  completeAtUnary {x : J} (hx : arity x = 1) : (A.obj x).bundled.IsComplete

structure PureWeights {A B : SplitDiagram J DG.DGCat} (e : A ⟶ B) (v : B ⟶ A) (k : B ⟶ B) where
  Pure (x : J) : (B.obj x).Obj → ℤ → Prop

  active {x y : J} {u : x ⟶ y} (f : Active u) {a m} (h : Pure x a m) :
    Pure y ((B.map f).obj a) m
  split {x y z : J} {p : x ⟶ y} {q : x ⟶ z} (c : Cuts p q)
    {a b d i j} (hb : Pure y b i) (hd : Pure z d j)
    (w : (B.obj y ⊗ B.obj z).bundled.Isomorphic ((B.split c).obj a) (b, d)) :
    Pure x a (i+j)
  empty {x : J} (hx : IsEmpty (Slot x)) (a) : Pure x a 0
  isoOnH {x : J} {a b i} (h : Pure x a i) (w : (B.obj x).bundled.Isomorphic a b) : Pure x b i

  zero {x : J} (hx : arity x = 1) {a b i j} (ha : Pure x a i)
    (hb : Pure x b j) (lt : i < j) (u : (B.obj x).bundled.cohomology a b) : u = 0
  quasiOfLe {x : J} (hx : arity x = 1) {a b i j} (ha : Pure x a i)
    (hb : Pure x b j) (le : j ≤ i) : ((v.app x).map a b).QuasiIso
  vanishOfDecrease {x : J} (hx : arity x = 1) {a b i j} (ha : Pure x a i)
    (hb : Pure x b j) (lt : j < i) (u : (B.obj x).bundled.cohomology a b) :
    mapH ((k.app x).map a b) u = 0
  fixed {x : J} (hx : arity x = 1) {a i} (ha : Pure x a i) :
    (B.obj x).bundled.Isomorphic ((k.app x).obj a) a
  zeroSection {x : J} (hx : arity x = 1) (a) : Pure x ((e.app x).obj a) 0
  lift {x : J} (hx : arity x = 1) (a : (A.obj x).Obj) (m : ℤ) :
    ∃ b, Pure x b m ∧ (A.obj x).bundled.Isomorphic ((v.app x).obj b) a
  generates {x : J} (hx : arity x = 1) :
    (B.obj x).bundled.Generates (fun a : {a // ∃ i, Pure x a i} => a.val)

open OAI.Geometry.Skein.SpatialAlgebra

abbrev UnmarkedIndex := Index (allSignatures .bare)

abbrev ReflectedDiagrams := (reflect .bare).EquivariantObj

variable {S : PhasePair} (R : S.Reflection)

structure WeightSystem where
  diagram : WeightIndex ⥤ ReflectedDiagrams
  enter : (⟨S.globalDiagram .bare, R.mirror .bare⟩ : ReflectedDiagrams) ⟶ diagram.obj .base
  morita (x : UnmarkedIndex) : DGCat.MoritaEquivalence (enter.hom.app x)
  completeSegal (t : WeightIndex) : CompleteSegal (diagram.obj t).obj
  steps (t : WeightIndex) : PrismLocal (diagram.obj t).obj
  pureWeights : PureWeights (diagram.map WeightIndex.includeZero).hom (diagram.map WeightIndex.forget).hom (diagram.map WeightIndex.project).hom

end

end OAI.CategoryTheory.WeightedDiagram
