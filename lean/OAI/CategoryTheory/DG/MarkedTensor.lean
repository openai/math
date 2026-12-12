import Mathlib.CategoryTheory.Monoidal.Types.Basic
import OAI.CategoryTheory.BigradedDG.Morita.MultivariableFunctors
import OAI.CategoryTheory.DG.DGCat.QuasiEquivalence
import OAI.CategoryTheory.DG.MarkedDG.TensorArrows
import OAI.CategoryTheory.Monoidal.TensorQuotient

/-!
The symmetric monoidal structure on marked DG categories descends to the quotient forgetting the
marks.
-/

/-! Symmetric monoidal structure. -/

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor
open Function (Bijective Surjective Injective)
open OAI.Algebra.BigradedComplex BigradedDG

namespace MarkedDG
open ArrowMonoid ArrowUnit

open MonoidalCategory

variable {X Y Z X' Y' Z' : MarkedDG} {i j : X.Obj} {k l : Y.Obj} {m n : Z.Obj}

def tensorClass {A B : Cochain} (x : Morita.Cohomology A) (y : Morita.Cohomology B) :
    Morita.Cohomology (tensor A B) := Morita.crossProduct x y

def pair (x : X.dg.cohomHom i j) (y : Y.dg.cohomHom k l) : (X ⊗ Y).dg.cohomHom (i, k) (j, l) :=
  tensorClass x y

lemma tensor_pair (a : X ⟶ X') (b : Y ⟶ Y')
    (x : X.dg.cohomHom i j) (y : Y.dg.cohomHom k l) :
    (a ⊗ₘ b).map (pair x y) = pair (a.map x) (b.map y) :=
  tensor_map a b x y

section
variable {A B C : Cochain}

private lemma tensorClass_assoc (x : Morita.Cohomology A) (y : Morita.Cohomology B)
    (z : Morita.Cohomology C) :
    mapH (Tensor.assocIso _ _ _).hom (tensorClass (tensorClass x y) z) =
      tensorClass x (tensorClass y z) := by
  obtain ⟨_, _, rfl⟩ := A.surj x
  obtain ⟨_, _, rfl⟩ := B.surj y
  obtain ⟨_, _, rfl⟩ := C.surj z

  simp only [tensorClass, Morita.crossProduct, Pairing.H_cl, mapH_cl]
  exact Cochain.cl_congr _ (Tensor.assocIso_prod ..)

private lemma tensorClass_symm {d e} {x : Morita.Cohomology A} {y : Morita.Cohomology B}
    (gx : Morita.Homogeneous d x) (gy : Morita.Homogeneous e y) :
    mapH (Tensor.symmH ..) (tensorClass x y) =
      koszulSign d e • tensorClass y x := by
  rw [← gx.representative.class_eq, ← gy.representative.class_eq]
  simp only [tensorClass, Morita.crossProduct, Pairing.H_cl, mapH_cl]
  rw [← Cochain.cl_smul]
  exact Cochain.cl_congr _ (Tensor.symmH_eq A B gx.representative.degree gy.representative.degree)

open DGCat.TensorUnit

private lemma tensorClass_left (x : Morita.Cohomology A) :
    mapH (leftUnitorIso _).hom (tensorClass (Morita.scalarAlgebra.one ()) x) = x := by
  obtain ⟨z, _, rfl⟩ := A.surj x
  exact Cochain.cl_congr _ ((leftUnitor_hom A (Morita.scalarAlgebra.id ()) z).trans (one_smul _ z))

private lemma tensorClass_right (x : Morita.Cohomology A) :
    mapH (rightUnitorIso _).hom (tensorClass x (Morita.scalarAlgebra.one ())) = x := by
  obtain ⟨z, _, rfl⟩ := A.surj x
  exact Cochain.cl_congr _ ((rightUnitor_hom A z (Morita.scalarAlgebra.id ())).trans (one_smul _ z))

end

open BraidedCategory

def swap (X Y : MarkedDG) : X ⊗ Y ≅ Y ⊗ X :=
  Q.mapIso (β_ X.dgCat Y.dgCat)

attribute [local irreducible] Cochain.coh BigradedDG.tensor

private lemma strict_assoc_tensorClass {R S T : DG.DGCat} (a b : ((R.tensor S).tensor T).Obj)
    (x : Morita.Cohomology (R.homComplex a.1.1 b.1.1)) (y : Morita.Cohomology
        (S.homComplex a.1.2 b.1.2)) (z : Morita.Cohomology (T.homComplex a.2 b.2)) :
    (strict (α_ R S T).hom).map (i := a) (j := b) (tensorClass (tensorClass x y) z) =
      tensorClass x (tensorClass y z) :=
  (strict_map _ _).trans (tensorClass_assoc x y z)

lemma assoc_pair (x : X.dg.cohomHom i j) (y : Y.dg.cohomHom k l) (z : Z.dg.cohomHom m n) :
    (α_ X Y Z).hom.map (pair (pair x y) z) = pair x (pair y z) :=
  strict_assoc_tensorClass (R := X.dgCat) (S := Y.dgCat) (T := Z.dgCat) ((i, k), m)
    ((j, l), n) x y z

lemma left_pair (x : X.dg.cohomHom i j) :
    (λ_ X).hom.map (pair (X := 𝟙_ MarkedDG) (Morita.scalarAlgebra.one ()) x) = x :=
  (strict_map (λ_ X.dgCat).hom (pair (X := 𝟙_ MarkedDG) (Morita.scalarAlgebra.one ()) x)).trans
    (tensorClass_left x)

lemma right_pair (x : X.dg.cohomHom i j) :
    (ρ_ X).hom.map (pair (Y := 𝟙_ MarkedDG) x (Morita.scalarAlgebra.one ())) = x :=
  (strict_map (ρ_ X.dgCat).hom (pair (Y := 𝟙_ MarkedDG) x (Morita.scalarAlgebra.one ()))).trans
    (tensorClass_right x)

lemma swap_pair {d e} {x : X.dg.cohomHom i j} {y : Y.dg.cohomHom k l}
    (gx : Morita.Homogeneous d x) (gy : Morita.Homogeneous e y) :
    (swap X Y).hom.map (pair x y) = koszulSign d e • pair y x :=
  (strict_map (β_ X.dgCat Y.dgCat).hom (pair x y)).trans (tensorClass_symm gx gy)

lemma tensorUnitCode_val
    {p : ArrowUnit X.dg} {q : ArrowUnit Y.dg}
    (hp : RepresentsIso i j p) (hq : RepresentsIso k l q)
    {x : X.dg.cohomHom i j} {y : Y.dg.cohomHom k l}
    (hx : ↑p = tag x) (hy : ↑q = tag y) :
    (tensorCode i k p q : ArrowMonoid (X ⊗ Y).dg) = tag (pair x y) :=
  tensorUnitCode_val_of_tag hp hq hx hy

lemma one_val (X : MarkedDG) (i : X.Obj) :
    (↑(1 : ArrowUnit X.dg) : ArrowMonoid X.dg) = tag (X.dg.one i) :=
  (tag_one _).symm

lemma arrowUnit_val (a : X ⟶ Y)
    {p : ArrowUnit X.dg} {x : X.dg.cohomHom i j} (hx : ↑p = tag x) :
    (a.arrowUnit p : ArrowMonoid Y.dg) = tag (a.map x) := by
  rw [Hom.val_arrowUnit, hx, Hom.monoidMap_tag]

variable {p : ArrowUnit X.dg} {q : ArrowUnit Y.dg} {r : ArrowUnit Z.dg}

lemma assoc_tensorUnitCode (hp : RepresentsIso i j p) (hq : RepresentsIso k l q)
    (hr : RepresentsIso m n r) :
    (α_ X Y Z).hom.arrowUnit (tensorCode (i, k) m (tensorCode i k p q) r) =
      tensorCode i (k, m) p (tensorCode k m q r) := by
  obtain ⟨x, hx⟩ := hp.represents
  obtain ⟨y, hy⟩ := hq.represents
  obtain ⟨z, hz⟩ := hr.represents
  apply Units.ext
  rw [arrowUnit_val _ (tensorUnitCode_val (hp.tensorCode hq) hr
    (tensorUnitCode_val hp hq hx.symm hy.symm) hz.symm)]
  rw [tensorUnitCode_val (Y := Y ⊗ Z) hp (hq.tensorCode hr) hx.symm
      (tensorUnitCode_val hq hr hy.symm hz.symm)]
  exact congrArg tag (assoc_pair x y z)

lemma left_tensorUnitCode (hp : RepresentsIso i j p) :
    (λ_ X).hom.arrowUnit (tensorCode () i 1 p) = p := by
  obtain ⟨x, hx⟩ := hp.represents
  apply Units.ext
  rw [arrowUnit_val _ (tensorUnitCode_val (X := 𝟙_ MarkedDG) (representsIso_one.mpr rfl) hp
    (one_val _ ()) hx.symm), ← hx]
  exact congrArg tag (left_pair x)

lemma right_tensorUnitCode (hp : RepresentsIso i j p) :
    (ρ_ X).hom.arrowUnit (tensorCode i () p 1) = p := by
  obtain ⟨x, hx⟩ := hp.represents
  apply Units.ext
  rw [arrowUnit_val _ (tensorUnitCode_val hp (representsIso_one.mpr rfl)
    hx.symm (one_val (𝟙_ MarkedDG) ())), ← hx]
  exact congrArg tag (right_pair x)

lemma swap_tensorUnitCode (hp : RepresentsIso i j p) (hq : RepresentsIso k l q) :
    (swap X Y).hom.arrowUnit (tensorCode i k p q) = tensorCode k i q p := by
  obtain ⟨x, rfl⟩ := hp
  obtain ⟨y, rfl⟩ := hq
  apply Units.ext
  rw [arrowUnit_val _ (tensorUnitCode_val (representsIso_ofIso x) (representsIso_ofIso y) rfl rfl),
    tensorUnitCode_val (representsIso_ofIso y) (representsIso_ofIso x) rfl rfl,
    swap_pair x.degree y.degree, zero_koszulSign, one_smul]

lemma Comparison.pull {a b c d : X ⟶ Y} {p q : X.Obj → ArrowUnit Y.dg}
    (h : Comparison a c p) (k : Comparison b d q)
    (e : c = d) (w : ∀ i, p i = q i) : a = b := by
  cases e
  exact (h.congr w).symm.eq k.symm

section
variable {A B C D E F : DG.DGCat}

lemma strict_assoc (A B C : DG.DGCat) :
    strict (α_ A B C).hom = (α_ A.marked B.marked C.marked).hom := rfl

lemma strict_left (A : DG.DGCat) :
    strict (λ_ A).hom = (λ_ A.marked).hom := rfl

lemma strict_right (A : DG.DGCat) :
    strict (ρ_ A).hom = (ρ_ A.marked).hom := rfl

lemma strict_swap (A B : DG.DGCat) :
    strict (β_ A B).hom = (swap A.marked B.marked).hom := rfl

private lemma assoc_strict (f : A ⟶ D) (g : B ⟶ E) (h : C ⟶ F) :
    ((strict f ⊗ₘ strict g) ⊗ₘ strict h) ≫ (α_ _ _ _).hom =
      (α_ _ _ _).hom ≫ (strict f ⊗ₘ strict g ⊗ₘ strict h) := by
  simpa only [strict_comp, strict_tensor, strict_assoc]
    using congrArg strict (associator_naturality f g h)

lemma strict_whiskerLeft (A : DG.DGCat) (f : B ⟶ C) :
    strict (A ◁ f) = A.marked ◁ strict f :=
  strict_tensor (𝟙 A) f

lemma strict_whiskerRight (f : A ⟶ B) (C : DG.DGCat) :
    strict (f ▷ C) = strict f ▷ C.marked :=
  strict_tensor f (𝟙 C)

private lemma left_strict (f : A ⟶ B) :
    (𝟙 (𝟙_ MarkedDG) ⊗ₘ strict f) ≫ (λ_ _).hom = (λ_ _).hom ≫ strict f := by
  simpa only [strict_comp, strict_whiskerLeft, strict_left]
    using! congrArg strict (leftUnitor_naturality f)

private lemma right_strict (f : A ⟶ B) :
    (strict f ⊗ₘ 𝟙 (𝟙_ MarkedDG)) ≫ (ρ_ _).hom = (ρ_ _).hom ≫ strict f := by
  simpa only [strict_comp, strict_whiskerRight, strict_right]
    using! congrArg strict (rightUnitor_naturality f)

private lemma swap_strict (f : A ⟶ B) (g : C ⟶ D) :
    (strict f ⊗ₘ strict g) ≫ (swap _ _).hom = (swap _ _).hom ≫ (strict g ⊗ₘ strict f) := by
  simpa only [strict_comp, strict_tensor, strict_swap]
    using congrArg strict (braiding_naturality f g)

end

private lemma assoc_nat (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    ((f ⊗ₘ g) ⊗ₘ h) ≫ (α_ _ _ _).hom = (α_ _ _ _).hom ≫ (f ⊗ₘ g ⊗ₘ h) := by
  obtain ⟨A, a, s, _, da, ha⟩ := straighten f
  obtain ⟨B, b, t, _, db, hb⟩ := straighten g
  obtain ⟨C, c, u, _, dc, hc⟩ := straighten h
  refine (da.qff.tensor (db.qff.tensor dc.qff)).cancel (fun _ => rfl) ?_
  rw [assoc, ← assoc_strict s t u, ← assoc, tensor_comp, tensor_comp]
  rw [assoc (α_ _ _ _).hom, tensor_comp, tensor_comp]
  exact (((ha.tensor hb).tensor hc).post _).pull
    ((ha.tensor (hb.tensor hc)).pre _) (assoc_strict ..)
    (fun i => assoc_tensorUnitCode (ha.representsIso i.1.1) (hb.representsIso i.1.2) (hc.representsIso i.2))

lemma swap_nat (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊗ₘ g) ≫ (swap _ _).hom = (swap _ _).hom ≫ (g ⊗ₘ f) := by
  obtain ⟨A, a, s, _, da, ha⟩ := straighten f
  obtain ⟨B, b, t, _, db, hb⟩ := straighten g
  refine (db.qff.tensor da.qff).cancel (fun _ => rfl) ?_
  rw [assoc, ← swap_strict s t, ← assoc, tensor_comp]
  rw [assoc (swap _ _).hom, tensor_comp]
  exact ((ha.tensor hb).post _).pull
    ((hb.tensor ha).pre _) (swap_strict ..)
    (fun i => swap_tensorUnitCode (ha.representsIso i.1) (hb.representsIso i.2))

private lemma left_nat (f : X ⟶ X') :
    (𝟙 (𝟙_ MarkedDG) ⊗ₘ f) ≫ (λ_ _).hom = (λ_ _).hom ≫ f := by
  obtain ⟨A, a, s, _, da, ha⟩ := straighten f
  refine da.qff.cancel (fun _ => rfl) ?_
  rw [assoc, ← left_strict s, ← assoc, tensor_comp, id_comp, assoc (λ_ _).hom]
  exact (((Comparison.refl _).tensor ha).post _).pull
    (ha.pre _) (left_strict a) (fun i => left_tensorUnitCode (ha.representsIso i.2))

private lemma right_nat (f : X ⟶ X') :
    (f ⊗ₘ 𝟙 (𝟙_ MarkedDG)) ≫ (ρ_ _).hom = (ρ_ _).hom ≫ f := by
  obtain ⟨A, a, s, _, da, ha⟩ := straighten f
  refine da.qff.cancel (fun _ => rfl) ?_
  rw [assoc, ← right_strict s, ← assoc, tensor_comp, id_comp, assoc (ρ_ _).hom]
  exact ((ha.tensor (Comparison.refl _)).post _).pull
    (ha.pre _) (right_strict a) (fun i => right_tensorUnitCode (ha.representsIso i.1))

section
variable {A B C D : DG.DGCat} {U V : MarkedDG}

/-- Comparison of objects across `Q`. -/
def PresentsObject (A : DG.DGCat) (X : MarkedDG) : Prop := X = A.marked

lemma presentsObject (X : MarkedDG) : PresentsObject X.dgCat X := rfl

lemma PresentsObject.tensor (h : PresentsObject A X) (k : PresentsObject B Y) :
    PresentsObject (A ⊗ B) (X ⊗ Y) := by
  cases h; cases k; rfl

/-- Comparison of arrows across `Q`. -/
structure PresentsMorphism (f : A ⟶ B) (x : X ⟶ Y) : Prop where
  src : PresentsObject A X
  tgt : PresentsObject B Y
  eq : HEq (strict f) x

lemma presentsMorphism (f : A ⟶ B) : PresentsMorphism f (strict f) := ⟨rfl, rfl, .rfl⟩

lemma PresentsObject.id (h : PresentsObject A X) : PresentsMorphism (𝟙 A) (𝟙 X) := by
  cases h; exact ⟨rfl, rfl, .rfl⟩

variable {f : A ⟶ B} {x : X ⟶ Y}

lemma PresentsMorphism.comp {g : B ⟶ C} {y : Y ⟶ Z}
    (h : PresentsMorphism f x) (k : PresentsMorphism g y) :
    PresentsMorphism (f ≫ g) (x ≫ y) := by
  cases h.src; cases h.tgt; cases k.tgt
  rw [← eq_of_heq h.eq, ← eq_of_heq k.eq, ← strict_comp]
  exact presentsMorphism _

lemma PresentsMorphism.tensor {g : C ⟶ D} {u : U ⟶ V}
    (h : PresentsMorphism f x) (k : PresentsMorphism g u) :
    PresentsMorphism (f ⊗ₘ g) (x ⊗ₘ u) := by
  cases h.src; cases h.tgt; cases k.src; cases k.tgt
  rw [← eq_of_heq h.eq, ← eq_of_heq k.eq, ← strict_tensor]
  exact presentsMorphism _

lemma PresentsMorphism.right (h : PresentsMorphism f x) (k : PresentsObject C Z) :
    PresentsMorphism (f ▷ C) (x ▷ Z) := h.tensor k.id

lemma PresentsObject.whisker (k : PresentsObject C Z) (h : PresentsMorphism f x) :
    PresentsMorphism (C ◁ f) (Z ◁ x) := k.id.tensor h

namespace PresentsObject
variable (a : PresentsObject A X) (b : PresentsObject B Y) (c : PresentsObject C Z)
include a b c

lemma assoc : PresentsMorphism (α_ A B C).hom (α_ X Y Z).hom := by
  cases a; cases b; cases c; exact ⟨rfl, rfl, .rfl⟩

lemma assocInv : PresentsMorphism (α_ A B C).inv (α_ X Y Z).inv := by
  cases a; cases b; cases c; exact ⟨rfl, rfl, .rfl⟩

omit c

lemma swap : PresentsMorphism (β_ A B).hom (MarkedDG.swap X Y).hom := by
  cases a; cases b; exact ⟨rfl, rfl, .rfl⟩

omit b
lemma left : PresentsMorphism (λ_ A).hom (λ_ X).hom := by
  cases a; exact ⟨rfl, rfl, .rfl⟩

lemma right : PresentsMorphism (ρ_ A).hom (ρ_ X).hom := by
  cases a; exact ⟨rfl, rfl, .rfl⟩

end PresentsObject

lemma PresentsMorphism.transfer {g : A ⟶ B} {y : X ⟶ Y}
    (h : PresentsMorphism f x) (k : PresentsMorphism g y) (e : f = g) : x = y := by
  cases e
  exact eq_of_heq (h.eq.symm.trans k.eq)

end

instance : MonoidalCategory MarkedDG where
  tensorHom_def f g := by
    change _ = (f ⊗ₘ 𝟙 _) ≫ (𝟙 _ ⊗ₘ g)
    rw [tensor_comp, id_comp, comp_id]
  id_tensorHom_id := tensor_ids
  tensorHom_comp_tensorHom := tensor_comp
  whiskerLeft_id := tensor_ids
  id_whiskerRight := tensor_ids
  associator_naturality := assoc_nat
  leftUnitor_naturality := left_nat
  rightUnitor_naturality := right_nat
  pentagon W X Y Z := by
    let a := presentsObject W; let b := presentsObject X; let c := presentsObject Y; let d := presentsObject Z
    exact PresentsMorphism.transfer
      (((a.assoc b c).right d).comp ((a.assoc (b.tensor c) d).comp
        (a.whisker (b.assoc c d))))
      (((a.tensor b).assoc c d).comp (a.assoc b (c.tensor d)))
      (pentagon ..)
  triangle X Y := by
    let a := presentsObject X; let b := presentsObject Y
    exact PresentsMorphism.transfer
      ((a.assoc (show PresentsObject (𝟙_ DG.DGCat) (𝟙_ MarkedDG) from rfl) b).comp (a.whisker b.left))
      (a.right.right b) (triangle ..)

instance : BraidedCategory MarkedDG where
  braiding := swap
  braiding_naturality_right X _ _ f := swap_nat (𝟙 X) f
  braiding_naturality_left f Z := swap_nat f (𝟙 Z)
  hexagon_forward X Y Z := by
    let a := presentsObject X; let b := presentsObject Y; let c := presentsObject Z
    exact PresentsMorphism.transfer
      ((a.assoc b c).comp ((a.swap (b.tensor c)).comp (b.assoc c a)))
      (((a.swap b).right c).comp ((b.assoc a c).comp (b.whisker (a.swap c))))
      (hexagon_forward ..)
  hexagon_reverse X Y Z := by
    let a := presentsObject X; let b := presentsObject Y; let c := presentsObject Z
    exact PresentsMorphism.transfer
      ((a.assocInv b c).comp (((a.tensor b).swap c).comp (c.assocInv a b)))
      ((a.whisker (b.swap c)).comp ((a.assocInv c b).comp ((a.swap c).right b)))
      (hexagon_reverse ..)

instance : SymmetricCategory MarkedDG where
  symmetry X Y := by
    let a := presentsObject X; let b := presentsObject Y
    exact PresentsMorphism.transfer ((a.swap b).comp (b.swap a))
      (a.tensor b).id (SymmetricCategory.symmetry ..)

instance : Q.Monoidal := CoreMonoidal.toMonoidal {
  εIso := .refl _
  μIso _ _ := .refl _
  μIso_hom_natural_left f A := by
    simp only [CategoryTheory.Iso.refl_hom, comp_id, id_comp]
    exact (strict_whiskerRight f A).symm
  μIso_hom_natural_right A f := by
    simp only [CategoryTheory.Iso.refl_hom, comp_id, id_comp]
    exact (strict_whiskerLeft A f).symm
  associativity _ _ _ := by
    simp only [CategoryTheory.Iso.refl_hom, id_whiskerRight,
      MonoidalCategory.whiskerLeft_id, id_comp, comp_id]
    rfl
  left_unitality _ := by
    simp only [CategoryTheory.Iso.refl_hom, id_whiskerRight, id_comp]
    rfl
  right_unitality _ := by
    simp only [CategoryTheory.Iso.refl_hom, MonoidalCategory.whiskerLeft_id, id_comp]
    rfl
}

lemma Q_mu (A B : DG.DGCat) : LaxMonoidal.μ Q A B = 𝟙 _ := rfl

instance : Q.Braided where
  braided A B := by
    simp only [Q_mu, id_comp, comp_id]
    rfl

end MarkedDG

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor
open Function (Bijective Surjective Injective)
open OAI.Algebra.BigradedComplex BigradedDG

namespace MarkedDG
open ArrowMonoid ArrowUnit

instance : labels.Braided where
  ε := 𝟙 _
  η := 𝟙 _
  μ _ _ := 𝟙 _
  δ _ _ := 𝟙 _
  μ_natural_left _ _ := rfl
  μ_natural_right _ _ := rfl
  associativity _ _ _ := rfl
  left_unitality _ := rfl
  right_unitality _ := rfl
  δ_natural_left _ _ := rfl
  δ_natural_right _ _ := rfl
  oplax_associativity _ _ _ := rfl
  oplax_left_unitality _ := rfl
  oplax_right_unitality _ := rfl
  ε_η := rfl
  η_ε := rfl
  μ_δ _ _ := rfl
  δ_μ _ _ := rfl
  braided _ _ := rfl

lemma Q_qff {A B : DG.DGCat} (s : A ⟶ B) :
    QuasiFullyFaithful (Q.map s) ↔ DGCat.QuasiFullyFaithful s := qff_strict s

lemma Q_dk {A B : DG.DGCat} (s : A ⟶ B) :
    DKEquivalence (Q.map s) ↔ DGCat.DKEquivalence s := by
  constructor
  · intro h
    refine ⟨(Q_qff s).mp h.qff, fun y => ?_⟩
    obtain ⟨x, _, p⟩ := h.cover y
    exact ⟨x, ⟨p.iso.symm⟩⟩
  · intro h
    refine ⟨(Q_qff s).mpr h.1, fun y => ?_⟩
    obtain ⟨x, ⟨i⟩⟩ := h.2 y
    exact ⟨x, _, representsIso_ofIso i.symm⟩

lemma dk_strict {A B : DG.DGCat} (s : A ⟶ B) :
    DKEquivalence (strict s) ↔ DGCat.DKEquivalence s := Q_dk s

end MarkedDG

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000

open _root_.CategoryTheory Category Functor MonoidalCategory BraidedCategory
open DG.MarkedDG

def DG.MarkedDG.unmarked : HomRel MarkedDG :=
  fun _ _ f g => ∃ p, Comparison f g p

instance : Monoidal.TensorQuotient.Stable unmarked where
  comp_left f _ _ h := h.elim fun _ hp => ⟨_, hp.pre f⟩
  comp_right g h := h.elim fun _ hp => ⟨_, hp.post g⟩
  equivalence :=
    ⟨fun f => ⟨_, Comparison.refl f⟩, fun h => h.elim fun _ hp => ⟨_, hp.symm⟩,
      fun h k => h.elim fun _ hp => k.elim fun _ hq => ⟨_, hp.trans hq⟩⟩
  tensor h k := h.elim fun _ hp => k.elim fun _ hq => ⟨_, hp.tensor hq⟩

/-- The category of enhanced functors up to (unmarked) derived equivalence. -/
abbrev DG.UnmarkedDG := CategoryTheory.Quotient unmarked

/-- Strictly monoidal quotient. -/
abbrev DG.UnmarkedDG.U : DG.MarkedDG ⥤ UnmarkedDG := CategoryTheory.Quotient.functor unmarked

open DG.UnmarkedDG

variable {X Y : DG.MarkedDG}

lemma DG.UnmarkedDG.eq_iff {a b : X ⟶ Y} :
    U.map a = U.map b ↔ ∃ p, Comparison a b p :=
  CategoryTheory.Quotient.functor_map_eq_iff _ a b

lemma DG.MarkedDG.Comparison.unmarkedDG {a b : X ⟶ Y} {p} (e : Comparison a b p) :
    U.map a = U.map b :=
  eq_iff.mpr ⟨_, e⟩

lemma DG.MarkedDG.QuasiFullyFaithful.unmarkedDG {f : X ⟶ Y} (ff : QuasiFullyFaithful f) :
    Mono (U.map f) where
  right_cancellation {Z} g h eq := by
    obtain ⟨g, rfl⟩ := U.map_surjective (X := Z.as) (Y := X) g
    obtain ⟨h, rfl⟩ := U.map_surjective (X := Z.as) (Y := X) h
    obtain ⟨_, e⟩ := (eq_iff (a := g ≫ f) (b := h ≫ f)).mp eq
    obtain ⟨_, v, _⟩ := ff.comparison_lift e
    exact v.unmarkedDG

lemma DG.MarkedDG.DKEquivalence.unmarkedDG {f : X ⟶ Y} (h : DKEquivalence f) : IsIso (U.map f) := by
  have := h.qff.unmarkedDG
  obtain ⟨g, _, e⟩ := h.lift (𝟙 Y)
  have l : U.map g ≫ U.map f = 𝟙 _ := e.unmarkedDG.symm
  exact ⟨_, by rw [← cancel_mono (U.map f), assoc, l, comp_id, id_comp], l⟩

variable {I J K L : Type} {A : BigradedDG.Morita.IndexedCategory I}
  {B : BigradedDG.Morita.IndexedCategory J}

abbrev BigradedDG.Morita.IndexedCategory.unindexed (A : BigradedDG.Morita.IndexedCategory I) :
    DG.UnmarkedDG :=
  U.obj A.indexed

def BigradedDG.Morita.QuasiFunctor.unmarked {f : I → J} (F : BigradedDG.Morita.QuasiFunctor A B f) :
    A.unindexed ⟶ B.unindexed :=
  U.map F.markedMap

lemma DG.UnmarkedDG.eq_iff_bimoduleIso {f g : I → J} {F : BigradedDG.Morita.QuasiFunctor A B f}
    {G : BigradedDG.Morita.QuasiFunctor A B g} :
    F.unmarked = G.unmarked ↔ Nonempty (BigradedDG.Morita.DerivedEquivalence F.bimodule
        G.bimodule) := by
  rw [BigradedDG.Morita.QuasiFunctor.unmarked, BigradedDG.Morita.QuasiFunctor.unmarked, eq_iff]
  simp only [comparison_marked]
  constructor
  · rintro ⟨_, _, _, ⟨d⟩⟩; exact ⟨d.eqv⟩
  · rintro ⟨d⟩
    let F' : BigradedDG.Morita.BundledCategory.QuasiFunctor ⟨_, A⟩ ⟨_, B⟩ := ⟨_, F⟩
    let G' : BigradedDG.Morita.BundledCategory.QuasiFunctor ⟨_, A⟩ ⟨_, B⟩ := ⟨_, G⟩
    let e := BigradedDG.Morita.BundledCategory.CohomologyNatIso.ofDerivedIso F' G' d
    exact ⟨fun i => DG.ArrowUnit.ofIso (e.app i), e.app, fun _ => rfl,
      ⟨⟨d, fun i => (BigradedDG.Morita.BundledCategory.CohomologyNatIso.ofDerivedIso_mark (F := F') (G := G') d i).symm⟩⟩⟩

lemma DG.UnmarkedDG.thenA {C : BigradedDG.Morita.IndexedCategory K} {f : I → J} {g : J → K}
    (F : BigradedDG.Morita.QuasiFunctor A B f) (G : BigradedDG.Morita.QuasiFunctor B C g) :
    (F.compose G).unmarked = F.unmarked ≫ G.unmarked := rfl

lemma DG.UnmarkedDG.box {C : BigradedDG.Morita.IndexedCategory K}
    {D : BigradedDG.Morita.IndexedCategory L} {f : I → K} {g : J → L}
    (F : BigradedDG.Morita.QuasiFunctor A C f) (G : BigradedDG.Morita.QuasiFunctor B D g) :
    (F.tensor G).unmarked = F.unmarked ⊗ₘ G.unmarked :=
  congrArg U.map (marked_box F G)

@[elab_as_elim]
lemma DG.UnmarkedDG.induction {motive : (A.unindexed ⟶ B.unindexed) → Prop}
    (a : A.unindexed ⟶ B.unindexed)
    (unnamed : ∀ (f : I → J) (F : BigradedDG.Morita.QuasiFunctor A B f), motive F.unmarked) :
    motive a := by
  obtain ⟨a, rfl⟩ := U.map_surjective a
  induction a using DG.MarkedDG.induction with | named => exact unnamed ..

/-- From strict maps. -/
abbrev DG.UnmarkedDG.forgetMarks : DG.DGCat ⥤ UnmarkedDG := Q ⋙ U

lemma DG.UnmarkedDG.strict_tensor {A B C D : DG.DGCat} (s : A ⟶ C) (t : B ⟶ D) :
    forgetMarks.map (s ⊗ₘ t) = forgetMarks.map s ⊗ₘ forgetMarks.map t :=
  congrArg U.map (DG.MarkedDG.strict_tensor s t)

lemma DG.UnmarkedDG.strict_iso {A B : DG.DGCat} {f : A ⟶ B} (hf : DG.DGCat.DKEquivalence f) :
    IsIso (forgetMarks.map f) :=
  ((Q_dk _).mpr hf).unmarkedDG

lemma DG.UnmarkedDG.U_tensor {X Y Z W : DG.MarkedDG} (a : X ⟶ Y) (b : Z ⟶ W) :
    U.map (a ⊗ₘ b) = U.map a ⊗ₘ U.map b := rfl

end

end OAI.CategoryTheory
