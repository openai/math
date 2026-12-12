import OAI.CategoryTheory.BigradedDG.KernelAdjunctions
import OAI.CategoryTheory.DG.MoritaBicategory

/-!
Invertible defects in the triangle identities can be absorbed into the unit of a bicategorical
adjunction.
-/

/-!
## Normalizing triangle identities

If unit-counit produce invertible defects on the two triangle identities, normalize unit for
a true adjunction.
-/

namespace OAI.CategoryTheory.DG.TriangleCorrection

noncomputable section

open _root_.CategoryTheory Category Bicategory

variable {B : Type*} [Bicategory B] {a b : B} {f : a ⟶ b} {g : b ⟶ a}
  (u : 𝟙 a ⟶ f ≫ g) (v : g ≫ f ⟶ 𝟙 b)

def leftTriangle : f ⟶ f :=
  (λ_ _).inv ≫ u ▷ f ≫ (α_ _ _ _).hom ≫ f ◁ v ≫ (ρ_ _).hom

def rightTriangle : g ⟶ g :=
  (ρ_ _).inv ≫ g ◁ u ≫ (α_ _ _ _).inv ≫ v ▷ g ≫ (λ_ _).hom

lemma triangle_compat :
    u ≫ leftTriangle u v ▷ g = u ≫ f ◁ rightTriangle u v := by
  unfold leftTriangle rightTriangle
  calc
    _ = 𝟙 _ ⊗≫ (𝟙 a ◁ u ≫ u ▷ (f ≫ g)) ⊗≫ f ◁ v ▷ g ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

lemma leftCorrection (k : f ⟶ f) :
    leftTriangle (u ≫ k ▷ g) v = leftTriangle u v ≫ k := by
  unfold leftTriangle
  calc
    _ = (λ_ _).inv ≫ u ▷ f ≫ (α_ _ _ _).hom ≫
      (k ▷ (g ≫ f) ≫ f ◁ v) ≫ (ρ_ _).hom := by bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

lemma rightCorrection (k : g ⟶ g) :
    rightTriangle (u ≫ f ◁ k) v = rightTriangle u v ≫ k := by
  unfold rightTriangle
  calc
    _ = (ρ_ _).inv ≫ g ◁ u ≫ (α_ _ _ _).inv ≫
      ((g ≫ f) ◁ k ≫ v ▷ g) ≫ (λ_ _).hom := by bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

lemma corrected [IsIso (leftTriangle u v)] [IsIso (rightTriangle u v)] :
    u ≫ inv (leftTriangle u v) ▷ g = u ≫ f ◁ inv (rightTriangle u v) := by
  rw [← cancel_mono (f ◁ rightTriangle u v), assoc, assoc,
    ← whiskerLeft_comp, IsIso.inv_hom_id, whiskerLeft_id, comp_id,
    ← whisker_exchange, ← assoc, ← triangle_compat,
    assoc, ← comp_whiskerRight, IsIso.hom_inv_id,
    id_whiskerRight, comp_id]

lemma left (h : leftTriangle u v = 𝟙 _) :
    leftZigzag u v = (λ_ _).hom ≫ (ρ_ _).inv := by
  calc
    _ = (λ_ _).hom ≫ leftTriangle u v ≫ (ρ_ _).inv := by
      unfold leftTriangle leftZigzag; bicategory
    _ = _ := by rw [h,id_comp]

lemma right (h : rightTriangle u v = 𝟙 _) :
    rightZigzag u v = (ρ_ _).hom ≫ (λ_ _).inv := by
  calc
    _ = (ρ_ _).hom ≫ rightTriangle u v ≫ (λ_ _).inv := by
      unfold rightTriangle rightZigzag; bicategory
    _ = _ := by rw [h,id_comp]

def adj [IsIso (leftTriangle u v)] [IsIso (rightTriangle u v)] : f ⊣ g where
  unit := u ≫ inv (leftTriangle u v) ▷ g
  counit := v
  left_triangle := left _ _ (by rw [leftCorrection, IsIso.hom_inv_id])
  right_triangle := right _ _ (by rw [corrected, rightCorrection, IsIso.hom_inv_id])

end

end OAI.CategoryTheory.DG.TriangleCorrection

/-! Cohomology calculations in the bicategory and the two triangle defects. -/

namespace OAI.CategoryTheory

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open DG _root_.CategoryTheory Category

variable {I J K L : Type} {A : BigradedDG.Morita.IndexedCategory I}
  {B : BigradedDG.Morita.IndexedCategory J} {C : BigradedDG.Morita.IndexedCategory K}
  {D : BigradedDG.Morita.IndexedCategory L}

namespace DG.DerivedHom
open MoritaObj.Coherence

variable {P P' : BigradedDG.Morita.Bimodule A B} {Q : BigradedDG.Morita.Bimodule B C}
  {R : BigradedDG.Morita.Bimodule C D}
    {i i' : I} {j j' : J} {k : K} {m : L}

lemma fiberH_leftAct (u : DerivedHom P P') (a : A.cohomHom i i') (x : P.cohomology i j) :
    fiberH u (a ▷ x) = a ▷ fiberH u x := by
  obtain ⟨z, rfl⟩ := exists_zigzag u
  rw [BigradedDG.Morita.Zigzag.derivedHom_cohomology,
      BigradedDG.Morita.Zigzag.derivedHom_cohomology, BigradedDG.Morita.Zigzag.leftAction]

lemma fiberH_rightAct (u : DerivedHom P P') (x : P.cohomology i j) (b : B.cohomHom j' j) :
    fiberH u (x ◁ b) = fiberH u x ◁ b := by
  obtain ⟨z, rfl⟩ := exists_zigzag u
  rw [BigradedDG.Morita.Zigzag.derivedHom_cohomology,
      BigradedDG.Morita.Zigzag.derivedHom_cohomology, BigradedDG.Morita.Zigzag.rightAction]

lemma fiberH_l (a : A.diagonal.cohomology i' i) (x : P.cohomology i j) :
    fiberH (l P).hom (a ⋈ x) = (show A.cohomHom i i' from a) ▷ x :=
  (P.leftUnit.derivedHom_cohomology _).trans (P.leftUnit_barPairing ..)

lemma fiberH_l_inv (x : P.cohomology i j) :
    fiberH (l P).inv x = A.diagonalUnit i ⋈ x :=
  (P.leftUnit.symm.derivedHom_cohomology _).trans (P.leftUnit_symm ..)

lemma fiberH_r (x : P.cohomology i j) (b : B.diagonal.cohomology j j') :
    fiberH (r P).hom (x ⋈ b) = x ◁ (show B.cohomHom j' j from b) :=
  (P.rightUnit.derivedHom_cohomology _).trans (P.rightUnit_barPairing ..)

lemma fiberH_r_inv (x : P.cohomology i j) :
    fiberH (r P).inv x = x ⋈ B.diagonalUnit j :=
  (P.rightUnit.symm.derivedHom_cohomology _).trans (P.rightUnit_symm ..)

lemma fiberH_α (x : P.cohomology i j) (y : Q.cohomology j k) (z : R.cohomology k m) :
    fiberH (α P Q R).hom ((x ⋈ y) ⋈ z) = x ⋈ y ⋈ z :=
  ((BigradedDG.Morita.barAssociator P Q R).symm.derivedHom_cohomology _).trans
    (BigradedDG.Morita.barAssociator_symm_pair ..)

lemma fiberH_α_inv (x : P.cohomology i j) (y : Q.cohomology j k) (z : R.cohomology k m) :
    fiberH (α P Q R).inv (x ⋈ y ⋈ z) = (x ⋈ y) ⋈ z :=
  ((BigradedDG.Morita.barAssociator P Q R).derivedHom_cohomology _).trans
    (BigradedDG.Morita.barAssociator_pair ..)

end DG.DerivedHom

namespace BigradedDG.Morita.RightAdjoint
open DG.DerivedHom DG.MoritaObj.Coherence

variable {f : I → J} {F : QuasiFunctor A B f} (d : RightAdjoint F)

/-- Left triangle defect for the raw unit. -/
def leftTriangle : DerivedHom F.bimodule F.bimodule :=
  TriangleCorrection.leftTriangle (f := F.bimodule.morita) (g := d.bimodule.morita)
    d.unit.derivedHom.morita d.counit.derivedHom.morita

def rightTriangle : DerivedHom d.bimodule d.bimodule :=
  TriangleCorrection.rightTriangle (f := F.bimodule.morita) (g := d.bimodule.morita)
    d.unit.derivedHom.morita d.counit.derivedHom.morita

attribute [local irreducible] Bimodule.comp Bimodule.barMap α l r append prepend

lemma leftTriangle_t (i) : d.leftTriangle.fiberH (F.mark i) = F.mark i := by
  change fiberH ((l _).inv ≫ append d.unit.derivedHom F.bimodule ≫ (α _ _ _).hom ≫
    prepend F.bimodule d.counit.derivedHom ≫ (r _).hom) (F.mark i) = F.mark i
  simp only [fiberH_comp, fiberH_l_inv, append_barPair, Zigzag.derivedHom_cohomology, d.unit_point,
      fiberH_α,
    prepend_barPair, generator_contract, fiberH_r]
  exact rightAction_one _

lemma rightTriangle_generator (i) : d.rightTriangle.fiberH (d.generator i) = d.generator i := by
  change fiberH ((r _).inv ≫ prepend d.bimodule d.unit.derivedHom ≫ (α _ _ _).inv ≫
    append d.counit.derivedHom d.bimodule ≫ (l _).hom) (d.generator i) = d.generator i
  simp only [fiberH_comp, fiberH_r_inv, prepend_barPair, Zigzag.derivedHom_cohomology, d.unit_point,
      fiberH_α_inv,
    append_barPair, generator_contract, fiberH_l]
  exact one_leftAction _

lemma leftTriangle_h {i j} (x : F.bimodule.cohomology i j) : d.leftTriangle.fiberH x = x := by
  obtain ⟨x, rfl⟩ := (F.universal i j).surjective x
  rw [fiberH_rightAct, leftTriangle_t]

lemma rightTriangle_h {i j} (x : d.bimodule.cohomology j i) : d.rightTriangle.fiberH x = x := by
  obtain ⟨x, rfl⟩ := ((d.generator_corepresentable i).bij j).surjective x
  rw [fiberH_leftAct, rightTriangle_generator]

end BigradedDG.Morita.RightAdjoint

end

end OAI.CategoryTheory
