module

public import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.mappingCone.Cone
public import OAI.NumberTheory.BirchSwinnertonDyer.LongExact
public import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact

/-!
# Mapping cone long exact sequence

This is the ordinary LES with connecting map from the cone to
the shifted source (minus projection; follows mathlib's triangle sign).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Pretriangulated BSD.SharedCat

namespace CochainComplex
open _root_.CochainComplex

open HomologicalComplex

variable {D : Type*} [Category* D] [Abelian D]
  {A B C A' B' C' : CochainComplex D ℤ}

/-- Cohomology of a shift. -/
def HShift (K : CochainComplex D ℤ) (n i j : ℤ) (h : i + n = j) :
    (K⟦n⟧).homology i ≅ K.homology j :=
  ((homologyFunctor D _ 0).shiftIso n i j (by omega)).app K

@[reassoc]
lemma HShift_naturality (f : A ⟶ B) (n i j) (h : i + n = j) :
    homologyMap (f⟦n⟧') i ≫ (HShift B n i j h).hom =
      (HShift A n i j h).hom ≫ homologyMap f j :=
  ((homologyFunctor D _ 0).shiftIso n i j (by omega)).hom.naturality f

section triangle

open HomotopyCategory

variable (T : Triangle (CochainComplex D ℤ))

/-- Image triangle in the homotopy category. -/
abbrev upToHomotopy :=
  (quotient D (.up ℤ)).mapTriangle.obj T

variable (hT : upToHomotopy T ∈ distTriang _)

/-- LES in the homotopy category. -/
def homotopyLES :
    LES (fun i => (HomotopyCategory.homologyFunctor D _ i).map (upToHomotopy T).mor₁)
      (fun i => (HomotopyCategory.homologyFunctor D _ i).map (upToHomotopy T).mor₂) :=
  let F := HomotopyCategory.homologyFunctor D (.up ℤ) 0
  { δ' := F.homologySequenceδ _
    exact₁' := fun i j h => (F.homologySequence_exact₁ _ hT i j h).pair
    exact₂ := fun i => (F.homologySequence_exact₂ _ hT i).pair
    exact₃' := fun i j h => (F.homologySequence_exact₃ _ hT i j h).pair }

/-- LES for a triangle in complexes distinguished up to homotopy. -/
def triangleLES : ComplexLES T.mor₁ T.mor₂ :=
  (homotopyLES T hT).ofIso
    (fun i => (homologyFunctorFactors D _ i).app _)
    (fun i => (homologyFunctorFactors D _ i).app _)
    (fun i => (homologyFunctorFactors D _ i).app _)
    (fun i => ((homologyFunctorFactors D _ i).hom.naturality T.mor₁).symm)
    (fun i => ((homologyFunctorFactors D _ i).hom.naturality T.mor₂).symm)

set_option backward.isDefEq.respectTransparency false in
/-- Transferring formulas to the triangle LES. -/
lemma triangleLES_δ_eq (i j : ℤ) (hij : i + 1 = j)
    (d : T.obj₃.homology i ⟶ T.obj₁.homology j)
    (h : (HomotopyCategory.homologyFunctor D _ 0).homologySequenceδ (upToHomotopy T) i j hij =
      (homologyFunctorFactors D _ i).hom.app _ ≫ d ≫
        (homologyFunctorFactors D _ j).inv.app _) :
    (triangleLES T hT).δ' i j hij = d := by
  change (homologyFunctorFactors D _ i).inv.app _ ≫
    (HomotopyCategory.homologyFunctor D _ 0).homologySequenceδ (upToHomotopy T) i j hij ≫
    (homologyFunctorFactors D _ j).hom.app _ = d
  rw [h, Category.assoc, Category.assoc, Iso.inv_hom_id_app, Iso.inv_hom_id_app_assoc]
  exact Category.comp_id d

lemma triangleLES_δ (i j : ℤ) (h : i + 1 = j) :
    (triangleLES T hT).δ' i j h =
      homologyMap T.mor₃ i ≫ (HShift T.obj₁ 1 i j h).hom :=
  triangleLES_δ_eq T hT i j h _ (homologySequenceδ_quotient_mapTriangle_obj T i j h)

lemma triangleLES_ladder
    (T' : Triangle (CochainComplex D ℤ)) (hT' : upToHomotopy T' ∈ distTriang _)
    (a : T.obj₁ ⟶ T'.obj₁) (b : T.obj₂ ⟶ T'.obj₂) (c : T.obj₃ ⟶ T'.obj₃)
    (h₁ : Homotopy (a ≫ T'.mor₁) (T.mor₁ ≫ b))
    (h₂ : Homotopy (b ≫ T'.mor₂) (T.mor₂ ≫ c))
    (h₃ : Homotopy (c ≫ T'.mor₃) (T.mor₃ ≫ a⟦(1 : ℤ)⟧')) :
    (triangleLES T hT).ComplexLadder (triangleLES T' hT') a b c where
  comm₁ i := by rw [← homologyMap_comp, ← homologyMap_comp, h₁.homologyMap_eq]
  comm₂ i := by rw [← homologyMap_comp, ← homologyMap_comp, h₂.homologyMap_eq]
  comm₃' i j h := by
    rw [triangleLES_δ, triangleLES_δ, ← Category.assoc, ← homologyMap_comp, h₃.homologyMap_eq,
      homologyMap_comp, Category.assoc, HShift_naturality, Category.assoc]

end triangle

namespace mappingCone
open _root_.CochainComplex.mappingCone

variable (f : A ⟶ B) (f' : A' ⟶ B') (a : A ⟶ A') (b : B ⟶ B')

/-- Cone LES. The connecting map uses the negative projection, as in
`mappingCone.triangle`. -/
def les : ComplexLES f (inr f) :=
  triangleLES (triangle f) (HomotopyCategory.mappingCone_triangleh_distinguished f)

lemma les_δ (i j) (h : i + 1 = j) :
    (les f).δ' i j h = homologyMap (triangle f).mor₃ i ≫ (HShift A 1 i j h).hom :=
  triangleLES_δ _ _ i j h

lemma ladder (h : f ≫ b = a ≫ f') :
    (les f).ComplexLadder (les f') a b (map f f' a b h) := by
  let t := triangleMap f f' a b h
  exact triangleLES_ladder _ _ _ _ t.hom₁ t.hom₂ t.hom₃
    (.ofEq t.comm₁.symm) (.ofEq t.comm₂.symm) (.ofEq t.comm₃.symm)

variable {f f' a b} in
lemma ladderOfHomotopy (H : Homotopy (f ≫ b) (a ≫ f')) :
    (les f).ComplexLadder (les f') a b (mapOfHomotopy H) :=
  triangleLES_ladder (triangle f) _ (triangle f') _ _ _ _ H.symm
    (.ofEq (triangleMapOfHomotopy_comm₂ H).symm)
    (.ofEq (triangleMapOfHomotopy_comm₃ H))

lemma map_quasiIso (h : f ≫ b = a ≫ f') (ha : QuasiIso a) (hb : QuasiIso b) :
    QuasiIso (map f f' a b h) :=
  (ladder f f' a b h).quasiIso₃ hb ha

variable {f} {g : B ⟶ C}

/-- SES connecting maps agree with cone connecting maps via the canonical
quasi-isomorphism `descShortComplex`. -/
lemma les_δ_eq_ses (h : IsSES f g) (i j) (hij : i + 1 = j) :
    (les f).δ' i j hij =
      homologyMap (descShortComplex h.sc) i ≫ h.les.δ' i j hij := by
  apply triangleLES_δ_eq (triangle f)
  exact (homologySequenceδ_triangleh h.shortExact i j hij).trans
    (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm)

lemma ladder_desc (h : IsSES f g) :
    (les f).ComplexLadder h.les (𝟙 _) (𝟙 _) (descShortComplex h.sc) where
  comm₁ i := by simp
  comm₂ i := by
    rw [homologyMap_id, Category.id_comp, ← homologyMap_comp]
    exact congrArg (fun k => homologyMap k i) (inr_descShortComplex h.sc).symm
  comm₃' i j hij := by rw [les_δ_eq_ses h, homologyMap_id, Category.comp_id]

variable (f)

lemma isStrictlyGE_bound (n) (hb : B.IsStrictlyGE n) (ha : A.IsStrictlyGE (n+1)) :
    (mappingCone f).IsStrictlyGE n := by
  rw [isStrictlyGE_iff]
  intro i hi
  rw [isZero_X_iff]
  exact ⟨A.isZero_of_isStrictlyGE (n+1) _ (by omega), B.isZero_of_isStrictlyGE n _ hi⟩

lemma isStrictlyLE_bound (n) (hb : B.IsStrictlyLE n) (ha : A.IsStrictlyLE (n+1)) :
    (mappingCone f).IsStrictlyLE n := by
  rw [isStrictlyLE_iff]
  intro i hi
  rw [isZero_X_iff]
  exact ⟨A.isZero_of_isStrictlyLE (n+1) _ (by omega), B.isZero_of_isStrictlyLE n _ hi⟩

variable {J : Type*} [Category* J] {X Y : ChDiagram J D} (u : X ⟶ Y)

/-- Cone LES as diagrams. -/
def diagramLES :
    LES (fun i => Functor.whiskerRight u (homologyFunctor _ _ i))
      (fun i => Functor.whiskerRight (diagramInr u) (homologyFunctor _ _ i)) :=
  LES.assemble (fun j => les (u.app j)) (fun α => ladder _ _ _ _ (u.naturality α).symm)

end mappingCone
end CochainComplex

end OAI.NumberTheory.BirchSwinnertonDyer
