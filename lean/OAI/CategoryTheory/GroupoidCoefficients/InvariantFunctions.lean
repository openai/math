import OAI.CategoryTheory.DG.Pointing
import OAI.CategoryTheory.FilteredDG.IndexedDG
import OAI.CategoryTheory.GroupoidCoefficients.GroupoidSystems
import OAI.Geometry.ExoticSphere.JetCharts.InvariantSections

/-!
Evaluation at the unit compares invariant coordinate functions with the endomorphisms of the marked
object.
-/

/-! Vacuum algebra for a site. -/

namespace OAI.CategoryTheory.GroupoidCoefficients

noncomputable section

set_option genInjectivity false

open scoped Classical
open Function

open _root_.CategoryTheory OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Graded DG
  OAI.Geometry.Skein.EnhancedSewing FilteredDG OAI.RepresentationTheory.Algebraic

variable {h h' : PhaseMode}

namespace EquivariantDGA

variable {I J : Type} (A : LabelledDGA h I)

abbrev markedCategory : IndexedDG Unit :=
  ⟨A.dgCategory, fun _ => LabelledWord.empty⟩

abbrev vacuumEnd : BigradedDG.Morita.DGAlgebra :=
  IndexedDG.endAlgebra.obj A.markedCategory

namespace Map

variable {A} {B : LabelledDGA h J} {f : I → J}

def postMarkedCategory (m : A.Map B (pullCoordinates f)) : A.markedCategory ⟶ B.markedCategory :=
  ⟨m.post, fun _ => LabelledWord.push_empty _⟩

def postVacuumEnd (m : A.Map B (pullCoordinates f)) : A.vacuumEnd ⟶ B.vacuumEnd :=
  IndexedDG.endAlgebra.map m.postMarkedCategory

end Map

end EquivariantDGA

universe u v
variable {J : Type u} [Category.{v} J] [HasProjections J]

def diagramGenerators {L : SlotSystem J} {D : TensorCoefficients J}
    (α : D.Action L (wordCoordinates h)) :
    Pointing (α.matrixDiagram (LabelledWord.wordRepresentations h L)) where
  point _ := DGCat.point LabelledWord.empty
  natural {_ _ f} _ := DGCat.unit_ext (LabelledWord.tag_empty h L f)
  unit _ := DGCat.unit_ext rfl
  split {_ _ _ p q} _ := DGCat.unit_ext (Prod.ext (LabelledWord.tag_empty h L p)
    (LabelledWord.tag_empty h L q))

namespace DiagramGenerators

variable {P Q : SplitDiagram J DG.DGCat}

def markedCategory (r : Pointing P) (x : J) : IndexedDG Unit :=
  ⟨P.obj x, fun _ => (r.point x).obj ()⟩

def acyclicQuotient (r : Pointing P) {x y} {f : x ⟶ y} (hf : Active f) :
    markedCategory r x ⟶ markedCategory r y :=
  ⟨P.map hf, fun _ => DGCat.obj_congr (r.natural hf) ()⟩

abbrev vacuumEnd (r : Pointing P) (x : J) := IndexedDG.endAlgebra.obj (markedCategory r x)

def groupoidCylinder (r : Pointing P) {x y} {f : x ⟶ y} (hf : Active f) :
    vacuumEnd r x ⟶ vacuumEnd r y :=
  IndexedDG.endAlgebra.map (acyclicQuotient r hf)

variable [HasInitialNullary J]

def mapPointed (r : Pointing P) (s : Pointing Q) (p : P ⟶ Q) (x : J) :
    markedCategory r x ⟶ markedCategory s x :=
  ⟨p.app x, fun _ => DGCat.obj_congr (r.compat s p x) ()⟩

def sift (r : Pointing P) (s : Pointing Q) (p : P ⟶ Q) (x : J) :
    vacuumEnd r x ⟶ vacuumEnd s x :=
  IndexedDG.endAlgebra.map (mapPointed r s p x)

end DiagramGenerators

variable {P N P' N' : Type} [Group P] [Group N] [Group P'] [Group N']
  {S : DilationGroup P} {R : DilationGroup N} {S' : DilationGroup P'} {R' : DilationGroup N'}
  {X Y Z : PresentedGroupoid} {z z' : ℂ} {T : DilationCharacter J}

namespace GroupoidSystem

variable (D : GroupoidSystem S) (B : GroupSplitting h S R)

abbrev markedCategory (X : PresentedGroupoid) : IndexedDG Unit :=
  (D.ceAlgebra B X).markedCategory

abbrev vacuumEnd (X : PresentedGroupoid) : BigradedDG.Morita.DGAlgebra :=
  (D.ceAlgebra B X).vacuumEnd

def mapCategoryMarkedCategory (F : X.V ⥤ Y.V) : D.markedCategory B X ⟶ D.markedCategory B Y :=
  (D.inducedCEMap B F).postMarkedCategory

def mapCategoryVacuumEnd (F : X.V ⥤ Y.V) : D.vacuumEnd B X ⟶ D.vacuumEnd B Y :=
  IndexedDG.endAlgebra.map (D.mapCategoryMarkedCategory B F)

def mapCategoryScaledMarkedCategory (F : X.V ⥤ Y.V) (w : AllowedScaling D.allowsScaling z) :
    D.markedCategory B X ⟶ D.markedCategory B Y :=
  (D.scaledCEMap B F w).postMarkedCategory

def mapCategoryScaledVacuumEnd (F : X.V ⥤ Y.V) (w : AllowedScaling D.allowsScaling z) :
    D.vacuumEnd B X ⟶ D.vacuumEnd B Y :=
  IndexedDG.endAlgebra.map (D.mapCategoryScaledMarkedCategory B F w)

theorem mapCategoryScaledVacuumEnd_one (F : X.V ⥤ Y.V) :
    D.mapCategoryScaledVacuumEnd B F .one = D.mapCategoryVacuumEnd B F :=
  congrArg IndexedDG.endAlgebra.map (IndexedDG.ext (D.mapCategoryScaled_one B F))

theorem mapCategoryVacuumEnd_id (X : PresentedGroupoid) :
    D.mapCategoryVacuumEnd B (𝟭 X.V) = 𝟙 _ :=
  (congrArg IndexedDG.endAlgebra.map (show D.mapCategoryMarkedCategory B (𝟭 X.V) = 𝟙 _
    from IndexedDG.ext (D.mapCategory_id B X))).trans (IndexedDG.endAlgebra.map_id _)

private theorem vacuumEnd_comp {X Y Z : IndexedDG Unit} (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z)
    (e : f.underlying ≫ g.underlying = h.underlying) :
    IndexedDG.endAlgebra.map h = IndexedDG.endAlgebra.map f ≫ IndexedDG.endAlgebra.map g :=
  (congrArg IndexedDG.endAlgebra.map (IndexedDG.ext e.symm)).trans
    (IndexedDG.endAlgebra.map_comp f g)

theorem mapCategoryVacuumEnd_comp (F : X.V ⥤ Y.V) (G : Y.V ⥤ Z.V) :
    D.mapCategoryVacuumEnd B (F ⋙ G) = D.mapCategoryVacuumEnd B F ≫ D.mapCategoryVacuumEnd B G :=
  vacuumEnd_comp (D.mapCategoryMarkedCategory B F) (D.mapCategoryMarkedCategory B G)
    (D.mapCategoryMarkedCategory B _)
    (D.mapCategory_comp B F G).symm

theorem mapCategoryScaledVacuumEnd_comp (F : X.V ⥤ Y.V) (G : Y.V ⥤ Z.V)
    (w : AllowedScaling D.allowsScaling z) (w' : AllowedScaling D.allowsScaling z') :
    D.mapCategoryScaledVacuumEnd B (F ⋙ G) (w.mul w') = D.mapCategoryScaledVacuumEnd B F w ≫
      D.mapCategoryScaledVacuumEnd B G w' :=
  vacuumEnd_comp (D.mapCategoryScaledMarkedCategory B F w)
    (D.mapCategoryScaledMarkedCategory B G w') (D.mapCategoryScaledMarkedCategory B _ _)
    (D.mapCategoryScaled_comp B F G w w').symm

theorem mapCategoryScaledVacuumEnd_mapCategory (F : X.V ⥤ Y.V) (G : Y.V ⥤ Z.V)
    (w : AllowedScaling D.allowsScaling z) :
    D.mapCategoryScaledVacuumEnd B F w ≫ D.mapCategoryVacuumEnd B G = D.mapCategoryScaledVacuumEnd B
      (F ⋙ G) w :=
  (vacuumEnd_comp (D.mapCategoryScaledMarkedCategory B F w) (D.mapCategoryMarkedCategory B G)
      (D.mapCategoryScaledMarkedCategory B _ _)
    (D.mapCategoryScaled_mapCategory B F G w)).symm

theorem mapCategoryVacuumEnd_mapCategoryScaled (F : X.V ⥤ Y.V) (G : Y.V ⥤ Z.V)
    (w : AllowedScaling D.allowsScaling z) :
    D.mapCategoryVacuumEnd B F ≫ D.mapCategoryScaledVacuumEnd B G w = D.mapCategoryScaledVacuumEnd B
      (F ⋙ G) w :=
  (vacuumEnd_comp (D.mapCategoryMarkedCategory B F) (D.mapCategoryScaledMarkedCategory B G w)
      (D.mapCategoryScaledMarkedCategory B _ _)
    (D.mapCategory_comp_scaled B F G w)).symm

theorem mapCategoryVacuumEnd_weakEquiv (F : X.V ⥤ Y.V) (h : DGCat.QuasiFullyFaithful
      (D.mapCategory B F)) :
    WeakEq (D.mapCategoryVacuumEnd B F) :=
  h.on (LabelledWord.push_empty F.obj) (LabelledWord.push_empty F.obj)

variable {D B} {D' : GroupoidSystem S'} {C : GroupSplitting h S' R'}
variable {x y : J}

namespace Map

def enterMarkedCategory (r : GroupMap C B) (m : D.Map D' r.p) (X : PresentedGroupoid) :
    D.markedCategory B X ⟶ D'.markedCategory C X :=
  EquivariantDGA.Map.postMarkedCategory (f := id) (m.ceAlgebra r X)

def enterVacuumEnd (r : GroupMap C B) (m : D.Map D' r.p) (X : PresentedGroupoid) :
    D.vacuumEnd B X ⟶ D'.vacuumEnd C X :=
  IndexedDG.endAlgebra.map (m.enterMarkedCategory r X)

end Map

variable (D B) (E : PresentationDiagram J) (k : D.Monoidal) (w : D.AllowsScaling T)

open DiagramGenerators

def generators : Pointing (D.weightedDGDiagram B E k w) :=
  diagramGenerators _

theorem generators_weightedDGDiagram {f : x ⟶ y} (hf : Active f) :
    groupoidCylinder (D.generators B E k w) hf = D.mapCategoryScaledVacuumEnd B (E.forwardMap hf)
      (w f) :=
  congrArg IndexedDG.endAlgebra.map (show acyclicQuotient (D.generators B E k w) hf =
    D.mapCategoryScaledMarkedCategory B (E.forwardMap hf) (w f)
    from IndexedDG.ext (D.weightedDGDiagram_map B E k w hf))

end GroupoidSystem

variable (B : GroupSplitting h S R)

abbrev functionAlgebra (X : PresentedGroupoid) := (functionSystem S).vacuumEnd B X

abbrev functionGenerators (E : PresentationDiagram J) (n : NowhereZero T) :=
  (functionSystem S).generators B E (functionSystem_monoidal S) (n.allowedScaling S)

namespace FunctionAlgebra

def send (F : X.V ⥤ Y.V) : functionAlgebra B X ⟶ functionAlgebra B Y :=
  (functionSystem S).mapCategoryVacuumEnd B F

def mapScaled (F : X.V ⥤ Y.V) (z : ℂˣ) : functionAlgebra B X ⟶ functionAlgebra B Y :=
  (functionSystem S).mapCategoryScaledVacuumEnd B F (AllowedScaling.all z.ne_zero)

theorem mapScaled_one (F : X.V ⥤ Y.V) :
    mapScaled B F 1 = send B F :=
  (functionSystem S).mapCategoryScaledVacuumEnd_one B F

theorem send_id (X : PresentedGroupoid) :
    send B (𝟭 X.V) = 𝟙 _ :=
  (functionSystem S).mapCategoryVacuumEnd_id B X

theorem send_comp (F : X.V ⥤ Y.V) (G : Y.V ⥤ Z.V) :
    send B (F ⋙ G) = send B F ≫ send B G :=
  (functionSystem S).mapCategoryVacuumEnd_comp B F G

theorem send_mapScaled (F : X.V ⥤ Y.V) (G : Y.V ⥤ Z.V) (z : ℂˣ) :
    send B F ≫ mapScaled B G z = mapScaled B (F ⋙ G) z :=
  (functionSystem S).mapCategoryVacuumEnd_mapCategoryScaled B F G (AllowedScaling.all z.ne_zero)

theorem mapScaled_send (F : X.V ⥤ Y.V) (G : Y.V ⥤ Z.V) (z : ℂˣ) :
    mapScaled B F z ≫ send B G = mapScaled B (F ⋙ G) z :=
  (functionSystem S).mapCategoryScaledVacuumEnd_mapCategory B F G (AllowedScaling.all z.ne_zero)

theorem mapScaled_comp (F : X.V ⥤ Y.V) (G : Y.V ⥤ Z.V) (z z' : ℂˣ) :
    mapScaled B (F ⋙ G) (z*z') = mapScaled B F z ≫ mapScaled B G z' :=
  (functionSystem S).mapCategoryScaledVacuumEnd_comp B F G (AllowedScaling.all z.ne_zero)
    (AllowedScaling.all z'.ne_zero)

instance (X : PresentedGroupoid) (z : ℂˣ) : IsIso (mapScaled B (𝟭 X.V) z) := by
  refine ⟨mapScaled B (𝟭 X.V) z⁻¹, ?_, ?_⟩
  · rw [← mapScaled_comp, mul_inv_cancel, mapScaled_one]; exact send_id B X
  · rw [← mapScaled_comp, inv_mul_cancel, mapScaled_one]; exact send_id B X

def extendGroup (X : PresentedGroupoid) :
    functionAlgebra (frameGroupSplitting h) X ⟶ functionAlgebra B X :=
  (functionSystemMap (GroupMap.base B).arrow).enterVacuumEnd (.base B) X

open DiagramGenerators

theorem map_eq_scaled (E : PresentationDiagram J) (n : NowhereZero T)
    {x y : J} {f : x ⟶ y} (hf : Active f) :
    groupoidCylinder (functionGenerators B E n) hf =
      mapScaled B (E.forwardMap hf) (Units.mk0 _ (n f)) :=
  (functionSystem S).generators_weightedDGDiagram B E _ _ hf

theorem map_eq_unscaled (E : PresentationDiagram J)
    {x y : J} {f : x ⟶ y} (hf : Active f) :
    groupoidCylinder (functionGenerators B E (.none J)) hf =
      send B (E.forwardMap hf) :=
  (map_eq_scaled B E (.none J) hf).trans (mapScaled_one B _)

theorem sift_extendFrame [HasInitialNullary J] (E : PresentationDiagram J) (n : NowhereZero T)
    (x : J) :
    sift (functionGenerators (frameGroupSplitting h) E n) (functionGenerators B E n)
      (extendFrame B E n) x =
      extendGroup B (E.presentedGroupoid x) :=
  rfl

end FunctionAlgebra

end

end OAI.CategoryTheory.GroupoidCoefficients

/-! Rescaling as a strict automorphism. -/

namespace OAI.CategoryTheory.GroupoidCoefficients

noncomputable section

set_option genInjectivity false

open scoped Classical
open Function

open _root_.CategoryTheory OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Graded
  OAI.RepresentationTheory.Algebraic DG OAI.Geometry.Skein.EnhancedSewing

variable {P N : Type} [Group P] [Group N]
  {S : DilationGroup P} {R : DilationGroup N}
  {h : PhaseMode}

universe u v
variable {J : Type u} [Category.{v} J] [HasProjections J]
variable {T : DilationCharacter J} (B : GroupSplitting h S R) (E : PresentationDiagram J)
  (n : NowhereZero T)

def scaleDiagram (z : ℂˣ) : functionDiagram B E n ⟶ functionDiagram B E n :=
  (GroupMap.scaling B z).mapDiagram E n

open PresentedGroupoid

theorem scaleDiagram_app (z : ℂˣ) (x : J) :
    (scaleDiagram B E n z).app x =
      (functionSystem S).mapCategoryScaled B (𝟭 (E.presentedGroupoid x).V)
        (AllowedScaling.all z.ne_zero) := by
  let r := GroupMap.scaling B z
  let X := E.presentedGroupoid x
  have eq :
      (functionSystemMap r.arrow).step X =
        (functionSystem S).mapScaled (𝟭 X.V) (AllowedScaling.all z.ne_zero) := by
    have h : X.changeGroup r.arrow = scaledPullback S (𝟭 X.V) z :=
      ParameterSpace.Map.ext _ _ (fun x => funext fun i =>
        congrArg (S.dilate z) (X.pathProduct_edge x i).symm)
    exact congrArg ParameterSpace.Map.gradedEquivariantDGA h
  exact congrArg (fun m =>
    EquivariantDGA.Map.post (f := id) (GradedEquivariantDGA.Map.cross (r.mapProduct (id : X.V → X.V)) m)) eq

theorem scaleDiagram_one :
    scaleDiagram B E n 1 = 𝟙 _ := by
  apply SplitDiagram.Hom.ext
  funext x
  rw [scaleDiagram_app]
  exact ((functionSystem S).mapCategoryScaled_one B _).trans ((functionSystem S).mapCategory_id B _)

theorem scaleDiagram_mul (z w : ℂˣ) :
    scaleDiagram B E n (z*w) = scaleDiagram B E n z ≫ scaleDiagram B E n w := by
  apply SplitDiagram.Hom.ext
  funext x
  change _ = (scaleDiagram B E n z).app x ≫ (scaleDiagram B E n w).app x
  rw [scaleDiagram_app, scaleDiagram_app, scaleDiagram_app]
  exact (functionSystem S).mapCategoryScaled_comp B (𝟭 _) (𝟭 _) (AllowedScaling.all z.ne_zero)
    (AllowedScaling.all w.ne_zero)

instance (z : ℂˣ) : IsIso (scaleDiagram B E n z) :=
  ⟨scaleDiagram B E n z⁻¹,
    by rw [← scaleDiagram_mul, mul_inv_cancel, scaleDiagram_one],
    by rw [← scaleDiagram_mul, inv_mul_cancel, scaleDiagram_one]⟩

theorem map_scaleDiagram (z : ℂˣ) {x y : J} {f : x ⟶ y} (hf : Active f) :
    (functionDiagram B E (.none J)).map hf ≫ (scaleDiagram B E (.none J) z).app y =
      (functionSystem S).mapCategoryScaled B (E.forwardMap hf) (AllowedScaling.all z.ne_zero) := by
  rw [scaleDiagram_app]
  have h :
      (functionDiagram B E (.none J)).map hf = (functionSystem S).mapCategory B (E.forwardMap hf) :=
    (functionSystem S).dgDiagram_map B E (functionSystem_monoidal S) hf
  rw [h]
  exact (functionSystem S).mapCategory_comp_scaled B _ (𝟭 _) _

end

end OAI.CategoryTheory.GroupoidCoefficients

namespace OAI.CategoryTheory.GroupoidCoefficients

noncomputable section

set_option genInjectivity false

open scoped Classical
open Function

open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Graded OAI.RepresentationTheory.Algebraic
  DG OAI.Geometry.Skein.EnhancedSewing
open _root_.CategoryTheory OAI.Geometry.ExoticSphere.JetCharts

namespace EquivariantDGA

section

variable {P Q : Type} [Group P] [Group Q] {S : CoordinateRing P} {T : CoordinateRing Q}
  (A : GroupoidCoefficients.EquivariantDGA S)

abbrev Fixed := A.equivariantStructure.alg

def invariantAlgebra : BigradedDG.Morita.DGAlgebra :=
  ofDGAlgebra A.equivariantStructure.fixed

namespace Map

variable {A} {B : GroupoidCoefficients.EquivariantDGA T} {p : Q →* P}

theorem maps_fixed (m : A.Map B p) (v : A.A) (h : v ∈ A.Fixed) :
    m.h v ∈ B.Fixed :=
  fun g => (m.intertwine g v).symm.trans (congrArg m.h (h (p g)))

/-- Map of invariant algebras. -/
def mapInvariants (m : A.Map B p) : A.invariantAlgebra ⟶ B.invariantAlgebra :=
  ofDGAlgebraFun (m.dmap.fixed A.equivariantStructure B.equivariantStructure m.maps_fixed)

end Map
end

variable {h : PhaseMode} {I J : Type} (A : LabelledDGA h I)

abbrev VacuumIndex (h : PhaseMode) (I : Type) := (LabelledWord.empty (h := h) (V := I)).cols

abbrev VacuumHom := A.indexedCategory.homComplex LabelledWord.empty LabelledWord.empty

def evalUnit : A.VacuumHom →ₗ[ℂ] A.A where
  toFun v := A.matrix v default default
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem evalUnit_matrix (v : A.VacuumHom) (i j : VacuumIndex h I) :
    A.evalUnit v = A.matrix v i j := by
  rw [Subsingleton.elim i default, Subsingleton.elim j default]; rfl

theorem evalUnit_injective : Injective A.evalUnit := fun _ _ h =>
  A.matrix_ext fun i j => (A.evalUnit_matrix _ i j).symm.trans (h.trans (A.evalUnit_matrix _ i j))

local notation "b" => LabelledWord.representation (LabelledWord.empty : LabelledWord h I)

theorem gaugeAction_empty (g) (M : Matrix (VacuumIndex h I) (VacuumIndex h I) A.A)
    (i j : VacuumIndex h I) :
    (b).conjugateAction b A.ρ g M i j = A.ρ g (M default default) := by
  let : Unique (b).indices := inferInstanceAs (Unique (VacuumIndex h I))
  have m : ∀ g i j, (b).m g i j = 1 := fun g => LabelledWord.gaugeMatrix_empty_apply g
  set_option backward.isDefEq.respectTransparency false in rw [MatrixModule.conjugateAction_apply, Fintype.sum_unique, Fintype.sum_unique, m, m, one_smul, one_smul]
  exact congrArg _ (congrArg₂ M (Subsingleton.elim _ _) (Subsingleton.elim _ _))

theorem evalUnit_fixed (v : A.VacuumHom) : A.evalUnit v ∈ A.Fixed := by
  have h : (A.matrix v) ∈ (b).hom b A.ρ :=
    (show (b).hom b A.ρ from v).property
  intro g
  exact (A.gaugeAction_empty _ _ default default).symm.trans
    (congrArg (fun M => M (default : VacuumIndex _ _) (default : VacuumIndex _ _)) (h g))

theorem evalUnit_surjective (v : A.A) (hv : v ∈ A.Fixed) :
    ∃ w, A.evalUnit w = v := by
  have h : (Matrix.of fun _ _ => v) ∈ (b).hom b A.ρ := by
    intro g
    exact Matrix.ext fun i j => (A.gaugeAction_empty ..).trans (hv g)
  exact ⟨(⟨_, h⟩ : (b).hom b A.ρ), rfl⟩

theorem link_evalUnit : ChainCompatible A.VacuumHom.cx A.dg.toComplex A.evalUnit :=
  let w :=
    A.equivariantStructure.entryMap LabelledWord.representation (default : VacuumIndex h I)
      (default : VacuumIndex h I)
  ⟨w.preservesDegree, w.comm⟩

def toInvariant : A.VacuumHom →ₗ[ℂ] A.Fixed :=
  A.evalUnit.codRestrict _ A.evalUnit_fixed

theorem link_toInvariant :
    ChainCompatible A.vacuumEnd.complex.cx A.invariantAlgebra.complex.cx A.toInvariant :=
  A.equivariantStructure.into.chainCompatible.cancel_left Subtype.val_injective A.link_evalUnit

theorem evalUnit_unit : A.evalUnit (A.vacuumEnd.id ()) = 1 := by
  let : DecidableEq (VacuumIndex h I) := fun _ _ => Classical.propDecidable _
  exact Matrix.one_apply_eq ..

theorem evalUnit_pair (x y) :
    A.evalUnit ((A.vacuumEnd.compPair () () ()).e x y) = A.evalUnit x * A.evalUnit y :=
  Fintype.sum_eq_single (f := fun i => A.matrix x default i * A.matrix y i default)
    (default : VacuumIndex h I)
    (fun _ h => (h (Subsingleton.elim ..)).elim)

def toInvariants : A.vacuumEnd ⟶ A.invariantAlgebra where
  obj _ := ()
  map _ _ := A.link_toInvariant.map
  map_comp x y := Subtype.ext (A.evalUnit_pair x y)
  map_unit _ := Subtype.ext A.evalUnit_unit

open BigradedDG

private theorem alg_iso {A B : Morita.DGAlgebra} (f : A ⟶ B)
    (h : Bijective (Morita.DGAlgebra.chainMap f)) :
    IsIso f := by
  have hch : IsIso (Morita.DGAlgebra.asChain.map f) := by
    let l := Morita.DGAlgebra.asChain.map f
    let e := LinearEquiv.ofBijective l.map h
    have k : ChainCompatible A.complex.cx B.complex.cx l.map := ⟨l.preservesDegree, l.comm⟩
    exact ⟨(ChainCompatible.symm (f := e) k).map, CochainMap.eq_of_apply_eq e.symm_apply_apply,
        CochainMap.eq_of_apply_eq e.apply_symm_apply⟩
  have : IsIso (Morita.DGAlgebra.asCategory.map f) :=
    DGCat.iso_of _ bijective_id (by rintro ⟨⟩ ⟨⟩ ⟨⟩ ⟨⟩ _ _; exact hch)
  exact isIso_of_reflects_iso f Morita.DGAlgebra.asCategory

instance : IsIso A.toInvariants := by
  refine alg_iso _ ⟨fun _ _ h => A.evalUnit_injective (congrArg Subtype.val h), ?_⟩
  rintro ⟨v, hv⟩
  obtain ⟨w, e⟩ := A.evalUnit_surjective v hv
  exact ⟨w, Subtype.ext e⟩

def invariantIso : A.invariantAlgebra ≅ A.vacuumEnd := (asIso A.toInvariants).symm

theorem evalUnit_invariantIso (v : A.Fixed) :
    A.evalUnit (Morita.DGAlgebra.chainMap A.invariantIso.hom v) = v.val :=
  congrArg (fun f => (Morita.DGAlgebra.chainMap f v : A.Fixed).val) A.invariantIso.hom_inv_id

private theorem matrix_cast {D : DG.DGCat} (f : D ⟶ A.dgCategory) {x : D.Obj}
    {y : LabelledWord h I} (e : f.obj x = y) (v : D.homComplex x x) (i : y.cols) :
    ∃ j, A.matrix ((DGCat.on f e e).map v) i i = A.matrix ((f.map x x).map v) j j := by
  cases e
  exact ⟨i, rfl⟩

variable {A}

namespace Map

variable {B : LabelledDGA h J} {f : I → J}

theorem evalUnit_post (m : A.Map B (pullCoordinates f)) (x : A.VacuumHom) :
    B.evalUnit (Morita.DGAlgebra.chainMap m.postVacuumEnd x) = m.h (A.evalUnit x) := by
  obtain ⟨i, e⟩ :=
    B.matrix_cast m.post (x := LabelledWord.empty) (LabelledWord.push_empty f) x default
  exact e.trans ((m.post_matrix x i i).trans (congrArg m.h (A.evalUnit_matrix x _ _).symm))

theorem invariantIso_post (m : A.Map B (pullCoordinates f)) :
    A.invariantIso.hom ≫ m.postVacuumEnd = m.mapInvariants ≫ B.invariantIso.hom := by
  refine Morita.DGAlgebra.hom_ext fun x => B.evalUnit_injective ?_
  exact (m.evalUnit_post (Morita.DGAlgebra.chainMap A.invariantIso.hom x)).trans
    ((congrArg m.h (A.evalUnit_invariantIso x)).trans (B.evalUnit_invariantIso (Morita.DGAlgebra.chainMap m.mapInvariants x)).symm)

end Map
end EquivariantDGA

namespace FunctionAlgebra

variable {P N : Type} [Group P] [Group N] {S : DilationGroup P} {R : DilationGroup N}
  {h : PhaseMode}
  (B : GroupSplitting h S R) {X Y : PresentedGroupoid}

def invariantIso (X : PresentedGroupoid) :
    ceAlgebra (B.productGroup X.V) (X.holonomySpace S) ≅ functionAlgebra B X :=
  ((functionSystem S).ceAlgebra B X).invariantIso

theorem invariantIso_mapScaled (F : X.V ⥤ Y.V) (z : ℂˣ) :
    (invariantIso B X).hom ≫ mapScaled B F z =
      ceAlgebraHom ((GroupMap.scaling B z).mapProduct F.obj)
        (PresentedGroupoid.scaledPullback S F z) ≫ (invariantIso B Y).hom :=
  ((functionSystem S).scaledCEMap B F (AllowedScaling.all z.ne_zero)).invariantIso_post

theorem invariantIso_send (F : X.V ⥤ Y.V) :
    (invariantIso B X).hom ≫ send B F =
      ceAlgebraHom ((GroupMap.id B).mapProduct F.obj) (PresentedGroupoid.pullback S F) ≫
        (invariantIso B Y).hom := by
  rw [← mapScaled_one, invariantIso_mapScaled]
  exact congrArg (· ≫ (invariantIso B Y).hom)
    (ceAlgebraHom_congr (fun _ => funext (fun _ => S.dilate_one _)) (PresentedGroupoid.scaledPullback_one S F))

theorem invariantIso_extendGroup (X : PresentedGroupoid) :
    (invariantIso (frameGroupSplitting h) X).hom ≫ extendGroup B X =
      ceAlgebraHom ((GroupMap.base B).mapProduct id) (X.changeGroup (GroupMap.base B).arrow) ≫
        (invariantIso B X).hom :=
  EquivariantDGA.Map.invariantIso_post (f := id)
    ((functionSystemMap (GroupMap.base B).arrow).ceAlgebra (.base B) X)

end FunctionAlgebra

end

end OAI.CategoryTheory.GroupoidCoefficients
