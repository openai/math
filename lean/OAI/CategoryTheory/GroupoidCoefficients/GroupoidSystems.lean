import OAI.CategoryTheory.GroupoidCoefficients.EquivariantCategories
import OAI.CategoryTheory.GroupoidCoefficients.Holonomy
import OAI.CategoryTheory.GroupoidCoefficients.ScaledPullback
import OAI.RepresentationTheory.Graded.CoefficientForms
import OAI.RepresentationTheory.Graded.ScalarDiagram

/-!
Scaled morphisms of coefficient systems give differential graded diagrams over groupoids.
Restriction and the Segal maps respect these diagrams.
-/

namespace OAI.CategoryTheory.GroupoidCoefficients

noncomputable section

set_option genInjectivity false

open scoped Classical
open Function

open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Graded OAI.RepresentationTheory.Algebraic
  BigradedDG
open _root_.CategoryTheory DG
open OAI.Geometry.Skein.EnhancedSewing

variable {P N P' N' : Type} [Group P] [Group N] [Group P'] [Group N']
variable {S : DilationGroup P} {R : DilationGroup N} {S' : DilationGroup P'} {R' : DilationGroup N'}
variable {h h' : PhaseMode}

variable {X Y Z : PresentedGroupoid} {z z' : ℂ}

namespace GradedEquivariantDGA.Map

variable {G G' P'' N'' G'' : Type}
  [Group G] [Group G'] [Group P''] [Group N''] [Group G'']
  {S'' : DilationGroup P''} {R'' : DilationGroup N''}
  {O : CoordinateRing G} {O' : CoordinateRing G'} {O'' : CoordinateRing G''}
  {D : GradedEquivariantDGA S} {E : GradedEquivariantDGA S'} {F : GradedEquivariantDGA S''}
  {B : SemidirectProduct S R O} {B' : SemidirectProduct S' R' O'}
    {B'' : SemidirectProduct S'' R'' O''}

theorem cross_cross (f : B'.Map B) (g : B''.Map B')
    (m : D.Map E f.p) (n : E.Map F g.p) (a) :
    (n.cross g).h ((m.cross f).h a) =
      ((n.comp m).cross (f.comp g)).h a :=
  congrArg (fun t => t.h a) (cross_comp f g m n).symm

theorem cross_self (f : B.Map B) (m : D.Map D f.p)
    (hf : ∀ x, f.p x = x) (hm : ∀ v, m.h v = v) (a) :
    (m.cross f).h a = a :=
  (cross_congr f (.id B) m (.id D) hf hm a).trans
    (congrArg (fun t => t.h a) (cross_id D B))

end GradedEquivariantDGA.Map

namespace GroupoidSystem

variable (D : GroupoidSystem S) (B : GroupSplitting h S R)

def ceAlgebra (X : PresentedGroupoid) : LabelledDGA h X.V :=
  (D.algebra X).ceAlgebra (B.productGroup X.V)

def scaledCEMap (F : X.V ⥤ Y.V) (w : AllowedScaling D.allowsScaling z) :
    (D.ceAlgebra B X).Map (D.ceAlgebra B Y) (pullCoordinates F.obj) :=
  GradedEquivariantDGA.Map.cross ((GroupMap.scaling B z).mapProduct F.obj) (D.mapScaled F w)

/-- Walk at unit speed. -/
def inducedCEMap (F : X.V ⥤ Y.V) :
    (D.ceAlgebra B X).Map (D.ceAlgebra B Y) (pullCoordinates F.obj) :=
  GradedEquivariantDGA.Map.cross ((GroupMap.id B).mapProduct F.obj) (D.induced F)

theorem scaledCEMap_one (F : X.V ⥤ Y.V) :
    D.scaledCEMap B F .one = D.inducedCEMap B F :=
  EquivariantDGA.Map.ext (AlgHom.ext (GradedEquivariantDGA.Map.cross_congr
    ((GroupMap.scaling B 1).mapProduct F.obj) ((GroupMap.id B).mapProduct F.obj)
    (D.mapScaled F .one) (D.induced F)
    (fun _ => funext fun _ => S.dilate_one _) (fun _ => rfl)))

theorem inducedCEMap_id (X : PresentedGroupoid) (a) : (D.inducedCEMap B (𝟭 X.V)).h a = a :=
  GradedEquivariantDGA.Map.cross_self ((GroupMap.id B).mapProduct _) (D.induced (𝟭 X.V))
    (fun _ => rfl)
    (D.induced_id X) a

theorem scaledCEMap_comp (F : X.V ⥤ Y.V) (G : Y.V ⥤ Z.V)
    (w : AllowedScaling D.allowsScaling z) (w' : AllowedScaling D.allowsScaling z') (a) :
    (D.scaledCEMap B (F ⋙ G) (w.mul w')).h a =
      (D.scaledCEMap B G w').h ((D.scaledCEMap B F w).h a) := by
  symm
  refine (GradedEquivariantDGA.Map.cross_cross ((GroupMap.scaling B z).mapProduct F.obj)
    ((GroupMap.scaling B z').mapProduct G.obj)
    (D.mapScaled F w) (D.mapScaled G w') a).trans ?_
  symm
  exact GradedEquivariantDGA.Map.cross_congr ((GroupMap.scaling B _).mapProduct _) _
    (D.mapScaled (F ⋙ G) (w.mul w')) _ (fun _ => funext fun _ => S.dilate_mul ..)
    (D.mapScaled_comp F G w w') a

theorem scaledCEMap_congr {F G : X.V ⥤ Y.V} (e : F = G) (k : z = z')
    {w : AllowedScaling D.allowsScaling z} {w' : AllowedScaling D.allowsScaling z'} (a) :
    (D.scaledCEMap B F w).h a = (D.scaledCEMap B G w').h a := by subst G z'; rfl

theorem inducedCEMap_comp (F : X.V ⥤ Y.V) (G : Y.V ⥤ Z.V) (a) :
    (D.inducedCEMap B (F ⋙ G)).h a =
      (D.inducedCEMap B G).h ((D.inducedCEMap B F).h a) := by
  rw [← scaledCEMap_one, ← scaledCEMap_one, ← scaledCEMap_one, ← scaledCEMap_comp]
  exact D.scaledCEMap_congr B rfl (one_mul _).symm _

abbrev dgCategory (X : PresentedGroupoid) : DGCat := (D.ceAlgebra B X).dgCategory

def mapCategory (F : X.V ⥤ Y.V) : D.dgCategory B X ⟶ D.dgCategory B Y :=
  (D.inducedCEMap B F).post

/-- Action with rescaling. -/
def mapCategoryScaled (F : X.V ⥤ Y.V) (w : AllowedScaling D.allowsScaling z) :
    D.dgCategory B X ⟶ D.dgCategory B Y :=
  (D.scaledCEMap B F w).post

theorem mapCategoryScaled_one (F : X.V ⥤ Y.V) :
    D.mapCategoryScaled B F .one = D.mapCategory B F := by
  rw [mapCategoryScaled, scaledCEMap_one]; rfl

theorem mapCategory_id (X : PresentedGroupoid) : D.mapCategory B (𝟭 X.V) = 𝟙 _ :=
  EquivariantDGA.Map.post_id _ _ (D.inducedCEMap B _) (fun _ => rfl) (D.inducedCEMap_id B X)

theorem mapCategory_comp (F : X.V ⥤ Y.V) (G : Y.V ⥤ Z.V) :
    D.mapCategory B (F ⋙ G) = D.mapCategory B F ≫ D.mapCategory B G :=
  ((D.inducedCEMap B F).post_comp (D.inducedCEMap B G) (D.inducedCEMap B _) (fun _ => rfl)
    (fun _ => (D.inducedCEMap_comp B F G _).symm)).symm

theorem mapCategoryScaled_comp (F : X.V ⥤ Y.V) (G : Y.V ⥤ Z.V)
    (w : AllowedScaling D.allowsScaling z) (w' : AllowedScaling D.allowsScaling z') :
    D.mapCategoryScaled B (F ⋙ G) (w.mul w') = D.mapCategoryScaled B F w ≫
      D.mapCategoryScaled B G w' :=
  ((D.scaledCEMap B F w).post_comp (D.scaledCEMap B G w') _ (fun _ => rfl)
    (fun _ => (D.scaledCEMap_comp B F G w w' _).symm)).symm

theorem mapCategoryScaled_congr {F G : X.V ⥤ Y.V} (e : F = G) (k : z = z')
    {w : AllowedScaling D.allowsScaling z} {w' : AllowedScaling D.allowsScaling z'} :
    D.mapCategoryScaled B F w = D.mapCategoryScaled B G w' := by subst G z'; rfl

theorem mapCategory_comp_scaled (F : X.V ⥤ Y.V) (G : Y.V ⥤ Z.V)
    (w : AllowedScaling D.allowsScaling z) :
    D.mapCategory B F ≫ D.mapCategoryScaled B G w = D.mapCategoryScaled B (F ⋙ G) w :=
  (congrArg (· ≫ D.mapCategoryScaled B G w) (D.mapCategoryScaled_one B F).symm).trans
    (((D.mapCategoryScaled_comp B F G .one w).symm).trans (D.mapCategoryScaled_congr B rfl
          (one_mul z)))

theorem mapCategoryScaled_mapCategory (F : X.V ⥤ Y.V) (G : Y.V ⥤ Z.V)
    (w : AllowedScaling D.allowsScaling z) :
    D.mapCategoryScaled B F w ≫ D.mapCategory B G = D.mapCategoryScaled B (F ⋙ G) w := by
  rw [← mapCategoryScaled_one, ← mapCategoryScaled_comp]
  exact D.mapCategoryScaled_congr B rfl (mul_one z)

theorem iso_mapCategoryScaled (F : X.V ⥤ Y.V) (r : Reversible F)
    (w : AllowedScaling D.allowsScaling z) :
    IsIso (D.mapCategoryScaled B F w) := by
  obtain ⟨G, l, g⟩ := r
  refine ⟨D.mapCategoryScaled B G w.inv, ?_, ?_⟩
  · rw [← mapCategoryScaled_comp, ← D.mapCategory_id, ← D.mapCategoryScaled_one]
    exact D.mapCategoryScaled_congr B l (mul_inv_cancel₀ w.ne)
  · rw [← mapCategoryScaled_comp, ← D.mapCategory_id, ← D.mapCategoryScaled_one]
    exact D.mapCategoryScaled_congr B g (inv_mul_cancel₀ w.ne)

theorem iso_mapCategory (F : X.V ⥤ Y.V) (r : Reversible F) :
    IsIso (D.mapCategory B F) := by
  rw [← D.mapCategoryScaled_one]
  exact D.iso_mapCategoryScaled B F r .one

instance (X : PresentedGroupoid) (w : AllowedScaling D.allowsScaling z) :
    IsIso (D.mapCategoryScaled B (𝟭 X.V) w) :=
  D.iso_mapCategoryScaled B _ ⟨𝟭 X.V, rfl, rfl⟩ _

variable {D B} {D' : GroupoidSystem S'} {B' : GroupSplitting h' S' R'}

namespace Map

def ceAlgebra (r : GroupMap B' B) (m : D.Map D' r.p) (X : PresentedGroupoid) :
    (D.ceAlgebra B X).Map (D'.ceAlgebra B' X) (.id _) :=
  GradedEquivariantDGA.Map.cross (r.mapProduct id) (m.step X)

theorem scaledCEMap (r : GroupMap B' B) (m : D.Map D' r.p)
    (F : X.V ⥤ Y.V) (w : AllowedScaling D.allowsScaling z) (w' : AllowedScaling D'.allowsScaling z)
      (a) :
    (m.ceAlgebra r Y).h ((D.scaledCEMap B F w).h a) =
      (D'.scaledCEMap B' F w').h ((m.ceAlgebra r X).h a) := by
  refine (GradedEquivariantDGA.Map.cross_cross ((GroupMap.scaling B z).mapProduct F.obj)
      (r.mapProduct id)
    (D.mapScaled F w) (m.step Y) _).trans (Eq.trans ?_
      (GradedEquivariantDGA.Map.cross_cross (r.mapProduct id) ((GroupMap.scaling B' z).mapProduct F.obj)
        (m.step X) (D'.mapScaled F w') _).symm)
  exact GradedEquivariantDGA.Map.cross_congr _ _ _ _
    (fun _ => funext (fun _ => (r.arrow.dilate z _).symm)) (m.commute _ w w') _

variable {C : GroupSplitting h S' R'} {E : GroupSplitting .bare S' R'}

/-- Change of coefficient systems on sites. -/
def component (r : GroupMap C B) (m : D.Map D' r.p) (X : PresentedGroupoid) :
    D.dgCategory B X ⟶ D'.dgCategory C X :=
  (m.ceAlgebra r X).coeff

def mapCategory (r : GroupMap E B) (m : D.Map D' r.p) (X : PresentedGroupoid) :
    D.dgCategory B X ⟶ D'.dgCategory E X :=
  (m.ceAlgebra r X).mapCategory

theorem enter_mapCategoryScaled (r : GroupMap C B) (m : D.Map D' r.p)
    (F : X.V ⥤ Y.V) (w : AllowedScaling D.allowsScaling z)
      (w' : AllowedScaling D'.allowsScaling z) :
    D.mapCategoryScaled B F w ≫ m.component r Y = m.component r X ≫ D'.mapCategoryScaled C F w' :=
  EquivariantDGA.Map.post_square (g := id) (u := id) (D.scaledCEMap B F w) (m.ceAlgebra r Y)
    (m.ceAlgebra r X) (D'.scaledCEMap C F w') (fun _ => rfl) (m.scaledCEMap r F w w')

theorem enter_mapCategory (r : GroupMap C B) (m : D.Map D' r.p) (F : X.V ⥤ Y.V) :
    D.mapCategory B F ≫ m.component r Y = m.component r X ≫ D'.mapCategory C F := by
  rw [← mapCategoryScaled_one, ← mapCategoryScaled_one]
  exact m.enter_mapCategoryScaled r F .one .one

theorem scaledNaturality (r : GroupMap E B) (m : D.Map D' r.p)
    (F : X.V ⥤ Y.V) (w : AllowedScaling D.allowsScaling z)
      (w' : AllowedScaling D'.allowsScaling z) :
    D.mapCategoryScaled B F w ≫ m.mapCategory r Y = m.mapCategory r X ≫
      D'.mapCategoryScaled E F w' :=
  (D.scaledCEMap B F w).mapCategory_square (D'.scaledCEMap E F w')
    (m.ceAlgebra r X) (m.ceAlgebra r Y) (m.scaledCEMap r F w w')

theorem naturality (r : GroupMap E B) (m : D.Map D' r.p) (F : X.V ⥤ Y.V) :
    D.mapCategory B F ≫ m.mapCategory r Y = m.mapCategory r X ≫ D'.mapCategory E F := by
  rw [← mapCategoryScaled_one, ← mapCategoryScaled_one]
  exact m.scaledNaturality r F .one .one

end Map

end GroupoidSystem

end

end OAI.CategoryTheory.GroupoidCoefficients

namespace OAI.CategoryTheory.GroupoidCoefficients

noncomputable section

set_option genInjectivity false

open scoped Classical
open Function

open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Graded OAI.RepresentationTheory.Algebraic
  BigradedDG
open _root_.CategoryTheory DG
open OAI.Geometry.Skein.EnhancedSewing

variable {P N P' N' : Type} [Group P] [Group N] [Group P'] [Group N']
variable {S : DilationGroup P} {R : DilationGroup N} {S' : DilationGroup P'} {R' : DilationGroup N'}
variable {h h' : PhaseMode}

universe u v u' v'
variable {J : Type u} [Category.{v} J] [HasProjections J]
variable {K : Type u'} [Category.{v'} K] [HasProjections K]
variable {T : DilationCharacter J} {x y : J}

namespace Gauge

variable {L M : SlotSystem J} {C C' : CommutativeCoefficients J}

def read (B : GroupSplitting h S R) (d : C.SplitAction L T S) :=
  (d.reductiveAction B).matrixDiagram (LabelledWord.wordRepresentations h L)

variable {B : GroupSplitting h S R} {B' : GroupSplitting h' S' R'}
  (r : GroupMap B' B) (u : L.Hom M)
  (π : MatrixLabels.Hom u (LabelledWord.wordRepresentations h L)
      (LabelledWord.wordRepresentations h' M))
  {d : C.SplitAction L T S} {e : C'.SplitAction M T S'}
  (φ : C.Hom C')

def mapCoefficients (π : MatrixLabels.Hom u (LabelledWord.wordRepresentations h L)
      (LabelledWord.wordRepresentations h' M))
    (φ : C.Hom C') (g : φ.SplitEquivariant (fun x v => r.p ∘ v ∘ u.app x) d e) :
    read B d ⟶ read B' e :=
  let w := SplitSystemMap.intertwinesAlong T u r.map
  (φ.coefficientForms w (d := d) (e := e) g).matrixDiagram π
    (φ.equivariant_coefficientForms w u (fun _ _ => rfl) g)

end Gauge

namespace GroupoidSystem

variable (D : GroupoidSystem S) (B : GroupSplitting h S R)
  (E : PresentationDiagram J) (k : D.Monoidal) (w : D.AllowsScaling T)

def weightedDGDiagram (k : D.Monoidal) (w : D.AllowsScaling T) : SplitDiagram J DGCat :=
  ((D.gauge E k w).reductiveAction B).matrixDiagram (LabelledWord.wordRepresentations h
      E.toSlotSystem)

variable {F : K ⥤ J}

def restrictScaling (T : DilationCharacter J) (s : PreservesCuts F) : DilationCharacter K where
  val f := T.val (F.map f)
  mul _ _ := by rw [F.map_comp,T.mul]
  proj hp := T.proj (s.projects hp)

theorem allowsOn (w : D.AllowsScaling T) (s : PreservesCuts F) :
    D.AllowsScaling (restrictScaling T s) :=
  fun f => w (F.map f)

variable {f : x ⟶ y}

theorem sluice_eq (hf : Active f) :
    E.toSlotSystem.splitSystemMap B T hf =
      ((GroupMap.scaling B (T.val f)).mapProduct (E.forwardMap hf).obj) := by
  apply SemidirectProduct.Map.ext
  intro g
  change (E.toSlotSystem.transition S T f).groupHom _ = _
  rw [E.toSlotSystem.transition_active S T hf]
  funext v
  exact congrArg (fun a => S.dilate (T.val f) (g a)) (E.along_obj hf v).symm

theorem coefficientDiagram_map (hf : Active f) :
    ((D.gauge E k w).coefficientForms B).map hf =
      (D.scaledCEMap B (E.forwardMap hf) (w f)).h :=
  congrArg (fun r => r.fullCEMap ((D.algebraDiagram E k w).dmap hf)) (sluice_eq B E hf)

theorem weightedDGDiagram_map (hf : Active f) :
    (D.weightedDGDiagram B E k w).map hf =
      D.mapCategoryScaled B (E.forwardMap hf) (w f) :=
  (((D.gauge E k w).reductiveAction B).tensorCoefficients.witness_bridge
      (LabelledWord.wordRepresentations h E.toSlotSystem) hf).ext
    (D.scaledCEMap B (E.forwardMap hf) (w f)).post_evaluated
    (fun x => LabelledWord.part_total x _ _ (E.loc_along hf))
    (CochainMap.eq_of_apply_eq (fun x => (DFunLike.congr_fun (D.coefficientDiagram_map B E k w hf)
            x : _)))
    (fun x => LabelledWord.part_totalP x _ _ (E.loc_along hf))

abbrev dgDiagram (k : D.Monoidal) := D.weightedDGDiagram B E k (D.allowsIdentity J)

theorem dgDiagram_map (hf : Active f) :
    (D.dgDiagram B E k).map hf = D.mapCategory B (E.forwardMap hf) :=
  (D.weightedDGDiagram_map B E k _ hf).trans (D.mapCategoryScaled_one B _)

variable {E} {H : PresentationDiagram J}

def change (m : E.Hom H) : D.weightedDGDiagram B E k w ⟶ D.weightedDGDiagram B H k w :=
  Gauge.mapCoefficients (.id B) m.fiber (LabelledWord.wordRepresentationsPush h m.fiber)
    (D.mapDiagrams k w m) (D.gaugeCompatible_map k w m)

namespace Map

variable {D B} {D' : GroupoidSystem S'} {C : GroupSplitting h S' R'}
  {U : GroupSplitting .bare S' R'}

def onto (r : GroupMap C B) (m : D.Map D' r.p) (E : PresentationDiagram J)
    (k : D.Monoidal) (k' : D'.Monoidal) (w : D.AllowsScaling T) (w' : D'.AllowsScaling T) :
    D.weightedDGDiagram B E k w ⟶ D'.weightedDGDiagram C E k' w' :=
  Gauge.mapCoefficients r _ (LabelledWord.wordRepresentationsPush h (SlotSystem.id E.toSlotSystem))
    (m.algebraDiagram E k k' w w') (m.gaugeCompatible E k k' w w')

def mapWeighted (r : GroupMap U B) (m : D.Map D' r.p) (E : PresentationDiagram J)
    (k : D.Monoidal) (k' : D'.Monoidal) (w : D.AllowsScaling T) (w' : D'.AllowsScaling T) :
    D.weightedDGDiagram B E k w ⟶ D'.weightedDGDiagram U E k' w' :=
  Gauge.mapCoefficients r _ (LabelledWord.wordRepresentationsErase h E.toSlotSystem)
    (m.algebraDiagram E k k' w w') (m.gaugeCompatible E k k' w w')

variable (k' : D'.Monoidal) (w' : D'.AllowsScaling T) (E)

variable {E}

theorem onto_change (r : GroupMap C B) (m : D.Map D' r.p) (a : E.Hom H) :
    D.change B k w a ≫ m.onto r H k k' w w' =
      m.onto r E k k' w w' ≫ D'.change C k' w' a := by
  exact SplitDiagram.Hom.ext (funext fun x => m.enter_mapCategory r (a.away x))

theorem mapWeighted_change (r : GroupMap U B) (m : D.Map D' r.p) (a : E.Hom H) :
    D.change B k w a ≫ m.mapWeighted r H k k' w w' =
      m.mapWeighted r E k k' w w' ≫ D'.change U k' w' a :=
  SplitDiagram.Hom.ext (funext fun x => m.naturality r (a.away x))

end Map

variable (E)

theorem weightedDGDiagram_pull (s : PreservesCuts F) :
    s.pullObj (D.weightedDGDiagram B E k w) =
      D.weightedDGDiagram B (E.pull s) k (D.allowsOn w s) :=
  rfl

end GroupoidSystem

end

end OAI.CategoryTheory.GroupoidCoefficients

namespace OAI.CategoryTheory.GroupoidCoefficients

noncomputable section

set_option genInjectivity false

open scoped Classical
open Function

open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Graded OAI.RepresentationTheory.Algebraic
  BigradedDG
open _root_.CategoryTheory DG OAI.Geometry.Skein.EnhancedSewing

attribute [local instance] DGCat.relativeDK

universe u v
variable {J : Type u} [Category.{v} J] [HasProjections J]
variable {P N P' N' : Type} [Group P] [Group N] [Group P'] [Group N']
variable {S : DilationGroup P} {R : DilationGroup N} {S' : DilationGroup P'} {R' : DilationGroup N'}
variable {h h' : PhaseMode}

def NowhereZero (T : DilationCharacter J) : Prop :=
  ∀ ⦃x y : J⦄ (f : x ⟶ y), T.val f ≠ 0

variable {T : DilationCharacter J}

theorem NowhereZero.allowedScaling (n : NowhereZero T) (S : DilationGroup P) :
    (functionSystem S).AllowsScaling T :=
  fun f => AllowedScaling.all (n f)

theorem NowhereZero.none (J : Type u) [Category.{v} J] [HasProjections J] :
    NowhereZero (DilationCharacter.none J) := fun _ _ _ => one_ne_zero

def wordDiagram (h : PhaseMode) (L : SlotSystem J) :=
  (LabelledWord.wordRepresentations h L).scalarDiagram

def wordDiagramErase (h : PhaseMode) (L : SlotSystem J) : wordDiagram h L ⟶ wordDiagram .bare L :=
  (LabelledWord.wordRepresentationsErase h L).scalarDiagram

def coefficientDiagram (B : GroupSplitting h S R) (L : SlotSystem J) (T : DilationCharacter J) :=
  (L.formsCommutativeCoefficientsAction B.reductiveAction T).matrixDiagram
    (LabelledWord.wordRepresentations h L)

def includeWords (B : GroupSplitting h S R) (L : SlotSystem J) (T : DilationCharacter J) :
    wordDiagram h L ⟶ coefficientDiagram B L T :=
  (LabelledWord.wordRepresentations h L).includeScalars (L.formsCommutativeCoefficientsAction
      B.reductiveAction T).tensorCoefficients

theorem includeWords_weakEquiv (h : PhaseMode) (L : SlotSystem J) (T : DilationCharacter J) :
    WeakEq (includeWords (frameGroupSplitting h) L T) :=
  (LabelledWord.wordRepresentations h L).includeScalars_we _ fun x =>
    (L.dilationGroup DilationGroup.unit x).blank_form True

namespace GroupoidSystem

variable (D : GroupoidSystem S) (B : GroupSplitting h S R) (E : PresentationDiagram J)
  (k : D.Monoidal) (w : D.AllowsScaling T)

theorem weightedDGDiagram_segal :
    (D.weightedDGDiagram B E k w).Segal :=
  ((D.gauge E k w).reductiveAction B).segal (LabelledWord.wordRepresentations h E.toSlotSystem)
    (fun _ _ _ _ _ => LabelledWord.tag_surjective E.toSlotSystem h)

def includeCoefficients : coefficientDiagram B E.toSlotSystem T ⟶ D.weightedDGDiagram B E k w :=
  ((D.gauge E k w).forms B).matrixDiagram
    (LabelledWord.wordRepresentations h E.toSlotSystem).id ((D.gauge E k w).equivariant_forms B)

/-- From scalars. -/
def includeWords : wordDiagram h E.toSlotSystem ⟶ D.weightedDGDiagram B E k w :=
  (LabelledWord.wordRepresentations h E.toSlotSystem).includeScalars
    ((D.gauge E k w).reductiveAction B).tensorCoefficients

theorem includeWords_includeCoefficients :
    GroupoidCoefficients.includeWords B E.toSlotSystem T ≫ D.includeCoefficients B E k w =
      D.includeWords B E k w :=
  MatrixLabels.includeScalars_seq ((D.gauge E k w).forms B).tensorCoefficients
    (α := (E.toSlotSystem.formsCommutativeCoefficientsAction B.reductiveAction
          T).tensorCoefficients)
    (β := ((D.gauge E k w).reductiveAction B).tensorCoefficients)
    ((D.gauge E k w).equivariant_forms B)

theorem includeCoefficients_full (x : J)
    (h₀ : Bijective (algebraMap ℂ (D.algebra (E.presentedGroupoid x)).A)) :
    FullyFaithfulOnChains ((D.includeCoefficients B E k w).app x) :=
  let d := D.gauge E k w
  (d.forms B).tensorCoefficients.matrixDiagram_full
    (LabelledWord.wordRepresentations h E.toSlotSystem).id
    (α := (E.toSlotSystem.formsCommutativeCoefficientsAction B.reductiveAction
          T).tensorCoefficients)
    (β := (d.reductiveAction B).tensorCoefficients)
    (d.equivariant_forms B)
    injective_id
    (d.forms_bijective B h₀)

theorem includeCoefficients_weakEquiv (h₀ : ∀ x : J, Bijective
      (algebraMap ℂ (D.algebra (E.presentedGroupoid x)).A)) :
    WeakEq (D.includeCoefficients B E k w) :=
  fun x => ⟨(D.includeCoefficients_full B E k w x (h₀ x)).ff, ess_obj surjective_id⟩

variable {D B} {D' : GroupoidSystem S'} {C : GroupSplitting h S' R'}
  {U : GroupSplitting .bare S' R'}
  (k' : D'.Monoidal) (w' : D'.AllowsScaling T)

theorem Map.includeWords_onto (r : GroupMap C B) (m : D.Map D' r.p) :
    D.includeWords B E k w ≫ m.onto r E k k' w w' =
      D'.includeWords C E k' w' := by
  let s := SplitSystemMap.intertwinesAlong T E.toSlotSystem.id r.map
  let φ := m.algebraDiagram E k k' w w'
  have g := m.gaugeCompatible E k k' w w'
  exact MatrixLabels.includeScalars_seq
    (φ.coefficientForms s (d := D.gauge E k w) (e := D'.gauge E k' w') g).tensorCoefficients
    (P := LabelledWord.wordRepresentations h E.toSlotSystem)
    (α := ((D.gauge E k w).reductiveAction B).tensorCoefficients)
    (β := ((D'.gauge E k' w').reductiveAction C).tensorCoefficients)
    (φ.equivariant_coefficientForms s E.toSlotSystem.id (fun _ _ => rfl) g)

theorem Map.includeWords_mapWeighted (r : GroupMap U B) (m : D.Map D' r.p) :
    D.includeWords B E k w ≫ m.mapWeighted r E k k' w w' =
      wordDiagramErase h E.toSlotSystem ≫ D'.includeWords U E k' w' := by
  let s := SplitSystemMap.intertwinesAlong T E.toSlotSystem.id r.map
  let φ := m.algebraDiagram E k k' w w'
  have g := m.gaugeCompatible E k k' w w'
  exact MatrixLabels.includeScalars_natural
    (LabelledWord.wordRepresentationsErase h E.toSlotSystem)
    (φ.coefficientForms s (d := D.gauge E k w) (e := D'.gauge E k' w') g).tensorCoefficients
    (α := ((D.gauge E k w).reductiveAction B).tensorCoefficients)
    (β := ((D'.gauge E k' w').reductiveAction U).tensorCoefficients)
    (φ.equivariant_coefficientForms s E.toSlotSystem.id (fun _ _ => rfl) g)

end GroupoidSystem

abbrev functionDiagram (B : GroupSplitting h S R) (E : PresentationDiagram J) (n : NowhereZero T) :=
  (functionSystem S).weightedDGDiagram B E (functionSystem_monoidal S) (n.allowedScaling S)

def toFunctionDiagram (B : GroupSplitting h S R) (E : PresentationDiagram J) (n : NowhereZero T) :
    coefficientDiagram B E.toSlotSystem T ⟶ functionDiagram B E n :=
  (functionSystem S).includeCoefficients B E (functionSystem_monoidal S) (n.allowedScaling S)

theorem toFunctionDiagram_weakEquiv (B : GroupSplitting h S R) (L : SlotSystem J)
    (n : NowhereZero T) :
    WeakEq (toFunctionDiagram B (.discrete L) n) :=
  (functionSystem S).includeCoefficients_weakEquiv B (.discrete L) _ _ fun x =>
    ((discretePresentation (L.slotsAt x)).holonomySpace S).scalar_bijective default

abbrev frameDiagram (h : PhaseMode) (E : PresentationDiagram J) (n : NowhereZero T) :=
  functionDiagram (frameGroupSplitting h) E n

def toFrameDiagram (h : PhaseMode) (E : PresentationDiagram J) (n : NowhereZero T) :
    wordDiagram h E.toSlotSystem ⟶ frameDiagram h E n :=
  (functionSystem _).includeWords (frameGroupSplitting h) E (functionSystem_monoidal _)
    (n.allowedScaling _)

theorem toFrameDiagram_weakEquiv (h : PhaseMode) (L : SlotSystem J) (n : NowhereZero T) :
    WeakEq (toFrameDiagram h (.discrete L) n) := by
  rw [toFrameDiagram, ← GroupoidSystem.includeWords_includeCoefficients]
  exact (includeWords_weakEquiv h L T).comp (toFunctionDiagram_weakEquiv
      (frameGroupSplitting h) L n)

namespace GroupMap

variable {B : GroupSplitting h S R} {C : GroupSplitting h S' R'}

def mapDiagram (r : GroupMap C B) (E : PresentationDiagram J) (n : NowhereZero T) :
    functionDiagram B E n ⟶ functionDiagram C E n :=
  (functionSystemMap r.arrow).onto r E
    (functionSystem_monoidal S) (functionSystem_monoidal S') (n.allowedScaling S)
      (n.allowedScaling S')

end GroupMap

def extendFrame (B : GroupSplitting h S R) (E : PresentationDiagram J) (n : NowhereZero T) :
    frameDiagram h E n ⟶ functionDiagram B E n :=
  (GroupMap.base B).mapDiagram E n

theorem coefficientSquare (B : GroupSplitting h S R) (E : PresentationDiagram J)
    (n : NowhereZero T) :
    toFrameDiagram h E n ≫ extendFrame B E n =
      includeWords B E.toSlotSystem T ≫ toFunctionDiagram B E n :=
  ((functionSystemMap _).includeWords_onto E _ _ _ _ (GroupMap.base B)).trans
    ((functionSystem S).includeWords_includeCoefficients B E _ _).symm

def forgetLabels (h : PhaseMode) (E : PresentationDiagram J) (n : NowhereZero T) :
    frameDiagram h E n ⟶ frameDiagram .bare E n :=
  (functionSystemMap (GroupMap.erase h).arrow).mapWeighted (GroupMap.erase h) E
    (functionSystem_monoidal _) (functionSystem_monoidal _) (n.allowedScaling _)
      (n.allowedScaling _)

theorem forgetLabels_sq (h : PhaseMode) (E : PresentationDiagram J) (n : NowhereZero T) :
    toFrameDiagram h E n ≫ forgetLabels h E n =
      wordDiagramErase h E.toSlotSystem ≫ toFrameDiagram .bare E n :=
  (functionSystemMap _).includeWords_mapWeighted E _ _ _ _ (GroupMap.erase h)

variable {E H : PresentationDiagram J} (m : E.Hom H) (n : NowhereZero T)

def mapDiagram (B : GroupSplitting h S R) (n : NowhereZero T) (m : E.Hom H) :
    functionDiagram B E n ⟶ functionDiagram B H n :=
  (functionSystem S).change B (functionSystem_monoidal S) (n.allowedScaling S) m

theorem extendFrame_mapDiagram (B : GroupSplitting h S R) :
    mapDiagram (frameGroupSplitting h) n m ≫ extendFrame B H n =
      extendFrame B E n ≫ mapDiagram B n m :=
  (functionSystemMap _).onto_change _ _ _ _ (GroupMap.base B) m

theorem forgetLabels_mapDiagram (h : PhaseMode) :
    mapDiagram (frameGroupSplitting h) n m ≫ forgetLabels h H n =
      forgetLabels h E n ≫ mapDiagram (frameGroupSplitting .bare) n m :=
  (functionSystemMap _).mapWeighted_change _ _ _ _ (GroupMap.erase h) m

universe u' v'
variable {I : Type u'} [Category.{v'} I] [HasProjections I] {F : I ⥤ J}
  (s : PreservesCuts F)

theorem NowhereZero.pullback (n : NowhereZero T) (s : PreservesCuts F) :
    NowhereZero (T.onCutPreserving s) :=
  fun _ _ f => n (F.map f)

theorem pull_wordDiagram (h : PhaseMode) (L : SlotSystem J) :
    s.pullObj (wordDiagram h L) = wordDiagram h (L.onCutPreserving s) := rfl

theorem pull_coefficientDiagram (B : GroupSplitting h S R) (L : SlotSystem J)
    (T : DilationCharacter J) :
    s.pullObj (coefficientDiagram B L T) = coefficientDiagram B (L.onCutPreserving s)
      (T.onCutPreserving s) := rfl

end

end OAI.CategoryTheory.GroupoidCoefficients
