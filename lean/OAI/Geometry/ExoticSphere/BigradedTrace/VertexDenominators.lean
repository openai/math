import OAI.Geometry.ExoticSphere.BigradedTrace.AnnulusTurns
import OAI.Geometry.ExoticSphere.BigradedTrace.ComparisonSquare

/-!
Slot and vertex denominators transfer from the classical charts to central elements of the actual
algebras and satisfy the Ore conditions.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

namespace BigradedTrace
open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG

set_option backward.isDefEq.respectTransparency false

open JetCharts JetBounds OAI.CategoryTheory.DG.DerivedBimodule
open Incidence Decomposition Skein.EnhancedSewing Charge.Collar SlotAction
open scoped OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass
attribute [local irreducible] Morita.QuasiFunctor.compose

variable {r : HeightSplitting} {P : SeamDecomposition r}
variable {H : Morita.PerfectHulls} {b : CylinderOps} {R : PhasedCategories}
  {D : AnnularWords.AnnularModel R b} {L : CurrentCharacterization}
variable {pin : Morita.DegreeZeroClass (AnnularWords.vacuumEnd D.models R) ()}
  {F : CollarData H b pin P}
variable {T : JetRealization L D} {Z : AnnularWords.AnnulusInTorus D.models}
  {j : IntegrationFiltration T Z}
variable {c : SurfaceAlgebras} {a : c.Layers} {k : GenericLocalization F}
  {m : AnnularComparison a j pin}
attribute [local instance] pureDegreeLeg

open MvPolynomial

namespace ClassicalComparison

variable (p : ClassicalComparison k m)

abbrev chartComparison (p : ClassicalComparison k m) : ChartComparison (c.algebra ∘ shape) k.raw :=
  ⟨p.classic, p.actual, p.derivedAgreement, p.map⟩

def pantDenominators (i : Incidence.Seam) (hi : i.val < 6) : Set (Morita.PolynomialRing (Legs .pants)) :=
  rename (p.order i hi) '' seamDenominators i

lemma tight_pantDenominators (i hi) : admissibleUnit (Legs .pants) ⊆ p.pantDenominators i hi := by
  intro y hy
  refine ⟨_, admissibleUnit_subset _ (admissibleUnit_map (p.order i hi).symm hy), ?_⟩
  simp [rename_rename]

def parameterDenominators : ∀ a : HandleColors, Set (Morita.PolynomialRing (Legs (shape a)))
  | .band => admissibleUnit _
  | .vertex i hi => p.pantDenominators i hi

abbrev chartDenominators (dia : Bool) : BigradedTrace.Denominators (c.algebra ∘ shape) :=
  fun a => c.degreeZeroDenominatorsC (shape a) (p.parameterDenominators a) dia

lemma chartDenominators_centralHomogeneous (dia a) :
    ∀ x ∈ p.chartDenominators dia a, Morita.CentralFractions.CentralAntidiagonal x := by
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨n, g⟩ := (degreeZeroDenominators_dew _ hs).degree
  exact ⟨⟨n, Morita.JetEvaluation.map_degree _ _ g⟩, m.compatible.central _ s⟩

lemma chartDenominators_ore (dia a) :
    Morita.OreSystem (Morita.generatedFamilies (p.chartDenominators dia a)) :=
  Morita.CentralFractions.centralAntidiagonal_ore (p.chartDenominators_centralHomogeneous dia a)

open JetCharts.parameterAlgebra

lemma classic_leg (i hi l x) :
    homologyMap (p.classic.leg i hi l) ((c.parameterArrow .annulus).ring x) =
      (c.parameterArrow .pants).ring
        ((renameVariables (fun _ => p.order i hi l)).ring x) := by
  have e : (homologyMap (p.classic.leg i hi l)).comp (c.parameterArrow .annulus).ring =
      (c.parameterArrow .pants).ring.comp (renameVariables (fun _ => p.order i hi l)).ring := by
    apply parameterAlgebra.hom_ext
    intro j n; obtain rfl := Subsingleton.elim j 0
    exact (p.leg i hi l n).trans
      (congrArg (c.parameterArrow .pants).ring (renameVariables_x (fun _ => p.order i hi l) 0 n).symm)
  exact DFunLike.congr_fun e x

theorem preservesDegreeSets (dia) :
    PreservesDegreeSets (p.chartDenominators dia) p.chartComparison.classic := by
  refine PreservesDegreeSets.unsigned (fun a => homogeneous_of_generatedFamilies
      (p.chartDenominators_ore dia a)) ?_
  rintro i hi l _ ⟨x, hx, rfl⟩
  exact ⟨_, degreeZeroDenominators_mono (p.tight_pantDenominators i hi) le_rfl
      (allowedDenominators_map _ hx),
    (p.classic_leg i hi l x).symm⟩

lemma image_annulus_parameter :
    (homologyMap (p.map.run .band) (c.legSeries .annulus 0).constantTerm).val = pin.val := by
  rw [homologyMap, p.slot_agreement, Morita.AlgebraMorphismClass.comp_algebraMap,
    Morita.AlgebraMorphismClass.ofMorphism_algebraMap]
  exact m.mark_eq

lemma slot_var :
    homologyMap (p.map.run .band) (c.legSeries .annulus 0).constantTerm =
      F.annular.slot.endEval emptyTangle (X ()) :=
  p.image_annulus_parameter.trans F.annular.pinned.symm

lemma slot_poly (x : Morita.PolynomialRing Unit) :
    homologyMap (p.map.run .band)
      ((c.parameterArrow .annulus).ring (annularParameter.eval (rename (fun _ => 0) x))) =
      F.annular.slot.endEval emptyTangle x := by
  have e : (homologyMap (p.map.run .band)).comp
      ((c.parameterArrow .annulus).ring.comp (annularParameter.eval.comp (rename (fun _ => 0)))) =
      F.annular.slot.endEval emptyTangle := by
    apply MvPolynomial.algHom_ext
    rintro ⟨⟩
    exact (congrArg
      (fun z => homologyMap (p.map.run .band) ((c.parameterArrow .annulus).ring (annularParameter.eval z)))
      (rename_X (fun _ : Unit => 0) ())).trans p.slot_var
  exact DFunLike.congr_fun e x

lemma vertex_var (i hi l) :
    homologyMap (p.map.run (.vertex i hi)) (c.legSeries .pants (p.order i hi l)).constantTerm =
      (F.v i).vertex.endEval emptyTangle (X l) := by
  calc
    _ = homologyMap (p.chartComparison.classic.leg i hi l ≫ p.chartComparison.compare _)
        (c.legSeries .annulus 0).constantTerm := by
          rw [homologyMap_comp]
          exact congrArg _ (p.leg i hi l 0).symm
    _ = homologyMap (k.raw.leg i trivial l)
        (homologyMap (p.map.run .band) (c.legSeries .annulus 0).constantTerm) := by rw [p.chartComparison.leg,homologyMap_comp]; rfl
    _ = _ := (congrArg (quasiFunctorClass (k.raw.leg i trivial l)).onCohomology p.image_annulus_parameter).trans (k.raw_leg i l)

lemma vertex_poly (i hi) (x : Morita.PolynomialRing (Decomposition.IncidentSlots i)) :
    homologyMap (p.map.run (.vertex i hi))
      ((c.parameterArrow .pants).ring (base (rename (p.order i hi) x))) =
      (F.v i).vertex.endEval emptyTangle x := by
  have e : (homologyMap (p.map.run (.vertex i hi))).comp
      ((c.parameterArrow .pants).ring.comp (base.comp (rename (p.order i hi)))) =
      (F.v i).vertex.endEval emptyTangle := by
    apply MvPolynomial.algHom_ext
    intro l
    exact (congrArg
      (fun z => homologyMap (p.map.run (.vertex i hi)) ((c.parameterArrow .pants).ring z))
      ((congrArg base (rename_X (p.order i hi) l)).trans (base_X _))).trans
        (p.vertex_var i hi l)
  exact DFunLike.congr_fun e x

lemma mapDenominators_slot :
    p.chartComparison.mapDenominators (p.chartDenominators false) .band =
      F.annular.slot.endEval emptyTangle '' {x | x ≠ 0} := by
  have e := allowedDenominators_generic (0 : Legs .annulus)
  change homologyMap (p.map.run .band) '' ((c.parameterArrow .annulus).ring '' allowedDenominators _
      false) = _
  rw [e, Morita.JetEvaluation.constantDenominators, Set.image_image, Set.image_image]
  exact Set.image_congr (fun x _ => p.slot_poly x)

lemma mapDenominators_vertex (i hi) :
    p.chartComparison.mapDenominators (p.chartDenominators false) (.vertex i hi) =
      (F.v i).vertex.endEval emptyTangle '' seamDenominators i := by
  change homologyMap (p.map.run (.vertex i hi)) ''
    ((c.parameterArrow .pants).ring '' degreeZeroDenominators (p.pantDenominators i hi) false) = _
  rw [degreeZeroDenominators_false, pantDenominators, Set.image_image, Set.image_image,
      Set.image_image]
  exact Set.image_congr (fun x _ => p.vertex_poly i hi x)

theorem mapDenominators_localizesAt [HasOreLocalization] (a) :
    LocalizesAt (p.chartComparison.mapDenominators (p.chartDenominators false) a)
      (k.localize.run (HandleColors.includeColor a)) := by
  cases a with
  | band =>
    rw [p.mapDenominators_slot]
    exact LocalizesAt.of_uniform k.slot (Morita.PolynomialLocalization.endMap_isLocalization ..)
  | vertex i hi =>
    rw [p.mapDenominators_vertex]
    exact LocalizesAt.of_uniform (k.vertex i)
      (Morita.PolynomialLocalization.endMap_isLocalization ..)

end ClassicalComparison
end BigradedTrace

end

end OAI.Geometry.ExoticSphere

/-! Centrality on the actual side. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

namespace BigradedTrace
open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG

set_option backward.isDefEq.respectTransparency false

open JetCharts JetBounds OAI.CategoryTheory.DG.DerivedBimodule
open Incidence Decomposition Skein.EnhancedSewing Charge.Collar SlotAction
open scoped OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass
attribute [local irreducible] Morita.QuasiFunctor.compose

variable {r : HeightSplitting} {P : SeamDecomposition r}
variable {H : Morita.PerfectHulls} {b : CylinderOps} {R : PhasedCategories}
  {D : AnnularWords.AnnularModel R b} {L : CurrentCharacterization}
variable {pin : Morita.DegreeZeroClass (AnnularWords.vacuumEnd D.models R) ()}
  {F : CollarData H b pin P}
variable {T : JetRealization L D} {Z : AnnularWords.AnnulusInTorus D.models}
  {j : IntegrationFiltration T Z}
variable {c : SurfaceAlgebras} {a : c.Layers} {k : GenericLocalization F}
  {m : AnnularComparison a j pin}
attribute [local instance] pureDegreeLeg

open RestorationSquare

theorem LabeledDiagram.central {A : SignedColor → Morita.DGAlgebra} (z : LabeledDiagram A)
    {x : Morita.AlgebraCohomology (A .band)} (hx : EvenDiagonal x) (y) :
    Commute x y := by
  let a := ContextPresentation.atom (.band : SignedColor)
  have left : a.contextMap a (Inputs.left _ _ ≫ VertexActions.stack) = 𝟙 _ := by
    have e : Inputs.left a.toInputs a.toInputs ≫ VertexActions.stack = 𝟙 _ :=
      VertexActions.delete_attachBand ..
    rw [e, ContextPresentation.contextMap_id]
  obtain ⟨b, rfl⟩ := (quasiFunctorClass_iso (z.label .band)).algebraMap_bijective.2 y
  have c := band_central z.diagram a a z.segal VertexActions.total_stack
    (Active.id _) left VertexActions.right_stack
    (hx.map (quasiFunctorClass (inv (z.label .band)))) b
  rw [SplitDiagram.map_id, ho_id, quasiFunctorClass_id, OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.id_algebraMap] at c
  have d := c.map (homologyMap (z.label .band))
  erw [← homologyMap_comp, IsIso.inv_hom_id, homologyMap_id] at d
  exact d

theorem brook_evenDiagonal {A : Morita.DGAlgebra} (b : Morita.JetEvaluation A) (n) :
    EvenDiagonal (b.coefficient n) :=
  evenDiagonal_iff.mpr ⟨n, b.degree n⟩

open JetCharts.parameterAlgebra MvPolynomial

private theorem central_fount {I : Type} {A : Morita.DGAlgebra}
    (f : Morita.AlgebraCohomology (parameterAlgebra I) →ₐ[ℂ] Morita.AlgebraCohomology A) (y)
    (h : ∀ i n, Commute (f ((jetCoordinate i).coefficient n)) y) (x) :
    Commute (f x) y := by
  obtain ⟨p, rfl⟩ := gradedInclusion_bijective.2 x
  induction p using MvPolynomial.induction_on with
  | C z =>
    rw [← MvPolynomial.algebraMap_eq, gradedInclusion.commutes, f.commutes]
    exact Algebra.commutes ..
  | add p q hp hq => rw [map_add,map_add]; exact hp.add_left hq
  | mul_X p i hp =>
    rcases i with ⟨i, n⟩
    rw [map_mul, map_mul, ← jetCoordinate_x]
    exact hp.mul_left (h i n)

namespace ClassicalComparison

variable (p : ClassicalComparison k m)

lemma actual_var (i hi l n) :
    homologyMap (p.chartComparison.compare (.vertex i hi))
      ((c.legSeries .pants (p.order i hi l)).coefficient n) =
      homologyMap (k.raw.leg i trivial l)
        (homologyMap (p.chartComparison.compare .band) ((c.legSeries .annulus 0).coefficient
              n)) := by
  have e :=
    congrArg (fun f => homologyMap f ((c.legSeries .annulus 0).coefficient n))
      (p.chartComparison.leg i hi l)
  rw [homologyMap_comp, homologyMap_comp] at e
  exact (congrArg (homologyMap (p.chartComparison.compare (.vertex i hi)))
      (p.leg i hi l n).symm).trans e

lemma actual_central (b : HandleColors) (x y) :
    Commute
      (homologyMap (p.chartComparison.compare b) ((c.parameterArrow (shape b)).ring x)) y := by
  refine central_fount
    ((homologyMap (p.chartComparison.compare b)).comp (c.parameterArrow (shape b)).ring) _ ?_ _
  intro j n
  have g :=
    (brook_evenDiagonal (c.legSeries .annulus 0) n).map (quasiFunctorClass
        (p.chartComparison.compare .band))
  cases b with
  | band =>
    obtain rfl := @Subsingleton.elim (Legs .annulus) _ j 0
    exact k.raw.central g _
  | vertex i hi =>
    obtain ⟨l, rfl⟩ := (p.order i hi).surjective j
    exact (p.actual_var i hi l n).symm ▸ k.raw.leg_central i trivial l g _

lemma actual_centralHomogeneous (dia b) :
    ∀ x ∈ p.chartComparison.mapDenominators (p.chartDenominators dia) b,
      Morita.CentralFractions.CentralAntidiagonal x := by
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨n, g⟩ := (p.chartDenominators_centralHomogeneous dia b _ hs).degree
  refine ⟨⟨n, (quasiFunctorClass _).onCohomology.map_degree g⟩, ?_⟩
  obtain ⟨x, -, rfl⟩ := hs
  exact p.actual_central b x

lemma mapDenominators_ore (dia b) :
    Morita.OreSystem (Morita.generatedFamilies (p.chartComparison.mapDenominators
          (p.chartDenominators dia) b)) :=
  Morita.CentralFractions.centralAntidiagonal_ore (p.actual_centralHomogeneous dia b)

end ClassicalComparison

theorem LocalizesAt.centralHomogeneous [HasOreLocalization] {A B : Morita.DGAlgebra} {S}
    {f : DerivedHom A B}
    (w : LocalizesAt S f) {x} (d : Morita.CentralFractions.CentralAntidiagonal x) :
    Morita.CentralFractions.CentralAntidiagonal (homologyMap f x) := by
  rw [homologyMap, ← (Represents.representative f).ring]
  exact d.localize (w.spec (.representative f))

end BigradedTrace

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

namespace BigradedTrace
open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG

set_option backward.isDefEq.respectTransparency false

open Incidence SlotAction RestorationSquare

section
variable {σ : Bool} {v : Set Incidence.Seam} {A B : VertexColor σ v → Morita.DGAlgebra}
variable {x : LabeledDiagram A} {y : LabeledDiagram B}

def LabeledDiagram.inducedDenominators (x : LabeledDiagram A)
    (z : Morita.AlgebraCohomology (A .band)) :
    BigradedTrace.Denominators A
  | .band => {z}
  | .vertex i hi => Set.range (fun l => homologyMap (x.leg i hi l) z)

lemma DiagramMap.inducedDenominators (q : DiagramMap x y) (z b) :
    homologyMap (q.run b) '' x.inducedDenominators z b = y.inducedDenominators
      (homologyMap (q.run .band) z) b := by
  cases b with
  | band => exact Set.image_singleton
  | vertex i hi =>
    rw [LabeledDiagram.inducedDenominators, LabeledDiagram.inducedDenominators, ← Set.range_comp]
    exact congrArg Set.range (funext fun l => by
      dsimp only [Function.comp]
      rw [← homologyMap_comp, q.leg, homologyMap_comp])

lemma LabeledDiagram.inducedDenominators_centralHomogeneous (x : LabeledDiagram A) {z}
    (d : Morita.CentralFractions.CentralAntidiagonal z) (b) :
    ∀ s ∈ x.inducedDenominators z b, Morita.CentralFractions.CentralAntidiagonal s := by
  cases b with
  | band => rintro s (rfl : s = z); exact d
  | vertex i hi =>
    rintro _ ⟨l, rfl⟩
    obtain ⟨n, g⟩ := d.degree
    exact ⟨⟨n, (DerivedBimodule.quasiFunctorClass _).onCohomology.map_degree g⟩,
      x.leg_central i hi l (evenDiagonal_iff.mpr d.degree)⟩

lemma LabeledDiagram.inducedDenominators_ore (x : LabeledDiagram A) {z}
    (d : Morita.CentralFractions.CentralAntidiagonal z) (b) :
    Morita.OreSystem (Morita.generatedFamilies (x.inducedDenominators z b)) :=
      Morita.CentralFractions.centralAntidiagonal_ore (x.inducedDenominators_centralHomogeneous d b)

lemma LabeledDiagram.inducedDenominators_leg (x : LabeledDiagram A) (z i hi l) :
    Set.MapsTo (homologyMap (x.leg i hi l)) (x.inducedDenominators z .band)
      (x.inducedDenominators z _) := by
  rintro s (rfl : s = z)
  exact ⟨l, rfl⟩

end

variable {A : HandleColors → Morita.DGAlgebra} {B : SignedColor → Morita.DGAlgebra}
  {k : LabeledDiagram B}

lemma LabeledDiagram.inducedDenominators_preservesDegreeSets (x : LabeledDiagram A) {z}
    (d : Morita.CentralFractions.CentralAntidiagonal z) :
    PreservesDegreeSets (x.inducedDenominators z) x :=
  PreservesDegreeSets.unsigned (fun b => homogeneous_of_generatedFamilies
      (x.inducedDenominators_ore d b)) (x.inducedDenominators_leg z)

lemma LabeledDiagram.inducedDenominators_turn (x : LabeledDiagram B) {z}
    (d : Morita.CentralFractions.CentralAntidiagonal z)
    (fix : ∀ u, homologyMap (x.turn u) z = z) :
    PreservesDegreeSets (x.inducedDenominators z) x := by
  refine PreservesDegreeSets.signed (fun b => homogeneous_of_generatedFamilies
      (x.inducedDenominators_ore d b)) (x.inducedDenominators_leg z) ?_
  rintro u s (rfl : s = z)
  exact fix _

lemma ChartComparison.mapDenominators_inducedDenominators (x : ChartComparison A k) (z b) :
    x.mapDenominators (x.classic.inducedDenominators z) b =
      k.inducedDenominators (homologyMap (x.compare .band) z) (HandleColors.includeColor b) := by
  cases b with
  | band => exact Set.image_singleton
  | vertex i hi =>
    change homologyMap _ '' Set.range _ = Set.range _
    rw [← Set.range_comp]
    exact congrArg Set.range (funext fun l => by
      dsimp only [Function.comp]
      rw [← homologyMap_comp, x.leg, homologyMap_comp]; rfl)

end BigradedTrace

end

end OAI.Geometry.ExoticSphere
