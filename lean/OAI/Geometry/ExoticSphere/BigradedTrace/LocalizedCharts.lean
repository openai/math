import OAI.Geometry.ExoticSphere.BigradedTrace.RestrictionBimodule
import OAI.Geometry.ExoticSphere.BigradedTrace.VertexDenominators

/-!
Turn invariance controls the second localization. The resulting slot and vertex charts retain
compatible filtrations.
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

def vertexFamily {σ : Bool} {v : Set Incidence.Seam}
    (A : Morita.DGAlgebra) (B : ∀ i (_ : i ∈ v), Morita.DGAlgebra) : VertexColor σ v →
      Morita.DGAlgebra
  | .band => A
  | .vertex i h => B i h

abbrev VertexAlgebras := ∀ (i : Incidence.Seam) (_ : i.val < 6), Morita.DGAlgebra

structure VertexComparison (p : ClassicalComparison k m) (s : m.LocalizedComparison) where
  vertex : VertexAlgebras
  chartComparison : ChartComparison (vertexFamily s.S vertex) k.generic
  step : ComparisonSquare k.localize p.chartComparison chartComparison
  localizesComparison : LocalizesComparison (p.chartDenominators false) step
  slot : step.classic .band = s.compatibleC

theorem ClassicalComparison.nonempty_vertexComparison [HasOreLocalization]
    (p : ClassicalComparison k m) (s : m.LocalizedComparison) :
    Nonempty (VertexComparison p s) := by
  choose B q w using fun i hi =>
    LocalizesAt.exists_of_ore (p.chartDenominators_ore false (.vertex i hi))
  let f : ∀ a : HandleColors, DerivedHom ((c.algebra ∘ shape) a) (vertexFamily s.S B a)
    | .band => s.compatibleC
    | .vertex i hi => q i hi
  have classic : ∀ a, LocalizesAt (p.chartDenominators false a) (f a)
    | .vertex i hi => w i hi
    | .band => by
        change LocalizesAt (c.algebraDenominators .annulus false) s.compatibleC
        apply LocalizesAt.of_spec (.representative _)
        rw [SurfaceAlgebras.algebraDenominators, allowedDenominators_generic (0 : Legs .annulus)]
        exact s.square.localizes_algebra
  obtain ⟨g, u, v, e⟩ :=
    (p.preservesDegreeSets false).comparisonSquare classic p.mapDenominators_localizesAt
  exact ⟨B, g, u, v, e .band⟩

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

variable {p : ClassicalComparison k m} {s : m.LocalizedComparison}

open RestorationSquare

namespace VertexComparison

variable (f : VertexComparison p s)

abbrev firstJet :=
  homologyMap (f.step.classic .band) (c.legSeries .annulus 0).linearTerm

abbrev jetImage :=
  homologyMap (f.chartComparison.compare .band) f.firstJet

abbrev chartDenominators :=
  f.chartComparison.classic.inducedDenominators f.firstJet

lemma firstJet_centralHomogeneous [HasOreLocalization] :
    Morita.CentralFractions.CentralAntidiagonal f.firstJet :=
  (f.localizesComparison.classic .band).centralHomogeneous
    ⟨evenDiagonal_iff.mp (brook_evenDiagonal _ _), m.compatible.central _ _⟩

lemma jetImage_centralHomogeneous : Morita.CentralFractions.CentralAntidiagonal f.jetImage := by
  have h : EvenDiagonal f.jetImage :=
    ((brook_evenDiagonal _ _).map (quasiFunctorClass _)).map (quasiFunctorClass _)
  exact ⟨evenDiagonal_iff.mp h, k.generic.central h⟩

variable (t : LocalizedComparison F.annular s.record)

lemma firstJet_eq :
    f.firstJet = t.slotEstimate.holonomy.ring t.slotEstimate.generators.linearTerm := by
  rw [firstJet, f.slot]
  exact ((LocalizationWitness.annulusLocalization t).jets_j 1).symm

lemma jetImage_eq : f.jetImage = t.slotEstimate.first := by
  rw [jetImage, firstJet, ← homologyMap_comp, f.step.commutes, homologyMap_comp]
  exact (LocalizationWitness.agree t p _).symm.trans
    ((LocalizationWitness.annulusLocalization t).evaluateParameter_x 1)

include t in
lemma jetImage_fix (u) : homologyMap (k.generic.turn u) f.jetImage = f.jetImage := by
  rw [f.jetImage_eq t, homologyMap, ← (Represents.representative _).ring]
  exact LocalizationWitness.fixed t p u t.slotEstimate.generators.linearTerm

end VertexComparison

abbrev slotAndVertices (A : Morita.DGAlgebra) (B : Incidence.Seam → Morita.DGAlgebra) :
    SignedColor → Morita.DGAlgebra :=
  vertexFamily A (fun i _ => B i)

structure LocalizedCharts (f : VertexComparison p s) where
  slotAlgebra : Morita.DGAlgebra
  vertexFamily : Incidence.Seam → Morita.DGAlgebra
  labeledDiagram : LabeledDiagram (slotAndVertices slotAlgebra vertexFamily)
  localizationMap : DiagramMap k.generic labeledDiagram
  localizesAt (b : SignedColor) : LocalizesAt (k.generic.inducedDenominators f.jetImage b) (localizationMap.run b)
  annulusAlgebra : Morita.DGAlgebra
  vertex : VertexAlgebras
  chartComparison : ChartComparison (BigradedTrace.vertexFamily annulusAlgebra vertex) labeledDiagram
  step : ComparisonSquare localizationMap f.chartComparison chartComparison
  localizesComparison : LocalizesComparison f.chartDenominators step

theorem VertexComparison.localizedCharts [HasOreLocalization] (f : VertexComparison p s)
    (t : LocalizedComparison F.annular s.record) :
    Nonempty (LocalizedCharts f) := by
  choose B m w using fun b => LocalizesAt.exists_of_ore
    (k.generic.inducedDenominators_ore f.jetImage_centralHomogeneous b)
  let O := slotAndVertices (B .band) (fun i => B (SlotAction.vertex i))
  let M : ∀ b, DerivedHom (genericTargets F b) (O b)
    | .band => m .band
    | .vertex i _ => m (SlotAction.vertex i)
  have sM : ∀ b, LocalizesAt (k.generic.inducedDenominators f.jetImage b) (M b)
    | .band => w .band
    | .vertex i _ => w (SlotAction.vertex i)
  obtain ⟨diagram, r, e⟩ :=
    (k.generic.inducedDenominators_turn f.jetImage_centralHomogeneous (f.jetImage_fix t)).realize
    (fun b => (sM b).localization)
  have localizesAt (b) : LocalizesAt (k.generic.inducedDenominators f.jetImage b) (r.run b) :=
    (e b).symm ▸ sM b

  choose A g w using fun b => LocalizesAt.exists_of_ore
    (f.chartComparison.classic.inducedDenominators_ore f.firstJet_centralHomogeneous b)
  let V : VertexAlgebras := fun i h => A (.vertex i h)
  let N : ∀ b : HandleColors, DerivedHom (vertexFamily s.S f.vertex b) (vertexFamily (A .band) V b)
    | .band => g .band
    | .vertex i h => g (.vertex i h)
  have hN : ∀ b, LocalizesAt (f.chartDenominators b) (N b)
    | .band => w .band
    | .vertex i h => w (.vertex i h)
  have hM (b) :
      LocalizesAt (f.chartComparison.mapDenominators f.chartDenominators b)
        (r.run (HandleColors.includeColor b)) := by
    rw [VertexComparison.chartDenominators, ChartComparison.mapDenominators_inducedDenominators]
    exact localizesAt _
  obtain ⟨y, q, v, -⟩ :=
    (f.chartComparison.classic.inducedDenominators_preservesDegreeSets
        f.firstJet_centralHomogeneous).comparisonSquare hN hM
  exact ⟨_, _, diagram, r, localizesAt, A .band, V, y, q, v⟩

end BigradedTrace

end

end OAI.Geometry.ExoticSphere

/-! The composite has the full diamond localization property. -/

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

variable {p : ClassicalComparison k m} {s : m.LocalizedComparison}

namespace ClassicalComparison

variable (p)

abbrev inducedDenominators :=
  p.classic.inducedDenominators (c.legSeries .annulus 0).linearTerm

lemma inducedDenominators_eq (b) :
    p.inducedDenominators b = (c.parameterArrow (shape b)).ring '' Set.range
      (fun i => (parameterAlgebra.jetCoordinate i).linearTerm) := by
  cases b with
  | band =>
    ext x; constructor
    · rintro (rfl : x = (c.legSeries .annulus 0).linearTerm)
      exact ⟨_, ⟨(0 : Legs .annulus), rfl⟩, rfl⟩
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      obtain rfl := @Subsingleton.elim (Legs .annulus) _ i 0
      exact Eq.refl _
  | vertex i hi =>
    ext x; constructor
    · rintro ⟨l, rfl⟩
      exact ⟨_, ⟨p.order i hi l, rfl⟩, (p.leg i hi l 1).symm⟩
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      obtain ⟨l, rfl⟩ := (p.order i hi).surjective j
      exact ⟨l, p.leg i hi l 1⟩

lemma chartDenominators_union (b) :
    p.chartDenominators true b = p.chartDenominators false b ∪ p.inducedDenominators b := by
  simp only [chartDenominators, SurfaceAlgebras.degreeZeroDenominatorsC,
      degreeZeroDenominators_true, degreeZeroDenominators_false, inducedDenominators_eq,
      Set.image_union]

lemma mapDenominators_union (b) :
    p.chartComparison.mapDenominators (p.chartDenominators true) b =
      p.chartComparison.mapDenominators (p.chartDenominators false) b ∪
        p.chartComparison.mapDenominators p.inducedDenominators b := by
  rw [ChartComparison.mapDenominators, p.chartDenominators_union, Set.image_union]

end ClassicalComparison

lemma VertexComparison.inducedDenominators (f : VertexComparison p s) (b) :
    homologyMap (f.step.classic b) '' p.inducedDenominators b = f.chartDenominators b :=
  f.step.left.inducedDenominators ..

lemma VertexComparison.mapDenominators (f : VertexComparison p s) (b) :
    homologyMap (k.localize.run (HandleColors.includeColor b)) '' p.chartComparison.mapDenominators
      p.inducedDenominators b =
      f.chartComparison.mapDenominators f.chartDenominators b := by
  rw [ChartComparison.mapDenominators, ChartComparison.mapDenominators, ← f.inducedDenominators,
      Set.image_image, Set.image_image]
  exact Set.image_congr fun x _ => by
    dsimp only [Function.comp]
    rw [← homologyMap_comp, f.step.commutes]
    exact (homologyMap_comp _ _ _).symm

namespace LocalizedCharts

variable {f : VertexComparison p s} (g : LocalizedCharts f)

abbrev comparisonSquare := f.step.comp g.step

theorem localizes_comp [HasOreLocalization] :
    LocalizesComparison (p.chartDenominators true) g.comparisonSquare where
  classic b := by
    rw [p.chartDenominators_union, comparisonSquare, ComparisonSquare.comp_classic]
    apply (f.localizesComparison.classic b).localizes_comp
    · rw [← p.chartDenominators_union]; exact p.chartDenominators_ore true b
    rw [f.inducedDenominators]
    exact g.localizesComparison.classic b
  actual b := by
    rw [p.mapDenominators_union, DiagramMap.comp_run]
    apply (f.localizesComparison.actual b).localizes_comp
    · rw [← p.mapDenominators_union]; exact p.mapDenominators_ore true b
    erw [f.mapDenominators b]
    exact g.localizesComparison.actual b

end LocalizedCharts
end BigradedTrace

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory

noncomputable section

set_option genInjectivity false

namespace BigradedTrace
open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG

set_option backward.isDefEq.respectTransparency false

open JetBounds OAI.CategoryTheory.DG.DerivedBimodule SlotAction
attribute [local instance] hasCofModel_alg

section
variable {A C : HandleColors → Morita.DGAlgebra} {B D : SignedColor → Morita.DGAlgebra}
variable {k : LabeledDiagram B} {l : LabeledDiagram D} {t : DiagramMap k l}
  {S : BigradedTrace.Denominators A}
variable {x : ChartComparison A k} {y : ChartComparison C l} {w : ComparisonSquare t x y}

theorem LocalizesComparison.bc [HasOreLocalization] (fr : Morita.FractionCalculus)
    (h : LocalizesComparison S w) (b) :
    DerivedBaseChange (x.compare b) (w.classic b) (t.run (HandleColors.includeColor b))
      (y.compare b) :=
  DerivedBaseChange.localizesEnd_vert fr (w.commutes b).symm (h.classic b).localizes_homology
    (h.actual b).localizes_homology

end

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

variable {p : ClassicalComparison k m} {s : m.LocalizedComparison}

/-- Raw comparison, at the level of left modules. -/
def CompatibleFiltrations (p : ClassicalComparison k m) : Prop :=
  ∀ b, FilteredExtension (p.chartComparison.compare b)
    (fun i j => (a.edge (shape b) i j).zeroMark)

lemma ClassicalComparison.fence_chartDenominators (p : ClassicalComparison k m) (dia b) :
    c.algebraDenominators (shape b) false ⊆ p.chartDenominators dia b := by
  apply Set.image_mono
  refine degreeZeroDenominators_mono ?_ (by simp)
  cases b with
  | band => exact Set.Subset.rfl
  | vertex i h => exact p.tight_pantDenominators i h

variable {C : HandleColors → Morita.DGAlgebra} {B : SignedColor → Morita.DGAlgebra}
  {l : LabeledDiagram B}
variable {dia : Bool} {y : ChartComparison C l} {t : DiagramMap k.raw l}
variable {w : ComparisonSquare t p.chartComparison y}

variable [HasOreLocalization]

lemma LocalizesComparison.rel_edge
    (h : LocalizesComparison (p.chartDenominators dia) w) (s : m.LocalizedComparison) (b i j d)
    (toll : layerBound i j d) :
    MarkedClass.RelativeBound (adjointClass (w.classic b) ⋈ₘ (a.edge (shape b) i j).zeroMark)
      d := by
  have den := Represents.representative (w.classic b)
  have fee := s.weightBounds.tensor_bounds (shape b) i j d toll
  rw [den.adjointClass (DerivedBimodule.representative _).rightAdjointData,
      Morita.Bimodule.zeroMark, ← MarkedClass.comp_eq, MarkedClass.relativeBound_iff]
  apply (fee.carry (DerivedBimodule.representative _).rightAdjointData).rel
  rw [den.ring]
  rintro _ ⟨x, hx, rfl⟩
  exact (h.classic b).localizes.inv _ (p.fence_chartDenominators dia b hx)

theorem LocalizesComparison.filtration_exists (fr : Morita.FractionCalculus)
    (har : CompatibleFiltrations p)
    (h : LocalizesComparison (p.chartDenominators dia) w) (s : m.LocalizedComparison) (b)
    {G} (g : Represents (y.compare b) G) :
    ∃ r : Morita.UnitFiltration G, RelativeLayerBounds r ∧
      ∀ i j, (r.layer i j).zeroMark =
        adjointClass (w.classic b) ⋈ₘ (a.edge (shape b) i j).zeroMark := by
  obtain ⟨r, e⟩ := ((har b).bc (h.bc fr b)).filtration_exists g
  refine ⟨r, fun i j d h' => ?_, e⟩
  rw [← MarkedClass.relativeBound_zero, e]
  exact h.rel_edge s b i j d h'

theorem LocalizesComparison.strict (fr : Morita.FractionCalculus) (har : CompatibleFiltrations p)
    (h : LocalizesComparison (p.chartDenominators dia) w) (s : m.LocalizedComparison) (b)
    {G} (g : Represents (y.compare b) G) : Morita.LeftStrict G := by
  obtain ⟨r, t, -⟩ := h.filtration_exists fr har s b g
  exact Morita.UnitFiltration.strict r t.layerBound_one

end BigradedTrace

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory OAI.CategoryTheory.BigradedDG.Morita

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

variable {p : ClassicalComparison k m} {s : m.LocalizedComparison}

attribute [local instance] AnnularComparison.iso

namespace VertexComparison

variable (f : VertexComparison p s)

private lemma square :
    (quasiFunctorClass m.comparison ≫ₜ quasiFunctorClass s.algebraMap) ≫ₜ quasiFunctorClass
      (f.chartComparison.compare .band) =
      (quasiFunctorClass m.comparison ≫ₜ j.compareVacuum.algebraClass) ≫ₜ quasiFunctorClass
        (k.localize.run .band) :=
  calc
    _ = quasiFunctorClass (f.step.classic .band) ≫ₜ quasiFunctorClass
      (f.chartComparison.compare .band) :=
      congrArg (· ≫ₜ quasiFunctorClass (f.chartComparison.compare .band))
        ((quasiFunctorClass_comp ..).symm.trans (congrArg quasiFunctorClass f.slot.symm))
    _ = quasiFunctorClass (p.chartComparison.compare .band) ≫ₜ quasiFunctorClass
      (k.localize.run .band) :=
      (quasiFunctorClass_comp ..).symm.trans ((congrArg quasiFunctorClass (f.step.commutes _)).trans
          (quasiFunctorClass_comp ..))
    _ = _ := congrArg (· ≫ₜ quasiFunctorClass (k.localize.run .band)) p.slot_agreement

private lemma path :
    Nonempty ((s.record.annulusLocalization.map.compose (DerivedBimodule.representative
            (f.chartComparison.compare .band))).MarkedIso
      (j.compareVacuum.compose (F.annular.slot.endMap emptyTangle))) := by
  rw [← OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.ofMorphism_eq, OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.ofMorphism_comp, OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.ofMorphism_comp]
  change (DerivedBimodule.representative s.algebraMap).algebraClass ≫ₜ _ = _
  rw [Represents.representative s.algebraMap, Represents.representative _, k.slot]
  apply (DerivedBimodule.quasiFunctorClass_iso m.comparison).cancel_left
  rw [← Morita.AlgebraMorphismClass.assoc, f.square, Morita.AlgebraMorphismClass.assoc]

private lemma back (i n) :
    adjointClass (f.step.classic .band) ⋈ₘ (a.edge .annulus i n).zeroMark =
      s.record.rightAdjoint.pointedBimodule.toPointedAlgebraHom ⋈ₘ
        (j.filtration.layer i n).zeroMark := by
  rw [f.slot, AnnularComparison.LocalizedComparison.compatibleC, adjointClass_comp,
      MarkedClass.assoc, m.edge_eq]
  rw [(Represents.representative s.algebraMap).adjointClass s.record.rightAdjoint]

private lemma de_seq {A B C : Morita.DGAlgebra} {P : Morita.PointedBimodule A B () ()}
    {M : Morita.Bimodule B C} {N : Morita.Bimodule A C}
    (h : P.toPointedAlgebraHom ⋈ₘ M.zeroMark = N.zeroMark) :
    Nonempty (Morita.DerivedEquivalence (P.bimodule ⊚ M) N) := by
  rw [Morita.Bimodule.zeroMark, ← MarkedClass.comp_eq] at h
  exact ⟨(MarkedClass.eq_iff.mp h).some.map⟩

private lemma de_right {A B C : Morita.DGAlgebra} {G : Morita.AlgebraMorphism B A}
    {r : Morita.RightAdjoint G} {M : Morita.Bimodule B C} {N : Morita.Bimodule A C}
    (h : r.pointedBimodule.toPointedAlgebraHom ⋈ₘ M.zeroMark = N.zeroMark) :
    Nonempty (Morita.DerivedEquivalence (r.bimodule ⊚ M) N) := by
  have e : r.bimodule = r.pointedBimodule.bimodule := rfl
  rw [e]
  exact de_seq h

theorem localizedSlotMap [HasOreLocalization] (fr : Morita.FractionCalculus)
    (har : CompatibleFiltrations p) :
    ∃ t : LocalizedComparison F.annular s.record, Represents (f.chartComparison.compare .band)
      t.comparison := by
  obtain ⟨w, -, e⟩ := f.localizesComparison.filtration_exists fr har s .band (.representative _)
  refine ⟨⟨_, f.path, w, fun i n => ?_⟩, .representative _⟩
  exact de_right ((e i n).trans (f.back i n)).symm

end VertexComparison
end BigradedTrace

end

end OAI.Geometry.ExoticSphere
