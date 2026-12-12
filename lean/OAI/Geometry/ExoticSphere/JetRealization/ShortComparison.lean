import OAI.CategoryTheory.FilteredDG.FilteredExtension.Truncation
import OAI.CategoryTheory.GroupoidCoefficients.GradedWeightActions
import OAI.Geometry.ExoticSphere.Holonomy.MarkedLifts

/-!
Disk bounds and invertibility along unary maps specify the hypotheses for a first-order comparison.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

open scoped Classical
open Module

namespace JetRealization.DiskFiltration
open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Algebraic
open _root_.CategoryTheory OAI.CategoryTheory.DG

open OAI.CategoryTheory.GroupoidCoefficients AnnularWords Skein.EnhancedSewing MonoidalCategory

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

attribute [local instance] DGCat.relativeDK
open OAI.CategoryTheory.FilteredDG Holonomy

variable {P N : Type} [Group P] [Group N] {S : RepresentationTheory.Graded.DilationGroup P}
  {R : RepresentationTheory.Graded.DilationGroup N}

abbrev DiskIndex := AtlasContexts diskAtlas

abbrev slots := RepresentationTheory.Graded.SlotSystem.slots DiskIndex

variable (B : GroupSplitting .lifted S R)

abbrev source := coefficientDiagram B slots (.none _)

abbrev emptyLabels : FilteredExtension.UnaryPoints (source B) := fun _ _ => LabelledWord.empty

def InvertsUnary (Y : SplitDiagram DiskIndex DGCat) : Prop :=
  ∀ ⦃x y : DiskIndex⦄ ⦃f : x ⟶ y⦄ (a : Active f), arity x = 1 → arity y = 1 → WeakEq (Y.map a)

def HasJetComparison : Prop :=
  ∀ (Y : SplitDiagram DiskIndex DGCat) (w : DerivedHom (source B) Y), FilteredExtension.UnaryGap
    (emptyLabels B) w →
    Y.Segal → InvertsUnary Y → ∃ D : CoefficientModule S, D.NoDiagonalTwoInvariants ∧
      ∀ (g : WeightedDiagramData D slots), (g.filteredDiagram B).Segal →
        FilteredExtension.UnaryWidthOne (g.filteredDiagram B) →
        Nonempty (FilteredCat.ComparisonFactorization w (ho (g.includeBase B)))

def HasShortComparison : Prop :=
  ∀ (Y : SplitDiagram DiskIndex DGCat), InvertsUnary Y →
    ∀ (M : FilteredExtension.TruncatedModel DiskIndex) (f : FilteredExtension.WeightZeroIso
        (source B) M),
    FilteredExtension.FirstLayerBounds (emptyLabels B) Y f → ∃ D : CoefficientModule S,
      D.NoDiagonalTwoInvariants ∧
      ∀ (g : WeightedDiagramData D slots), (g.filteredDiagram B).Segal →
        FilteredExtension.UnaryWidthOne (g.filteredDiagram B) →
        Nonempty (FilteredExtension.SecondLift f (ho (g.includeBase B)))

theorem comparison_of_shortComparison (plain : FilteredExtension.FullyFaithfulSplits (source B))
    (seg : (source B).Segal)
    (l : HasShortComparison B) (c : FilteredExtension.HasComparisonExtension) :
      HasJetComparison B := by
  intro Y w good segY am
  obtain ⟨M, f, edge, ok⟩ := c _ _ _ _ _ plain seg segY good
  obtain ⟨D, clear, make⟩ := l Y am M f edge
  exact ⟨D, clear, fun g i j => ok (make g i j).some⟩

end JetRealization.DiskFiltration

end

end OAI.Geometry.ExoticSphere
