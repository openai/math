import OAI.CategoryTheory.BigradedDG.GradedSupport
import OAI.CategoryTheory.BigradedDG.LocalizedCorner
import OAI.CategoryTheory.BigradedDG.OrthogonalBlocks
import OAI.Geometry.ExoticSphere.Western.BalancedCap

/-!
Restriction to the localized corner gives the zero-width test for the western cofiber.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Western.ZeroWidth
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open OAI.CategoryTheory.BigradedDG.ReflectedSupport

open Decomposition Skein.EnhancedSewing AnnularWords Incidence Sweep Charge.Collar _root_.OAI.Geometry.ExoticSphere.Western.Cap
variable {r : HeightSplitting} {p : SeamDecomposition r} {o : WestComplement p}
variable {M : Models} {R : PhasedCategories} {h : Morita.PerfectHulls}
variable {rail : CylinderOps} {pin : Morita.DegreeZeroClass (vacuumEnd M R) ()}
variable {F : CollarData h rail pin p} {w : Slot → TorusCollar M r.positiveBoundary}

variable (d : Morita.RightAdjoints) (N : OmissionDiagram F o w)

abbrev HullObj := (N.omitted.full.toPerfect h).obj

variable (L : BoundedTest N)
set_option genInjectivity false

structure SupportComparison where
  testModule : Morita.RightModule N.omitted.category.underlying
  support_eq z : degreeSupport d N L (underlyingWire rail N.restrictedSlots z) =
    rightSupport testModule (HullObj N z)
  vacuum_support : rightSupport testModule N.omitted.unit = rightSupport L.rightModule ()
  orthogonal_support {x} : N.omitted.category.Orthogonal x N.omitted.unit → rightSupport testModule x = ∅

variable {d N L}

lemma SupportComparison.vacuum_nonnegative (U : SupportComparison d N L) :
    Morita.HasDeltaLowerBound (rightSupport U.testModule N.omitted.unit) 0 := by
  rw [U.vacuum_support]
  exact Morita.support_lowerBound_iff.mpr (L.nonnegative () ())

lemma SupportComparison.bounded_above (U : SupportComparison d N L)
    (t : Morita.BoundedTestCriterion) {T : TorusLines F.annular} (vertexBlockHyp : ∀ i, (F.v i).BlockLaws T)
    (cost : N.omitted.OrthogonalBlocks T)
    (x) : Morita.BoundedAbove (rightSupport U.testModule x) := by
  refine rightSupport.roof_gen U.testModule t (N.omitted.dense _ _ (fun i => (vertexBlockHyp i).generates)) ?_
    x
  intro c
  let a (i : includedSeams) : (F.v i).category :=
    Sum.elim ((F.v i).block T) Subtype.val (c i)
  change Morita.BoundedAbove (rightSupport U.testModule (N.omitted.tuple a))
  by_cases h : ∃ i : includedSeams, (F.v i).OrthogonalComplement T (a i)
  · obtain ⟨i, p⟩ := h
    rw [U.orthogonal_support (cost.tupleDegree a i p)]
    exact roof_empty
  have eq (i) : ∃ g, a i = (F.v i).block T g := by
    cases e : c i with
    | inl g => exact ⟨g, by simp [a,e]⟩
    | inr z => exact (h ⟨i, by simpa [a,e] using z.2⟩).elim
  choose g eq using eq
  rw [funext eq]
  rcases cost.blockDegree g with d | v
  · rw [U.orthogonal_support d]; exact roof_empty
  · apply rightSupport.boundedAbove_of_generated U.testModule v
    rintro _ _ ⟨rfl, _⟩
    rw [U.vacuum_support]
    exact L.boundedAbove

end Western.ZeroWidth

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

namespace Western.ZeroWidth
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open OAI.CategoryTheory.BigradedDG.ReflectedSupport

open Decomposition Skein.EnhancedSewing AnnularWords Incidence Sweep Charge.Collar _root_.OAI.Geometry.ExoticSphere.Western.Cap
variable {r : HeightSplitting} {p : SeamDecomposition r} {o : WestComplement p}
variable {M : Models} {R : PhasedCategories} {h : Morita.PerfectHulls}
variable {rail : CylinderOps} {pin : Morita.DegreeZeroClass (vacuumEnd M R) ()}
variable {F : CollarData h rail pin p} {w : Slot → TorusCollar M r.positiveBoundary}

variable (d : Morita.RightAdjoints) (N : OmissionDiagram F o w)

variable (L : BoundedTest N)

/-- The module reading through the localized vacuum summand. Apply L to the localized Hom to the
empty tuple. -/
abbrev testModule : Morita.RightModule N.omitted.category.underlying :=
  (L.rightModule ⊚ (Morita.endInclusion N.omitted.full.target
        (emptyThinWire R rail N.restrictedSlots)).bimodule) ⊚
    (N.omitted.full.perfectHull h).inclusion.bimodule

lemma test_support_vacuum :
    rightSupport (testModule N L) N.omitted.unit = rightSupport L.rightModule () :=
  (sigR_t (N.omitted.full.perfectHull h).fullyFaithful _ _).trans
    (sigR_t (fullyFaithful_core _ _) L.rightModule ())

variable {I : Type} {A B : Morita.IndexedCategory I} {F₀ : Morita.QuasiFunctor A B id}

/-- Corner base change for left extensions of the identity kernel. -/
abbrev Corner (r : Morita.RightAdjoint F₀) {i} (t : Morita.RightAdjoint (F₀.endAt i)) :=
  Morita.DerivedEquivalence (t.bimodule ⊚ (Morita.endInclusion A i).bimodule)
    ((Morita.endInclusion B i).bimodule ⊚ r.bimodule)

lemma Corner.read {r : Morita.RightAdjoint F₀} {i} {t : Morita.RightAdjoint (F₀.endAt i)}
    (c : Corner r t) (L : Morita.RightModule (B.endAlgebra i)) (j) :
    rightSupport (L ⊚ t.bimodule ⊚ (Morita.endInclusion A i).bimodule) j =
      rightSupport (L ⊚ (Morita.endInclusion B i).bimodule) j :=
  (sigR_de (c.prepend L) _).trans <|
    (sigR_assoc ..).trans (rightSupport_comp r _ j)

lemma test_support_eq
    (c : Corner (d.chooseAdjoint N.omitted.full.map) (d.chooseAdjoint N.omitted.localization))
    (z) :
    degreeSupport d N L (underlyingWire rail N.restrictedSlots z) = rightSupport (testModule N L)
      (HullObj N z) :=

  (Corner.read c L.rightModule z).trans (sigR_t (N.omitted.full.perfectHull h).fullyFaithful _ z).symm

end Western.ZeroWidth

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

namespace Western.ZeroWidth
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open OAI.CategoryTheory.BigradedDG.ReflectedSupport

open Decomposition Skein.EnhancedSewing AnnularWords Incidence Sweep Charge.Collar _root_.OAI.Geometry.ExoticSphere.Western.Cap
variable {r : HeightSplitting} {p : SeamDecomposition r} {o : WestComplement p}
variable {M : Models} {R : PhasedCategories} {h : Morita.PerfectHulls}
variable {rail : CylinderOps} {pin : Morita.DegreeZeroClass (vacuumEnd M R) ()}
variable {F : CollarData h rail pin p} {w : Slot → TorusCollar M r.positiveBoundary}

variable (d : Morita.RightAdjoints) (N : OmissionDiagram F o w)

open Function

lemma test_support_empty {J : Type} {B : Morita.IndexedCategory J} {A : Morita.DGAlgebra}
    {f : Unit → J}
    (g : Morita.QuasiFunctor A B f) (L : Morita.RightModule A) {x : J}
    (a : B.bundled.Orthogonal x (f ())) : rightSupport (L ⊚ g.bimodule) x = ∅ := by
  apply sp_empty
  apply Morita.Bimodule.comp_zero_col
  rintro ⟨⟩
  constructor
  intro u v
  obtain ⟨i, rfl⟩ := (g.universal () x).2 u
  obtain ⟨j, rfl⟩ := (g.universal () x).2 v
  rw [a.1.elim i j]

lemma test_support_orthogonal (L : BoundedTest N)
    {x} (a : N.omitted.category.Orthogonal x N.omitted.unit) :
    rightSupport (testModule N L) x = ∅ :=
  (sigR_assoc ..).symm.trans <|
    test_support_empty ((Morita.endInclusion _ (emptyThinWire R rail N.restrictedSlots)).compose
        (N.omitted.full.perfectHull h).inclusion) L.rightModule a

section
variable {I J : Type} {A B : Morita.IndexedCategory I} {F₀ : Morita.QuasiFunctor A B id}

private def restrictionComparison (u : J → I) (r : Morita.RightAdjoint F₀)
    (t : Morita.RightAdjoint (F₀.part u))
    {s : Set (Morita.EndFamily A)} (h : Morita.IsLocalization s F₀) :
    Morita.DerivedEquivalence (t.bimodule ⊚ LocalizedCorner.restrict u A.diagonal)
      (LocalizedCorner.restrict u (r.bimodule ⊚ A.diagonal)) :=
  (LocalizedCorner.comparison u r t A.diagonal).upgrade (LocalizedCorner.comparison_bij u r t h
      A.diagonal)

private def cornerInclusion (A : Morita.IndexedCategory I) (i : I) :
    Morita.DerivedEquivalence (Morita.endInclusion A i).bimodule (LocalizedCorner.restrict
        (fun _ : Unit => i) A.diagonal) :=
  ((A.diagonal.asRestriction (A.inclusionFunctor _)).trans
      (Morita.endInclusion A i).bimodule.rightUnit).symm

private def cornerReduction (r : Morita.RightAdjoint F₀) (i : I) :
    Morita.DerivedEquivalence (LocalizedCorner.restrict (fun _ : Unit => i)
        (r.bimodule ⊚ A.diagonal)) ((Morita.endInclusion B i).bimodule ⊚ r.bimodule) :=
  ((r.bimodule ⊚ A.diagonal).asRestriction (B.inclusionFunctor _)).trans
    (r.bimodule.rightUnit.prepend (Morita.endInclusion B i).bimodule)

end

def localizedCorner {I : Type} {A B : Morita.IndexedCategory I} {F₀ : Morita.QuasiFunctor A B id}
    {s : Set (Morita.EndFamily A)}
    (h : Morita.IsLocalization s F₀) (r : Morita.RightAdjoint F₀) {i}
      (t : Morita.RightAdjoint (F₀.endAt i)) :
    Corner r t :=
  (((cornerInclusion A i).prepend t.bimodule).trans
    (restrictionComparison (fun _ => i) r t h)).trans (cornerReduction r i)

def supportComparison (L : BoundedTest N) : SupportComparison d N L where
  testModule := testModule N L
  vacuum_support := test_support_vacuum N L
  orthogonal_support := test_support_orthogonal N L
  support_eq := test_support_eq d N L (ZeroWidth.localizedCorner N.omitted.full.isLocalization _ _)

lemma zero_width_bound (t : Morita.BoundedTestCriterion)
    {T : TorusLines F.annular} (vertexBlockHyp : ∀ i, (F.v i).BlockLaws T) (works : N.respectsDegrees T) :
    BoundedAtVacuum d N := by
  intro L z
  rw [(supportComparison d N L).support_eq]
  exact (supportComparison d N L).bounded_above t vertexBlockHyp works.2 _

end Western.ZeroWidth

end

end OAI.Geometry.ExoticSphere
