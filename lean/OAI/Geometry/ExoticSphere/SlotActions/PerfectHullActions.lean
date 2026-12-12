import OAI.Geometry.ExoticSphere.SlotActions.GeometricActions
import OAI.Geometry.Skein.PerfectActionComparison

/-!
Actions on the perfect hull extend the geometric actions and commute with the fraction maps.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

namespace SlotActions
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  OAI.CategoryTheory.BigradedDG.Morita.BundledCategory
open Decomposition Skein.EnhancedSewing Charge.Collar Incidence Manifold.TorusGluing Manifold.Gluing

set_option genInjectivity false
attribute [local irreducible] Morita.QuasiFunctor.mapCohomology Morita.QuasiFunctor.compose
  Morita.QuasiFunctor.tensor Morita.toQuasiFunctor Morita.IndexedCategory.identity

/-- Fractions for a change of center-valued system. -/
structure FractionCriterion {D : Type} {S T : Morita.BundledCategory}
    (G : Set (Morita.PolynomialRing D))
    (a : Morita.PolynomialRing D →ₐ[ℂ] S.Center) (b : Morita.PolynomialRing D →ₐ[ℂ] T.Center)
    (i : S ⥤ₕ T) : Prop where
  agree (p x) : i.mapCohomology ((a p).cls x) = (b p).cls (i.obj x)
  unit {p} : p ∈ G → IsUnit (b p)
  homFractions (x y) : Morita.FractionCriterion G
    (fun p h => (a p).cls y ⋄ h)
    (fun p h => (b p).cls (i.obj y) ⋄ h)
    (fun h : S.cohomology x y => i.mapCohomology h)
  dense (t : T) : ∃ x, Nonempty (T.Retract t (i.obj x))

abbrev SlotSystem.full (p : SlotSystem) (H : Morita.PerfectHulls) := p.toSlotCategories.bulk H

abbrev SlotSystem.includePerfect (p : SlotSystem) (H : Morita.PerfectHulls) :=
  p.toSlotCategories.includeHull H

structure HullCompatibility {H : Morita.PerfectHulls} (p : SlotSystem)
    (E : SlotOperations (p.full H)) where
  perfectHullB : CompatibleActions E
  includeHullPreservesActions : PreservesActions p.toSlotOperations E (p.includePerfect H)

variable {H : Morita.PerfectHulls} {p q : SlotSystem} {E : SlotOperations (p.full H)}

namespace HullCompatibility
variable (c : HullCompatibility p E)

abbrev perfectHull : SlotSystem where
  toSlotCategories := p.full H
  toSlotOperations := E
  toCompatibleActions := c.perfectHullB
  t := (p.includePerfect H).slots.mapEnd p.slotUnit p.t
  turn_t := lift_t c.includeHullPreservesActions

abbrev includeHullPreservesMark : PreservesMark p c.perfectHull (p.includePerfect H) :=
  ⟨c.includeHullPreservesActions, Morita.IsConjugate.refl _⟩

abbrev includeHull : ActionMap p.toSlotCategories c.perfectHull.toSlotCategories :=
  p.includePerfect H

lemma ff : c.includeHull.slots.underlying.FullyFaithful := (H.hull _).fullyFaithful

lemma ffV (i) : (c.includeHull.vertices i).underlying.FullyFaithful := (H.hull _).fullyFaithful

abbrev inducedEndMap : p.gradedTensor.UnitEnd →ₐ[ℂ] c.perfectHull.gradedTensor.UnitEnd :=
  (p.includePerfect H).slots.mapEnd p.slotUnit

abbrev preservesMark {E' : SlotOperations (q.full H)} (d : HullCompatibility q E')
    {j : ActionMap p.toSlotCategories q.toSlotCategories}
    (k : PreservesMark p q j) (e : PreservesActions E E' (j.bulk H)) :
    PreservesMark c.perfectHull d.perfectHull (j.bulk H) :=
  ⟨e, by
    have w := (j.bulkIncludeHull H).slots.conjugateMaps p.t.cls
    change Morita.IsConjugate ((QuasiFunctor.after _ _).mapCohomology _)
      ((QuasiFunctor.after _ _).mapCohomology _) at w
    rw [QuasiFunctor.after_h, QuasiFunctor.after_h] at w
    exact w.trans (Morita.IsConjugate.map k.t (q.includePerfect H).slots)⟩

end HullCompatibility

structure PerfectLocalization (a : ActionLocalization H p)
    (E : SlotOperations (p.full H)) extends HullCompatibility p E where
  localizeHullPreservesActions : PreservesActions E a.localizedHullE a.localizeHull
  localizeHull_slot : FractionCriterion NonzeroPolynomials toHullCompatibility.perfectHull.slot a.localizedHull.slot a.localizeHull.slots
  localizeHull_vertex (i) : FractionCriterion (seamDenominators i) (toHullCompatibility.perfectHull.vertex i) (a.localizedHull.vertex i) (a.localizeHull.vertices i)

namespace HullCompatibility
variable (c : HullCompatibility p E) (a : LocalizedActions H p)

lemma localizeHull_localizedUnitEnd (z) :
    c.perfectHull.gradedTensor.MapsUnitEnd a.localizedHull.gradedTensor a.localizeHull.slots
      (c.inducedEndMap z) (a.localizedUnitEnd z) := by
  have w := a.localizedInclusion.slots.conjugateMaps z.cls
  change Morita.IsConjugate ((QuasiFunctor.after _ _).mapCohomology _)
    ((QuasiFunctor.after _ _).mapCohomology _) at w
  rw [QuasiFunctor.after_h, QuasiFunctor.after_h] at w
  exact w

abbrev localizationPreservesMark (e : PreservesActions E a.localizedHullE a.localizeHull) :
    PreservesMark c.perfectHull a.localizedHull a.localizeHull :=
  ⟨e, c.localizeHull_localizedUnitEnd a p.t⟩

end HullCompatibility

abbrev PerfectLocalization.localizeHullPreservesMark {a : ActionLocalization H p}
    (w : PerfectLocalization a E) :
    PreservesMark w.perfectHull a.localizedHull a.localizeHull :=
  w.toHullCompatibility.localizationPreservesMark a.toLocalizedActions
    w.localizeHullPreservesActions

end SlotActions

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace SlotActions
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  OAI.CategoryTheory.BigradedDG.Morita.BundledCategory
open Decomposition Skein.EnhancedSewing Charge.Collar Incidence Manifold.TorusGluing Manifold.Gluing

set_option genInjectivity false
attribute [local irreducible] Morita.QuasiFunctor.mapCohomology Morita.QuasiFunctor.compose
  Morita.QuasiFunctor.tensor Morita.toQuasiFunctor Morita.IndexedCategory.identity

variable {r : HeightSplitting} {H : Morita.PerfectHulls} {R : PhasedCategories}
  {F : Skein.TangleOperad.PerfectAction H R}
variable {M : AnnularWords.Models} {P : SeamDecomposition r}

abbrev PlacementData.packedE (m : PlacementData M P) (K : F.action.OperadLaws) (b : CylinderOps)
    (h : PhaseMode) :
    SlotOperations ((geometricCategories R M P h).bulk H) where
  tensor := K.inducedFunctorTwo (AnnularWords.stackingOperation b M.torus h)
  leg d := K.inducedFunctorTwo (m.lay R h d)
  turn l := K.inducedFunctorOne (R.emptyBoundaryOps.one h _ _ (m.turn l))

section
variable (M P)

abbrev rawForgetPhase (d : PhaseErasure R) : ForgetPhase R M P where
  slots := d.erase (nil _ M.torus.cylinder)
  vertices i := d.erase (nil _ (negativePortPiece P i))

abbrev perfectHullForgetPhase (F : Skein.TangleOperad.PerfectAction H R) :
    ActionMap ((geometricCategories R M P .lifted).bulk H)
      ((geometricCategories R M P .bare).bulk H) where
  slots := F.action.forgetPhase (Skein.TangleOperad.Color.ofBoundary (nil _ M.torus.cylinder))
  vertices i := F.action.forgetPhase (Skein.TangleOperad.Color.ofBoundary (nil _ (negativePortPiece P i)))

lemma perfectHullForgetPhase_eq {d : PhaseErasure R} (h : F.ExtendsPhaseErasure d) :
    perfectHullForgetPhase M P F = (rawForgetPhase M P d).bulk H := by
  unfold perfectHullForgetPhase ActionMap.bulk
  congr 1
  · exact h _
  · funext i
    exact h _

end

variable {m : PlacementData M P} {b : CylinderOps} {h : PhaseMode}

abbrev GeometricActions.PerfectComparison (a : GeometricActions H R b m h)
    (K : F.action.OperadLaws) :=
  PerfectLocalization a.actionLocalization (m.packedE K b h)

variable {pin : Morita.DegreeZeroClass (AnnularWords.vacuumEnd M R) ()} {d : PhaseErasure R}

structure ActionComparison (s : PhasedActions H b pin m (rawForgetPhase M P d))
    (K : F.action.OperadLaws) where
  side (h : PhaseMode) : (s.side h).PerfectComparison K
  clear : F.ExtendsPhaseErasure d
  perfectHullPreservesActions : PreservesActions (m.packedE K b .lifted) (m.packedE K b .bare) ((rawForgetPhase M P d).bulk H)

namespace ActionComparison
variable {s : PhasedActions H b pin m (rawForgetPhase M P d)} {K : F.action.OperadLaws}
variable (x : ActionComparison s K)

abbrev lit := x.side .lifted

abbrev bare := x.side .bare

def perfectHullPreservesMark :
    PreservesMark x.lit.perfectHull x.bare.perfectHull (perfectHullForgetPhase M P F) :=
  (perfectHullForgetPhase_eq _ _ x.clear).symm ▸
    x.lit.toHullCompatibility.preservesMark x.bare.toHullCompatibility
      s.localizationMap.rawPreservesMark x.perfectHullPreservesActions

def localizeHullNaturalIso (x : ActionComparison s K) :
    (s.localizationMap.localizedHull.after s.lit.actionLocalization.localizeHull).NaturalIso
      (s.bare.actionLocalization.localizeHull.after (perfectHullForgetPhase M P F)) :=
  (perfectHullForgetPhase_eq _ _ x.clear).symm ▸ s.localizationMap.localizeHullNaturalIso

end ActionComparison

end SlotActions

end

end OAI.Geometry.ExoticSphere
