import OAI.Geometry.ExoticSphere.CoveredActionSquares
import OAI.Geometry.ExoticSphere.SlotActions.CentralLocalization

/-!
A comparison on covered generators lifts the elementary slot and vertex actions.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000
set_option genInjectivity false

namespace SlotAction.CoveredGenerators
open OAI.CategoryTheory.DG _root_.CategoryTheory SlotActions Decomposition Skein.EnhancedSewing
  Charge.Collar

attribute [local irreducible] CategoryTheory.BigradedDG.Cochain.coh

variable {X Y : UnderlyingDiagram} {H : CategoryTheory.BigradedDG.Morita.PerfectHulls}

def Compatible.localizedComparison {p : SlotSystem} {E : SlotOperations (p.full H)}
    {s : CoveredGenerators X p.toSlotCategories}
    (h : s.Compatible p.toSlotOperations) (B : CategoryTheory.BigradedDG.Morita.FractionCalculus)
    (r : Intertwines p.toSlotOperations E (p.includePerfect H))
    (a : ActionLocalization H p) : PerfectLocalization a E :=
  let l := h.postcompose (s.along_full H) r
  let c : HullCompatibility p E := ⟨l.seamActions, r.intertwines⟩
  c.perfectLocalization B a ((s.along_wear B a.toLocalizedOperations).intertwines l
      (h.ambientComparison B _)).intertwines

variable {r : HeightSplitting} {P : SeamDecomposition r} {R : PhasedCategories}
variable {b : CylinderOps} {M : AnnularWords.Models} {m : PlacementData M P}
variable {F : Skein.TangleOperad.PerfectAction H R} {K : F.action.OperadLaws}

lemma localizable (c : F.Comparison K) (h : PhaseMode) :
    Intertwines (m.slotOperations R b h) (m.packedE K b h)
      ((geometricCategories R M P h).includeHull H) where
  vac := .refl ..
  vacV _ := .refl ..
  stack := UnmarkedDG.eq_iff_bimoduleIso.mpr ⟨(c.binaryAlongHull (AnnularWords.stackingOperation b M.torus h)).symm⟩
  placement d := UnmarkedDG.eq_iff_bimoduleIso.mpr ⟨(c.binaryAlongHull (m.lay R h d)).symm⟩
  turn t := UnmarkedDG.eq_iff_bimoduleIso.mpr ⟨(c.unaryAlongHull (R.emptyBoundaryOps.one h _ _ (m.turn t))).symm⟩

def Compatible.trim {h : PhaseMode} {s : CoveredGenerators X (geometricCategories R M P h)}
    (l : s.Compatible (m.slotOperations R b h)) (B :
        CategoryTheory.BigradedDG.Morita.FractionCalculus) (c : F.Comparison K)
    (a : GeometricActions H R b m h) :
    a.PerfectComparison K :=
  l.localizedComparison B (localizable c _) a.actionLocalization

def Along.liftsAction {s : CoveredGenerators X (geometricCategories R M P .lifted)}
    {t : CoveredGenerators Y (geometricCategories R M P .bare)}
    {d : PhaseErasure R} {α : X ⟶ Y} {pin : CategoryTheory.BigradedDG.Morita.DegreeZeroClass
        (AnnularWords.vacuumEnd M R) ()}
    (g : s.Along t α (rawForgetPhase M P d))
    (l : s.Compatible (m.slotOperations R b .lifted)) (k : t.Compatible
        (m.slotOperations R b .bare))
    (B : CategoryTheory.BigradedDG.Morita.FractionCalculus) (c : F.Comparison K)
      (clear : F.ExtendsPhaseErasure d)
    (a : PhasedActions H b pin m (rawForgetPhase M P d)) :
    ActionComparison a K where
  side
    | .lifted => l.trim B c a.lit
    | .bare => k.trim B c a.bare
  clear := clear
  perfectHullPreservesActions := ((g.full H).intertwines
    (l.postcompose (s.along_full H) (localizable c _))
    (k.postcompose (t.along_full H) (localizable c _))).intertwines

end SlotAction.CoveredGenerators

end

end OAI.Geometry.ExoticSphere
