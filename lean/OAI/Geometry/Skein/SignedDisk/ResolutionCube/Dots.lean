import OAI.Geometry.Skein.SignedDisk.ResolutionCube.SideFunctor
import OAI.Geometry.Skein.SignedDisk.WebSector.DotSites
import OAI.Geometry.Skein.WeightedTangle.PortAction.DotSeparation

/-!
Dot maps on generators are compatible with juxtaposition.
-/

namespace OAI.Geometry.Skein.SignedDisk.ResolutionCube

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG SignedDisk
  OAI.CategoryTheory.TwistedComplex
open WebSector WebSector.MinDegree
open WeightedTangle.PortAction.DotEvaluation

lemma juxtaposition_fullyFaithful {T : TangleCategory.TangleOperations}
    (J : SignedDisk.Juxtaposition T) (e : OrderedPair) (a b c d : OrderedConfig) :
    (Morita.toQuasiFunctor ((Composition.beside (J := J) e a b c d).functor
          webSectors.zero.toSector)).FullyFaithful := by
  rw [reduced_juxtaposition_eq_sideFunctor]
  exact (Morita.toQuasiFunctor_fullyFaithful_iff _).mpr (fun _ _ =>
    Morita.bijective_quasi _ (Full.together _ _ _ _))

namespace Low

variable {a b : BoundaryDegree} {x : Web a b}

lemma nz (i : DotSite x) : i.dot ≠ 0 := by
  intro h
  let v := positive x
  have p := i.dot_entry v v
  rw [ite_eq_left rfl, h, Matrix.zero_apply] at p

  revert p
  cases i.read v <;> norm_num [Lee.sign]

lemma bit (t) (hx : CircleFree x) (i : DotSite x) :
    HasNonzeroDot ((WebComplexes t a b).homComplex (webObject t x) (webObject t x)) := by
  constructor
  · intro d n f gd
    by_contra e
    exact n (Low.degree_bound gd e).1
  refine ⟨Low.toHomology (matrixClass t i.inDegree), gr_iff.mpr (matrixClass_gr i.inDegree),
    (map_ne_zero_iff _ Low.toHomology.injective).mpr ?_⟩
  exact survives t _ (nz i) (by
    intro _
    change (2 : ℤ) < leastWebDegree x x + 4
    rw [self hx]
    decide)

def footSite (h : 0 < a.size) : DotSite x where
  read s := (WebSector.leftBoundary s)[0]'(by rwa [leftBoundary_length])
  colorMap f s := by
    simp [leftBoundary_colorMap]

end Low

theorem dot_and_juxtaposition : DotSeparation webSectors.zero.toSector where
  hasNonzeroDot :=
    let r := ScaledFrame.unitScale.centralSites.boundaryList
    Low.bit .special (through_circleFree (boundaryDegree r)) (Low.footSite (show 0 < 1 from by decide))
  ff := juxtaposition_fullyFaithful

end

end OAI.Geometry.Skein.SignedDisk.ResolutionCube
