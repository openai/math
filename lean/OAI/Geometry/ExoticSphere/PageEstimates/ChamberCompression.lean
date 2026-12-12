import OAI.CategoryTheory.PointedTensorProduct
import OAI.Geometry.ExoticSphere.Pages.CornerData
import OAI.Geometry.Skein.EnhancedSewing.Excision
import OAI.Geometry.Skein.FramedFamily.RegularFamilies
import OAI.Geometry.Skein.SeamAction.BoundaryPieces

/-!
Diagonal splittings realize the paired boundary categories. Compression to a chamber preserves the
basepoint.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
namespace PageEstimates
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open OAI.CategoryTheory.BigradedDG.Morita.Pointed Pages Skein.EnhancedSewing

variable {h : Morita.PerfectHulls} {R : PhasedCategories}

/-- Latter fields of `CornerData`. -/
structure DiagonalSplitting (a : Page h R) where
  B : Morita.IndexedCategory a.LabelPair
  pair : Morita.QuasiFunctor a.envelopingCategory B id
  diag : Morita.PointedLeftModule B a.vacuumPair
  split : Nonempty (Morita.PointedEquivalence (a.restrictDiagonal B pair diag) (a.generatorCategory.op.identity.pointedAt a.empty))

variable {a : Page h R}

abbrev diagonalSplitting (b : a.CornerData) : DiagonalSplitting a :=
  ⟨b.corner, b.pair, b.diagonal, b.restrictDiagonal_equiv⟩

abbrev pairedCategory (b : DiagonalSplitting a) := atObject b.B a.vacuumPair

abbrev sourceCategory (a : Page h R) := atObject a.generatorCategory a.empty

abbrev sourceOpp (a : Page h R) := atObject a.generatorCategory.op a.empty

abbrev pairing (b : DiagonalSplitting a) :
    PointedFunctor ((sourceOpp a).tensor (sourceCategory a)) (pairedCategory b) :=
  b.pair.pointed a.vacuumPair

/-- Joint identification of pairing. -/
def RealizesPairing (b : DiagonalSplitting a) {W E Z : PointedCategory}
    (joint : PointedFunctor (W.tensor E) Z)
    (e : a.Label → E) : Prop :=
  ∃ (west : PointedFunctor (sourceOpp a) W) (east : PointedFunctor (sourceCategory a) E)
    (base : PointedFunctor (pairedCategory b) Z),
  west.IsMoritaEquivalence ∧ east.IsMoritaEquivalence ∧ (∀ i, east.Represents i (e i)) ∧
    base.FullyFaithful ∧
  (pairing b ≫ᵥ base = west.tensor east ≫ᵥ joint)

open Skein.SeamAction

variable {Y : Manifold.Collars.OrientedManifold 2} {P Q : BoundaryPiece Y}

abbrev westBoundary (R : PhasedCategories) (P : BoundaryPiece Y) :=
  atObject (R.emptyBoundaryCategory .lifted P.negChamber) emptyTangle

abbrev eastBoundary (R : PhasedCategories) (Q : BoundaryPiece Y) :=
  atObject (R.emptyBoundaryCategory .lifted Q.chamber) emptyTangle

abbrev spanCategory (R : PhasedCategories) (s : Cutting P Q) :=
  atObject (R.closedCategory .lifted s.whole) emptyTangle

abbrev pairingFunctor (R : PhasedCategories) (c : Gluing) (s : Cutting P Q) :
    PointedFunctor ((westBoundary R P).tensor (eastBoundary R Q)) (spanCategory R s) :=
  PointedFunctor.of _ _ (c.gluingFunctor R s.split (h := .lifted) 0) (c.glue_empty s.split .lifted)

end PageEstimates

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace PageEstimates
open OAI.CategoryTheory.BigradedDG.Morita.Pointed Pages Skein.EnhancedSewing Skein.TangleCategory
variable {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {R : PhasedCategories} (a : Page H R)

abbrev chamberCategory (R : PhasedCategories) (M : Manifold.Collars.CollaredPiece 2) :=
  atObject (R.emptyBoundaryCategory .lifted M) Skein.EnhancedSewing.emptyTangle

abbrev ambientCategory := chamberCategory R a.surface.cylinder

abbrev ambientCompletion := Completion.hull (ambientCategory a) a.hull

def toCompleted : PointedFunctor (sourceCategory a) (ambientCompletion a).tgt :=
  .of _ _ (a.category.underlying.inclusion a.generator)
    (congrArg a.hull.includeObj a.empty_eq_vacuum)

lemma toCompleted_morita (s : a.GeneratorLaws) : (toCompleted a).IsMoritaEquivalence := by
  constructor
  · rw [toCompleted, PointedFunctor.fullyFaithful_of]
    intro i j
    erw [funext (a.category.underlying.inclusion_apply a.generator)]
    exact Function.bijective_id
  intro x
  apply (s.generates.builtFrom x).bind
  rintro _ ⟨i, rfl⟩
  have u : (toCompleted a).Represents i (a.generator i) := PointedFunctor.represents_of ..
  exact (CategoryTheory.BigradedDG.Morita.BundledCategory.BuiltFrom.of (P := (toCompleted a).Range)
      ⟨_, u⟩).retract (s.simple_retract i).some

private lemma chamberCategory_lift (i : sourceCategory a) :
    ∃ x y, (ambientCompletion a).embed.Represents x y ∧ (toCompleted a).Represents i y :=
  ⟨a.tangle i, a.generator i, PointedFunctor.represents_pointedFunctor ..,
      PointedFunctor.represents_of ..⟩

def toAmbient : PointedFunctor (sourceCategory a) (ambientCategory a) :=
  (ambientCompletion a).morita.fullyFaithful.lift (toCompleted a) (chamberCategory_lift a)

lemma toAmbient_eq : toAmbient a ≫ᵥ (ambientCompletion a).embed = toCompleted a :=
  (ambientCompletion a).morita.fullyFaithful.lift_compose (toCompleted a) (chamberCategory_lift a)

lemma toAmbient_sends (i) : (toAmbient a).Represents i (a.tangle i) := by
  have p : (ambientCompletion a).embed.Represents (a.tangle i) (a.generator i) :=
    PointedFunctor.represents_pointedFunctor ..
  rw [← (ambientCompletion a).morita.fullyFaithful.represents_compose_iff p, toAmbient_eq]
  exact PointedFunctor.represents_of ..

lemma toAmbient_morita (s : a.GeneratorLaws) : (toAmbient a).IsMoritaEquivalence := by
  rw [← (ambientCompletion a).morita.compose_iff', toAmbient_eq]
  exact toCompleted_morita a s

open Skein.FramedFamily Skein Function

variable {M N : Manifold.Collars.CollaredPiece 2}
variable (p : Manifold.Collars.OrientedEmbedding M.inside N.inside)
  (q : Manifold.Collars.OrientedEmbedding N.inside M.inside)

abbrev chamberInclusion (R : PhasedCategories) {M N : Manifold.Collars.CollaredPiece 2}
    (p : Manifold.Collars.OrientedEmbedding M.inside N.inside) :
    chamberCategory R M → chamberCategory R N := (R.emptyBoundaryOps.one .lifted M N p).obj

lemma chamberInclusion_restrict (x : PhasedTangle (nil .lifted M)) :
    pullFrame _ p.f (chamberInclusion R p x).tangle.w = x.tangle.w := by
  have h := (R.emptyBoundaryOps.one .lifted M N p).underlying.inner x.tangle
  rw [show (R.emptyBoundaryOps.one .lifted M N p).underlying.s =
      p from (R.emptyBoundaryOps.unary_supported .lifted M N p).1] at h
  exact h

lemma chamberInclusion_comp (x : PhasedTangle (nil .lifted M)) :
    (chamberInclusion R p x).phase ∘ p.f = x.phase := by
  have h := (R.emptyBoundaryOps.one .lifted M N p).over x
  erw [show (R.emptyBoundaryOps.one .lifted M N p).underlying.s =
      p from (R.emptyBoundaryOps.unary_supported .lifted M N p).1] at h
  exact h

lemma chamberInclusion_inverse (h : q.f ∘ p.f = id) (x : PhasedTangle (nil .lifted M)) :
    chamberInclusion R q (chamberInclusion R p x) = x := by
  apply PhasedTangle.ext
  · funext z
    have e :=
      (LocalDiffeoAt.smoothAt (p.preservesOrientation.regular z)).pullFrame_comp
        (LocalDiffeoAt.smoothAt (q.preservesOrientation.regular (p.f z)))
      (chamberInclusion R q (chamberInclusion R p x)).tangle.w
    erw [h, pullFrame_id, chamberInclusion_restrict, chamberInclusion_restrict] at e
    exact e.symm
  · rw [← chamberInclusion_comp (R := R) p x, ← chamberInclusion_comp (R := R) q
        (chamberInclusion R p x), comp_assoc, h, comp_id]

abbrev changeChamber (R : PhasedCategories) {M N : Manifold.Collars.CollaredPiece 2}
    (p : Manifold.Collars.OrientedEmbedding M.inside N.inside) :
    PointedFunctor (chamberCategory R M) (chamberCategory R N) :=
  PointedFunctor.of _ _ (R.unaryPlacementAction .lifted M N p) (R.emptyBoundaryOps.unary_empty ..)

def CompressionFullyFaithful (R : PhasedCategories) : Prop :=
  ∀ {M N : Manifold.Collars.CollaredPiece 2} (p : Manifold.Collars.OrientedEmbedding M.inside
      N.inside),
    p.Compresses → (R.unaryPlacementAction .lifted M N p).FullyFaithful

lemma changeChamber_morita (r : CompressionFullyFaithful R) (e : p.f ∘ q.f = id) :
    (changeChamber R p).IsMoritaEquivalence := by
  constructor
  · rw [changeChamber, PointedFunctor.fullyFaithful_of]
    apply r
    exact ⟨fun _ => .refl _, rfl, contMDiff_snd, fun _ _ hx => hx,
      fun y _ => ⟨q.f y, congrFun e y⟩⟩
  · apply PointedFunctor.EssentiallySurjective.generates
    intro y
    rw [← chamberInclusion_inverse (R := R) q p e y]
    exact ⟨_, PointedFunctor.represents_of ..⟩

variable (f : Manifold.Collars.OrientedEmbedding a.surface.cylinder.inside M.inside)

abbrev toChamber : PointedFunctor (sourceCategory a) (chamberCategory R M) :=
  toAmbient a ≫ᵥ changeChamber R f

lemma toChamber_morita (s : a.GeneratorLaws) (r : CompressionFullyFaithful R)
    (g : Manifold.Collars.OrientedEmbedding M.inside a.surface.cylinder.inside)
      (e : f.f ∘ g.f = id) :
    (toChamber a f).IsMoritaEquivalence :=
  (toAmbient_morita a s).compose (changeChamber_morita f g r e)

lemma toChamber_sends (i) :
    (toChamber a f).Represents i (chamberInclusion R f (a.tangle i)) :=
  PointedFunctor.represents_compose (toAmbient_sends a i) (PointedFunctor.represents_of ..)

lemma toChamber_vac :
    chamberInclusion R f (a.tangle a.empty) = EnhancedSewing.emptyTangle :=
  a.empty_eq_vacuum.symm ▸ R.emptyBoundaryOps.unary_empty .lifted _ _ f

end PageEstimates

end

end OAI.Geometry.ExoticSphere
