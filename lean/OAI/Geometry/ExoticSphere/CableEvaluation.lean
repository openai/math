import OAI.Geometry.ExoticSphere.Charge.SewingData
import OAI.Geometry.ExoticSphere.Pages.CornerData

/-!
The cable calculation compares coefficient maps at two successive cuts of the exterior.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

namespace CableEvaluation
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open Pages AnnularWords Skein.EnhancedSewing Decomposition Incidence Charge.Collar

variable {h : Morita.PerfectHulls} {R : PhasedCategories} {a : Page h R} {b : a.CornerData}
variable {r : HeightSplitting} {P : SeamDecomposition r} {m : Models} {rail : CylinderOps}
variable {pin : Morita.DegreeZeroClass (vacuumEnd m R) ()} {F : CollarData h rail pin P}
  {c : CableCoefficient F}

set_option genInjectivity false
attribute [local irreducible] Morita.tensorFamily Morita.QuasiFunctor.compose Morita.tensorMapFamily
  PhasedCategories.post

def cableMatches := Morita.NonvanishingPolynomials (matchCap ∘ cableMatch)

abbrev TwoSlotAlgebra (m : Models) (R : PhasedCategories) :=
  Morita.tensorPower (vacuumEnd m R) (Fin 2)

abbrev CablePortAlgebra (P : SeamDecomposition r) (R : PhasedCategories) :=
  R.vacuumEnd .lifted (negativePortPiece P 7)

structure CableEmbedding (b : a.CornerData) (m : Models) (P : SeamDecomposition r) where
  domain : Manifold.Collars.CollaredPiece 2
  inclusion : Manifold.Collars.OrientedEmbedding domain.inside (negativePortPiece P 7).inside
  embeddingFunctor : b.corner.bundled ⥤ₕ (R.emptyBoundaryCategory .lifted domain).bundled
  map_vacuum : embeddingFunctor.obj a.vacuumPair = emptyTangle
  rightAdjoint : Morita.RightAdjoint embeddingFunctor.underlying
  free : Morita.QuasiFunctor (TwoSlotAlgebra m R) (R.emptyBoundaryCategory .lifted domain) (fun _ => embeddingFunctor.obj a.vacuumPair)

namespace CableEmbedding
variable (p : CableEmbedding b m P)

def fill : Morita.AlgebraMorphism (TwoSlotAlgebra m R) (CablePortAlgebra P R) :=
  let toOutside : Morita.AlgebraMorphism (TwoSlotAlgebra m R) (R.vacuumEnd .lifted p.domain) :=
    p.free.sub id _ id fun _ => p.map_vacuum
  toOutside.compose (R.post _ _ _ p.inclusion)

def exteriorModule : Morita.PointedBimodule (TwoSlotAlgebra m R) b.corner () a.vacuumPair :=
  (p.free.pointedAt ()).comp (p.rightAdjoint.atPt a.vacuumPair)

abbrev eval := p.fill.pointedBimodule.left

abbrev DiagonalComparison := Morita.PointedEquivalence (p.exteriorModule.comp b.diagonal) p.eval

end CableEmbedding

abbrev CableLocalization (F : CollarData h rail pin P) :=
  Morita.TensorPowerLocalization F.annular.parameter cableMatches

-- F parameter not determined by market type.
def factorMap (F : CollarData h rail pin P) (M : CableLocalization F) :
    Morita.AlgebraMorphism (TwoSlotAlgebra m R) M.target :=
  (Morita.tensorPowerMap _ (F.annular.slot.endMap emptyTangle)).compose M.map

attribute [local irreducible] factorMap CableEmbedding.fill CableEmbedding.exteriorModule

structure CoefficientFactorization (p : CableEmbedding b m P) (c : CableCoefficient F) where
  localization : CableLocalization F
  rightAdjoint : Morita.RightAdjoint (factorMap F localization)
  via : Nonempty (Morita.PointedEquivalence (localization.map.pointedBimodule.comp (rightAdjoint.pointedBimodule.comp p.eval)) c.coeff)

variable {p : CableEmbedding b m P}
namespace CoefficientFactorization
variable (u : CoefficientFactorization p c)

def moduleLift : u.localization.ModuleLift c.coeff := ⟨_, u.via⟩

def liftedExterior : Morita.PointedBimodule u.localization.target b.corner () a.vacuumPair :=
  u.rightAdjoint.pointedBimodule.comp p.exteriorModule

def boundOfNonnegative (bill : p.DiagonalComparison) (price : b.diagonal.CofiberBound 0)
    (hBounds : Morita.NonnegativeBounds u.liftedExterior) : Morita.LocalizedCofiberBound
      F.annular.parameter cableMatches c.coeff :=
  ⟨u.localization, u.moduleLift,
    (hBounds.cofiberBound.comp_of_relativeBound hBounds.relativeBound price).equiv
      ((Morita.PointedZigzag.associator u.rightAdjoint.pointedBimodule p.exteriorModule b.diagonal).symm.trans (bill.prepend _))⟩

end CoefficientFactorization

end CableEvaluation

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

namespace CableEvaluation
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open Pages AnnularWords Skein.EnhancedSewing Decomposition Incidence Charge.Collar

variable {h : Morita.PerfectHulls} {R : PhasedCategories} {a : Page h R} {b : a.CornerData}
variable {r : HeightSplitting} {P : SeamDecomposition r} {m : Models} {rail : CylinderOps}
variable {pin : Morita.DegreeZeroClass (vacuumEnd m R) ()} {F : CollarData h rail pin P}
  {c : CableCoefficient F}

set_option genInjectivity false
attribute [local irreducible] Morita.tensorFamily Morita.QuasiFunctor.compose Morita.tensorMapFamily
  PhasedCategories.post

abbrev simpleCategory (b : a.CornerData) := b.source.underlying.restrict b.simple

attribute [local irreducible] CableEmbedding.exteriorModule

/-- Second cut of outside, tested on X. -/
structure EvaluationFactorization (p : CableEmbedding b m P) (rr : CylinderOps) where
  unitIndex : b.Label
  unit : b.source.Isomorphic (b.simple unitIndex) b.unit
  unitModule : Morita.PointedBimodule (TwoSlotAlgebra m R) (simpleCategory b) () unitIndex
  body : Morita.PointedBimodule (simpleCategory b) a.envelopingCategory unitIndex a.vacuumPair
  stack (i x) : ∃ d e, ∃ u :
    Morita.CohomologyMap (body.bimodule.c i x)
      (a.category.homComplex (a.stack rr d e) (b.functor.obj (b.simple i))),
    Function.Bijective u
  body_nonzero : body.point ≠ 0
  along : Morita.RightAdjoint b.pair
  transparent : along.TestBijective
  exterior_eq : Nonempty (Morita.PointedEquivalence (p.exteriorModule.comp (along.atPt a.vacuumPair)) (unitModule.comp body))

namespace EvaluationFactorization
variable {p : CableEmbedding b m P}

lemma body_nonnegative (ridge : Morita.BundledCategory.HasShiftSupport)
    (bar : Morita.BarBoundOverLines)
    (base : a.GeneratorLaws) (ln : a.category.PositiveGenerators a.simple) (h : a.StackLaws rail)
      (t : EvaluationFactorization p rail) :
    Morita.NonnegativeBounds t.body := by
  refine bar _ b.positiveSimples ?_ t.body_nonzero
  intro i x
  obtain ⟨d, e, u, bij⟩ := t.stack i x
  apply Morita.VanishesBelow.of_inj _ bij.injective
  apply (ridge.shiftSupport _ ln).low (a.diagonalZero_stack rail ridge base ln h ..)
  exact Morita.BundledCategory.GeneratedOnDiagonal.copy (b.maps_simples i)

variable (t : EvaluationFactorization p rail) (mft : CoefficientFactorization p c)

def evaluation : Morita.PointedBimodule mft.localization.target (simpleCategory b) () t.unitIndex :=
  mft.rightAdjoint.pointedBimodule.comp t.unitModule

structure EvaluationIso : Prop where
  test_bijective (N) : Function.Bijective ((t.evaluation mft).pairRight N)
  atGrade (N : Morita.RightModule mft.localization.target) (g : Degree)
    (d : ∀ z : N.cohomology () (), Morita.Homogeneous g z → z = 0) (i)
    (x : (N ⊚ (t.evaluation mft).bimodule).cohomology () i) : Morita.Homogeneous g x → x = 0

lemma evaluation_nonnegative (hEval : t.EvaluationIso mft) :
    Morita.NonnegativeBounds (t.evaluation mft) where
  cofiberBound _ _ _ := Morita.ConeBound.of_bij (hEval.test_bijective _)
  relativeBound N _ low _ i g l x :=
    hEval.atGrade N g (fun _ h => low () () (by omega) h) i x

def localizedBound (ridge : Morita.BundledCategory.HasShiftSupport) (bar : Morita.BarBoundOverLines)
    (base : a.GeneratorLaws) (ln : a.category.PositiveGenerators a.simple) (h : a.StackLaws rail)
    (price : b.diagonal.CofiberBound 0)
    (bill : p.DiagonalComparison)
    (hEval : t.EvaluationIso mft) :
    Morita.LocalizedCofiberBound F.annular.parameter cableMatches c.coeff :=
  mft.boundOfNonnegative bill price <|
  t.along.read_par t.transparent <|
    ((t.evaluation_nonnegative mft hEval).comp (t.body_nonnegative ridge bar base ln h)).equiv
      (((Morita.PointedZigzag.associator ..).symm.trans (t.exterior_eq.some.symm.prepend _)).trans
          (Morita.PointedZigzag.associator ..))

end EvaluationFactorization

end CableEvaluation

end

end OAI.Geometry.ExoticSphere
