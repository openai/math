import OAI.CategoryTheory.BigradedDG.Morita.PolynomialLocalization
import OAI.Geometry.ExoticSphere.AnnularWords.AnnulusModel
import OAI.Geometry.ExoticSphere.Decomposition.HeightAndSeams

/-!
Annular operations on the collar give a distinguished algebra with charge and shift decompositions.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Charge.Collar
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open Decomposition Skein.EnhancedSewing AnnularWords Incidence Manifold.TorusGluing Manifold.Gluing

set_option genInjectivity false

/-- The standard torus band, ordinary generic localization. -/
structure AnnularAction (H : Morita.PerfectHulls) (b : CylinderOps) {R : PhasedCategories}
    {M : Models}
    (pin : Morita.DegreeZeroClass (vacuumEnd M R) ()) where
  slot : Morita.PolynomialLocalization (torusCategory M R).underlying {p : Morita.PolynomialRing Unit | p ≠ 0}
  pinned : (slot.eval emptyTangle (MvPolynomial.X ())).val = pin.val
  stack : Morita.PolynomialLocalization.BinaryLift H slot slot (R.binaryOp (stackingOperation b M.torus .lifted))
  map (t : TorusMatrix) : Manifold.Collars.OrientedEmbedding M.torus.cylinder.inside M.torus.cylinder.inside
  chart (t z w) : ((map t).f (z, w)).1 = t.act z ∧
    ((map t).f (z, w)).2.val = t.det * w.val
  through (t) : Morita.PolynomialLocalization.UnaryLift H slot (R.unaryPlacementAction _ _ _ (map t))

variable {r : HeightSplitting}

abbrev negativePortPiece (P : SeamDecomposition r) (i : Seam) := (P.cut.part i).toCollaredPiece.neg

abbrev portCategory (P : SeamDecomposition r) (R : PhasedCategories) (i) :=
  R.emptyBoundaryCategory .lifted (negativePortPiece P i)

abbrev incidentCap (i : Seam) (j : IncidentSlots i) := slotCap j.val

abbrev seamDenominators (i) := Morita.NonvanishingPolynomials (incidentCap i)

variable {M : Models} {R : PhasedCategories} {H : Morita.PerfectHulls} {b : CylinderOps}
  {pin : Morita.DegreeZeroClass (vacuumEnd M R) ()}
variable (S : AnnularAction H b pin)

abbrev AnnularAction.category := S.slot.perfectCategory H

abbrev AnnularAction.unit : S.category := (S.slot.perfectHull H).includeObj emptyTangle

abbrev AnnularAction.algebra : OAI.CategoryTheory.BigradedDG.Morita.DGAlgebra := S.slot.endAlgebra emptyTangle

def AnnularAction.turn (t : TorusMatrix) : Morita.AlgebraMorphism S.algebra S.algebra :=
  (S.through t).liftedMap.toEnd _ _ (R.emptyBoundaryOps.unary_empty ..)

def AnnularAction.parameter : Morita.CohomologyEnd S.algebra () :=
  S.slot.localizedEndEval emptyTangle (MvPolynomial.X ())

/- Raw physical right action geometry and matched leg algebra maps. -/
attribute [local irreducible] PhasedCategories.post Morita.QuasiFunctor.compose

structure Vertex (P : SeamDecomposition r) (i : Seam) where
  vertex : Morita.PolynomialLocalization (portCategory P R i) (seamDenominators i)
  lay (d : IncidentSlots i) :
    BinaryOp (nil .lifted (negativePortPiece P i)) (nil .lifted M.torus.cylinder) (nil .lifted (negativePortPiece P i))
  rawEvaluation (d) : (lay d).Supported
  chart (d z w) :
    ∃ h : Half, h.val = (1-w.val)/4 ∧
    (negativePortPiece P i).interiorInclusion ((lay d).rightEmbedding.f (z, w)) =
      (negativePortPiece P i).collar ((P.seamBoundary i).chart d z) h
  degreeShift (d) : (vertex.eval emptyTangle (MvPolynomial.X d)).val =
    (R.post _ _ _ (lay d).rightEmbedding).mapCohomology (i := ()) (i' := ()) pin.val
  collar (d) : Morita.PolynomialLocalization.BinaryLift H vertex S.slot (R.binaryOp (lay d))
  leg (d : IncidentSlots i) : Morita.AlgebraMorphism S.algebra (vertex.endAlgebra emptyTangle)
  compatible (d) : Nonempty (((S.slot.endMap emptyTangle).compose (leg d)).MarkedIso
    ((R.post _ _ _ (lay d).rightEmbedding).compose (vertex.endMap emptyTangle)))

structure CollarData (H : Morita.PerfectHulls) (b : CylinderOps)
    (pin : Morita.DegreeZeroClass (vacuumEnd M R) ()) (P : SeamDecomposition r) where
  annular : AnnularAction H b pin
  v (i) : Vertex annular P i

variable {S}
namespace Vertex
variable {P : SeamDecomposition r} {i} (V : Vertex S P i)

abbrev category := V.vertex.perfectCategory H

abbrev unit : V.category := (V.vertex.perfectHull H).includeObj emptyTangle

abbrev algebra : OAI.CategoryTheory.BigradedDG.Morita.DGAlgebra := V.vertex.endAlgebra emptyTangle

def t (d : IncidentSlots i) : Morita.CohomologyEnd V.algebra () :=
  V.vertex.localizedEndEval emptyTangle (MvPolynomial.X d)

theorem gives (d) : (V.leg d).onEnd () S.parameter = V.t d := by
  have h := (V.compatible d).some.map (i := ()) (i' := ()) pin.val
  rw [Morita.QuasiFunctor.compose_h, Morita.QuasiFunctor.compose_h] at h
  rw [← V.degreeShift] at h
  rw [← S.pinned] at h
  exact h

end Vertex

end Charge.Collar

end

end OAI.Geometry.ExoticSphere

namespace OAI

noncomputable section

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

namespace CategoryTheory.BigradedDG.Morita.BundledCategory
variable (S : BundledCategory)

def RetractOfShifts (x : S) (set : S → Degree → Prop) : Prop :=
  ∃ (n : ℕ) (y : Fin n → S) (u : ∀ i, S.cohomology x (y i)) (v : ∀ i, S.cohomology (y i) x),
    (∀ i, ∃ d, set (y i) d ∧ Homogeneous (-d) (u i) ∧ Homogeneous d (v i)) ∧
    ∑ i, v i ⋄ u i = S.one _

def RetractOfCopies (x y : S) (d : Degree) : Prop :=
  S.RetractOfShifts x (fun z g => z = y ∧ g = d)

def DiagonalRetract (x y : S) : Prop :=
  S.RetractOfShifts x (fun z g => z = y ∧ g.1 + g.2 = 0)

def Orthogonal (x y : S) : Prop :=
  Subsingleton (S.cohomology x y) ∧ Subsingleton (S.cohomology y x)

end CategoryTheory.BigradedDG.Morita.BundledCategory

namespace Geometry.ExoticSphere.Charge.Collar
open Decomposition Skein.EnhancedSewing AnnularWords Incidence Manifold.TorusGluing

abbrev TorusLabel := ℤ × ℤ

def intersectionNumber (a b : TorusLabel) : ℤ := a.2*b.1 - a.1*b.2

def transform (t : TorusMatrix) (a : TorusLabel) : TorusLabel :=
  (t.a*a.1 + t.b*a.2, t.c*a.1 + t.d*a.2)

def EqualUpToSign (a b : TorusLabel) := a = b ∨ a = -b

def degreeShift (i j : TorusLabel) : Degree :=
  (2*intersectionNumber j i, -(2*intersectionNumber j i))

variable {M : Models} {R : PhasedCategories} {H : Morita.PerfectHulls} {b : CylinderOps}
  {pin : Morita.DegreeZeroClass (vacuumEnd M R) ()}

/-- `TorusLines`, labelled by **half** charges in the torus band. -/
structure TorusLines (S : AnnularAction H b pin) where
  labelObject : TorusLabel → S.category
  zero : labelObject 0 = S.unit
  neg (i) : labelObject (-i) = labelObject i
  id_ne_zero (i) : S.category.one (labelObject i) ≠ 0
  orth (i j) : ¬EqualUpToSign i j → S.category.Orthogonal (labelObject i) (labelObject j)
  gen : S.category.Generates labelObject
  stack (i j) : S.category.RetractOfShifts (S.stack.act.obj (labelObject i, labelObject j)) (fun x d =>
    ∃ a b, EqualUpToSign i a ∧ EqualUpToSign j b ∧ x = labelObject (a+b) ∧ d = degreeShift a b)
  turn (t i) : S.category.RetractOfCopies ((S.through t).act.obj (labelObject i)) (labelObject (transform t i)) 0

end Geometry.ExoticSphere.Charge.Collar

end

end OAI

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Charge.Collar
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open Decomposition Skein.EnhancedSewing AnnularWords Incidence
variable {M : Models} {R : PhasedCategories} {H : Morita.PerfectHulls} {b : CylinderOps}
  {pin : Morita.DegreeZeroClass (vacuumEnd M R) ()}
variable {r : HeightSplitting} {S : AnnularAction H b pin} {P : SeamDecomposition r}
variable {i : Seam}

abbrev IncidentLabels (i : Seam) := IncidentSlots i → TorusLabel

def EqualAbsCharge (f g : IncidentLabels i) : Prop := ∀ d, |(f d).2| = |(g d).2|

noncomputable def incidentSlots (i : Seam) : List (IncidentSlots i) := by
  classical
  exact Finset.univ.toList

namespace Vertex
variable (V : Vertex S P i) (T : TorusLines S)

abbrev layer (x : V.category) (d : IncidentSlots i) (l : TorusLabel) : V.category :=
  (V.collar d).act.obj (x, T.labelObject l)

def block (f : IncidentLabels i) : V.category :=
  (Collar.incidentSlots i).foldl (fun x d => V.layer T x d (f d)) V.unit

def OrthogonalComplement (x : V.category) : Prop := ∀ f, V.category.Orthogonal x (V.block T f)

structure BlockLaws : Prop where
  generates : V.category.Generates
    (Sum.elim (V.block T) (@Subtype.val _ (V.OrthogonalComplement T)))
  unit : V.category.Isomorphic (V.block T 0) V.unit
  stable (x) (r : V.OrthogonalComplement T x) (d l) : V.OrthogonalComplement T (V.layer T x d l)
  cut (f g) (apart : ¬EqualAbsCharge f g) : V.category.Orthogonal (V.block T f) (V.block T g)
  regrade (f g) (same : EqualAbsCharge f g) : V.category.DiagonalRetract (V.block T f) (V.block T g)
  generated_by_layers (f d l) :
    V.category.RetractOfShifts (V.layer T (V.block T f) d l) (fun x e => e.1 + e.2 = 0 ∧
      ∃ g a b, x = V.block T g ∧ (∀ j, j ≠ d → g j = f j) ∧
        EqualUpToSign (f d) a ∧ EqualUpToSign l b ∧ g d = a+b)
  factor_at_slot (f g d) (blank : g d = 0) (other : ∀ j, j ≠ d → g j = f j) :
    V.category.Isomorphic (V.block T f) (V.layer T (V.block T g) d (f d))

end Vertex

end Charge.Collar

end

end OAI.Geometry.ExoticSphere
