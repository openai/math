import OAI.CategoryTheory.DG.DerivedBimodule.BaseChange
import OAI.CategoryTheory.DG.DerivedBimodule.MarkedClass
import OAI.Geometry.ExoticSphere.Charge.SewingData

/-!
The boundary maps of vacuum algebras give a localized square with specified slot denominators.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

namespace Charge.ExteriorAction
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG Incidence
open Skein.EnhancedSewing AnnularWords Decomposition Sweep Collar
open OAI.CategoryTheory.DG _root_.CategoryTheory
open scoped OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass

structure BoundaryMap (R : PhasedCategories) (r : HeightSplitting) where
  north : ArrowDiagram Morita.DGAlgebra
  south : ArrowDiagram Morita.DGAlgebra
  map : DerivedHom north south
  viaT : Morita.AlgebraMorphismClass (slotAlgebra R r).op (north.obj 1)
  viaZ : Morita.AlgebraMorphismClass (positiveAlgebra R r) (south.obj 1)
  isoT : viaT.IsIso
  isoZ : viaZ.IsIso

variable {r : HeightSplitting} {P : SeamDecomposition r}
variable {R : PhasedCategories} {m : Models} {w : Slot → TorusCollar m r.positiveBoundary}

namespace BoundaryMap
variable (d : BoundaryMap R r)

abbrev sourceAlgebra := d.north.obj 0

abbrev slots := d.north.obj 1

abbrev vertex := d.south.obj 0

abbrev joint := d.south.obj 1

def toT : Morita.AlgebraMorphismClass d.sourceAlgebra d.slots :=
  DerivedBimodule.quasiFunctorClass (ho d.north.run)

def toL : Morita.AlgebraMorphismClass d.sourceAlgebra d.vertex :=
  DerivedBimodule.quasiFunctorClass (hoEval 0 d.map)

def fromT : Morita.AlgebraMorphismClass d.slots d.joint :=
  DerivedBimodule.quasiFunctorClass (hoEval 1 d.map)

def slotRaw (v : SlotEmbedding m P) (s : Slot) :
    Morita.AlgebraMorphismClass (vacuumEnd m R) d.slots :=
  (v.τ R s).algebraClass ≫ₜ d.viaT

end BoundaryMap

/-- Joint per vertex, before identifying high-low slot names. -/
def denominatorsL : Set (Morita.PolynomialRing Port) :=
  ↑(Submonoid.closure (⋃ i, MvPolynomial.rename (Sigma.mk i) '' seamDenominators i))

def rawSlot (R : PhasedCategories) (w : Slot → TorusCollar m r.positiveBoundary) (s : Slot) :
    Morita.AlgebraMorphismClass (vacuumEnd m R) (positiveAlgebra R r) :=
  (R.post .lifted m.torus.cylinder r.Y.withoutBoundary (w s)).algebraClass

attribute [local irreducible]
  BoundaryMap.toT BoundaryMap.toL BoundaryMap.fromT BoundaryMap.slotRaw rawSlot
  Morita.AlgebraMorphismClass.comp

variable {H : Morita.PerfectHulls} {rail : CylinderOps} {pin : Morita.DegreeZeroClass
    (vacuumEnd m R) ()}
variable {F : CollarData H rail pin P}

def localizePositive (N : SewingData F (Y := r.Y.withoutBoundary) w Set.univ) :
    Morita.AlgebraMorphismClass (positiveAlgebra R r) N.algebra :=
  N.localization.algebraClass

structure LocalizedSquare (N : SewingData F (Y := r.Y.withoutBoundary) w Set.univ)
    (v : SlotEmbedding m P) (d : BoundaryMap R r) where
  /-- Vertex-side slot polynomials before localization. -/
  seamEvaluation : Morita.PolynomialRing Port →ₐ[ℂ] Morita.AlgebraCohomology d.vertex
  /-- Slot-side slot polynomials before localization. -/
  slotEvaluation : Morita.PolynomialRing Slot →ₐ[ℂ] Morita.AlgebraCohomology d.slots

  leg (e : Port) : ∃ a,
    d.toL.algebraMap a = seamEvaluation (MvPolynomial.X e) ∧
    d.toT.algebraMap a = slotEvaluation (MvPolynomial.X e.2.val)
  slotCompatibility (s : Slot) :
    (d.slotRaw v s).onCohomology pin.val = (slotEvaluation (MvPolynomial.X s)).val

  root (s : Slot) :
    (d.slotRaw v s ≫ₜ d.fromT).onCohomology = (rawSlot R w s ≫ₜ d.viaZ).onCohomology

  south : ArrowDiagram Morita.DGAlgebra
  localization : DerivedHom d.south south

  bc : DerivedBimodule.ArrowBaseChange (d.map ≫ localization)
  /-- Localization at vertex-side denominators. -/
  loc : Morita.IsLocalization (Morita.constantFamilies (seamEvaluation '' denominatorsL)) (DerivedBimodule.representative (hoEval 0 localization))

  comparison : Morita.AlgebraMorphismClass N.algebra (south.obj 1)
  iso : comparison.IsIso
  compat : d.viaZ ≫ₜ DerivedBimodule.quasiFunctorClass (hoEval 1 localization) = localizePositive N ≫ₜ comparison

end Charge.ExteriorAction

end

end OAI.Geometry.ExoticSphere
