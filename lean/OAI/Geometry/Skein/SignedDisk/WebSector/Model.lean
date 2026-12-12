import OAI.Geometry.Skein.SignedDisk.Sectors
import OAI.Geometry.Skein.TangleMovie.FoamPairing

/-!
This interface records a graded web category, its decomposition into matchings and its two gluing
operations.
-/

namespace OAI.Geometry.Skein.SignedDisk.WebSector

noncomputable section

open SignedDisk OAI.Algebra.BigradedComplex
open OAI.CategoryTheory.BigradedDG hiding BarData
open Lee Lee.Complexes
open TangleMovie
open scoped Classical Matrix

/-- Web generators of one sector. -/
structure WebModel where
  Incoming : Type
  Outgoing : Type
  [finiteIn : Fintype Incoming]
  [finiteOut : Fintype Outgoing]
  Obj : Type
  diagram : Obj → Matching Incoming Outgoing

attribute [instance] WebModel.finiteIn WebModel.finiteOut

instance : CoeSort WebModel Type := ⟨WebModel.Obj⟩

abbrev WebModel.matrices (S : WebModel) (x y : S) :=
  (S.diagram x).StateMatrix (S.diagram y)

/-- Operation on generators, on arrows homogeneous of specified degrees. -/
structure BinaryOp (S T U : WebModel) where
  obj : S → T → U
  matrixMap : ∀ {x x' : S} {y y' : T} (_ _ : ℤ),
    S.matrices x x' →ₗ[ℂ] T.matrices y y' →ₗ[ℂ] U.matrices (obj x y) (obj x' y')
  inDegree : ∀ {x x' : S} {y y' : T} {p q} {f : S.matrices x x'} {g : T.matrices y y'},
    Foam.IsPolynomialAt p f → Foam.IsPolynomialAt q g →
    Foam.IsPolynomialAt (p+q) (matrixMap p q f g)
  map_mul : ∀ {x x' x'' : S} {y y' y'' : T} {p q p' q'}
      {f : S.matrices x x'} {g : T.matrices y y'} {f' : S.matrices x' x''} {g' : T.matrices y' y''},
    Foam.IsPolynomialAt p f → Foam.IsPolynomialAt q g → Foam.IsPolynomialAt p' f' → Foam.IsPolynomialAt q' g' →
    matrixMap (p'+p) (q'+q) (f'*f) (g'*g) = matrixMap p' q' f' g' * matrixMap p q f g
  map_id : ∀ x y, @matrixMap x x y y 0 0 1 1 = 1
  degree_sum : ∀ {x x' : S} {y y' : T} {p q} {f : S.matrices x x'} {g : T.matrices y y'},
    Foam.IsPolynomialAt p f → Foam.IsPolynomialAt q g →
    matrixMap (p+4) q f g = matrixMap p q f g ∧ matrixMap p (q+4) f g = matrixMap p q f g

/-- A concrete finite partition of unity through a family. -/
structure Decomposition {S : WebModel} {A : Type} (pl : A → S) (y : S) where
  Part : Type
  [fin : Fintype Part]
  summand : Part → A
  inclusion : ∀ i, S.matrices (pl (summand i)) y
  projection : ∀ i, S.matrices y (pl (summand i))
  degree : ∀ i, ∃ q, Foam.IsPolynomialAt q (inclusion i) ∧ Foam.IsPolynomialAt (-q) (projection i)
  total : ∑ i, inclusion i * projection i = 1

attribute [instance] Decomposition.fin

variable {r s : BoundaryList}

structure MatchingModel (S : WebModel) (r s : BoundaryList) where
  representative : PlanarMatching r s → S

  boundaryColors : ∀ {x} {X : Type}, (S.diagram (representative x)).Coloring X → Endpoint r s → X
  natural : ∀ {x} {X Y : Type} (a : (S.diagram (representative x)).Coloring X) (f : X → Y),
    boundaryColors (a.recolor f) = f ∘ boundaryColors a
  aligned : ∀ {x y} {X : Type}
    (a : (S.diagram (representative x)).Coloring X) (b : (S.diagram (representative y)).Coloring X),
    Matching.SameEnds a b ↔ boundaryColors a = boundaryColors b
  reads : ∀ {x} {X : Type} (a : (S.diagram (representative x)).Coloring X),
    ∀ i, boundaryColors a (x.mate i) = boundaryColors a i
  extends_colors : ∀ x {X : Type} (p : Endpoint r s → X), (∀ i, p (x.mate i) = p i) →
    ∃! a : (S.diagram (representative x)).Coloring X, boundaryColors a = p
  inward : ∀ x, ∃ e : Sites r s ≃ S.Incoming,
    ∀ {X : Type} (a : (S.diagram (representative x)).Coloring X) (b : Sites r s), boundaryColors a b = a.L (e b)

structure WebOperations where
  webModels : BoundaryList → BoundaryList → WebModel
  matchingModel : ∀ r s, MatchingModel (webModels r s) r s
  decompositions : ∀ {r s} (y : webModels r s), Nonempty (Decomposition (matchingModel r s).representative y)
  through : ∀ r, webModels r r
  stack : ∀ r s t, BinaryOp (webModels r s) (webModels s t) (webModels r t)
  beside : ∀ r s u v, BinaryOp (webModels r s) (webModels u v) (webModels (r++u) (s++v))

end

end OAI.Geometry.Skein.SignedDisk.WebSector
