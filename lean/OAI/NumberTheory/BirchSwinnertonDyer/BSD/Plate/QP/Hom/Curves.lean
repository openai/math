module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Pt
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Points

/-!
# Shrinking smooth curves: finite complement, connectedness and injectivity on H¹
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Hom

open CategoryTheory AlgebraicGeometry
open scoped Common.Analytic

variable {K : Type} [Field K] {X Y : QP K}
  (j : Y ⟶ X) [IsOpenImmersion j.hom.scheme.left] (a : K →+* ℂ)

public theorem dominant_of_preconnected_pt
    [PreconnectedSpace (X.space.pt a)] [Nonempty (Y.space.pt a)] :
    IsDominant j.hom.scheme.left := by
  exact OpenCurveProof.dominant_of_preconnected_pt j a

include j

public theorem preconnected_pt_of_open [PreconnectedSpace (X.space.pt a)] :
    PreconnectedSpace (Y.space.pt a) := by
  exact OpenCurveProof.preconnected_pt_of_open j a

variable [IsDominant j.hom.scheme.left]

public theorem connected_pt_of_dense_open [ConnectedSpace (X.space.pt a)] :
    ConnectedSpace (Y.space.pt a) := by
  exact OpenCurveProof.connected_pt_of_dense_open j a

public theorem finite_compl_range_pt (hx : X.Dim 1) :
    (Set.range (j.hom.app a))ᶜ.Finite := by
  exact OpenCurveProof.finite_compl_range_pt j a hx

public theorem injective_H_one_of_dense_open (hx : X.Dim 1) (M : Type) [AddCommGroup M] :
    Function.Injective ((Sing.bPull (j.pt a).hom.continuous M).slice 1) := by
  exact OpenCurveProof.injective_H_one_of_dense_open j a hx M

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Hom
