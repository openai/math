module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Pour
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.ToScene
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cap
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Finite-flatness from Feeds
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
open Plate CategoryTheory AlgebraicGeometry
open scoped Analytic

public lemma sap_feeds {K : Type} [Field K] (E : EC K) {a : K →+* ℂ}
    {Y W : QP K} [IsAffine Y.space.scheme.left]
    (hy : Y.Dim 1) {f : Y ⟶ E.qp}
    (hf : (Y.scene a).Feeds (E.qp.scene a) 0 (0 : E.pt a) (f.pt a))
    {i : W ⟶ Y} {p : W ⟶ E.sap.obj}
    (h : QP.PB i p f E.sap.ι) :
    IsFinite p.hom.scheme.left ∧ Flat p.hom.scheme.left := by
  obtain ⟨B,D,j,g,hb,_,hj,hg,hz⟩ := hf.exists_compactification E.qp_proj
  have := hj.isOpen
  exact E.sap_target a hy hb j g hg hz h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
