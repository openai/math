module

public import OAI.NumberTheory.Langlands.FundamentalCurve.CohomBasic
public import OAI.CategoryTheory.Langlands.ProlongationOfExactFunctors

/-! Cohomology compatibility over comparisons of horizontal and active categories. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

open CategoryTheory.Langlands

open scoped Ac
open Arrow Prolongation

variable [Serre.Available.{0}]
  {H K : Ac.{0}} [Abel H] [Measured H] [Tensor H] [TensorMeasured H]
    [Abel K] [Measured K] [Tensor K] [TensorMeasured K]
  {V W : Ac.{0}} [Tensor V] [Tensor W]
  {i : TFun H V} {j : TFun K W} {t : CohomTape H} {r : CohomTape K}

@[instance_reducible]
def changeCoeff (F : TFun H K) (h : F.toAF.Scales 1) :
    TFun (Arrow (Prolongation H)) (Arrow (Prolongation K)) :=
  Arrow.shape.mapT (mapT F h)

open TFun.TIso in
def baseIso (F : TFun H K) (h : F.toAF.Scales 1) :
    TI ((coeff H).seq (changeCoeff F h)) (F.seq (coeff K)) :=
  (assoc _ _ _).trans <| ((Arrow.shape.constTIso (mapT F h)).pre (incT H)).trans <|
    (assoc _ _ _).symm.trans <| ((incTIso F h).post _).trans (assoc _ _ _)

theorem baseIso_eval_hom (F : TFun H K) (h : F.toAF.Scales 1) (A : H) (i) :
    (Arrow.shape.eval i).map ((baseIso F h).app A).hom =
      ((incTIso F h).app A).hom := by
  simp [baseIso, changeCoeff, Ac.Quiver.constT]
  erw [AF.map_aid, Mor.aid_seq, Mor.aid_seq]

variable (c : Cohom i t) (b : Cohom j r)

/-- Natural comparison of complexes across a pair of functors.
We assume given the comparison of horizontal inclusions (`e`) and
width tapes (`τ`, using only its positive-width part). -/
structure Comparison (F : TFun H K) (h : F.toAF.Scales 1) (G : TFun V W)
    (e : TI (i.seq G) (F.seq j)) (τ : ∀ {w} (hw : 0 < w), IsoA (F (t.T hw)) (r.T hw))
    (used : Set Nat.Primes) where
  η : ∀ w, AI ((c.Γ w).seq (changeCoeff F h).toAF) (G.toAF.seq (b.Γ w))
  rad : ∀ ⦃p u v⦄, p ∈ used → u ≤ v → ∀ X,
    (changeCoeff F h).map ((c.rad p u v).app X) ≫ₐ ((η v).app X).hom =
      ((η u).app X).hom ≫ₐ (b.rad p u v).app (G X)
  pf : ∀ w, (c.pf w).CompatibleBase (b.pf w) e (baseIso F h) (η w).hom
  lift : ∀ ⦃w⦄ (hw : 0 < w) A,
    (mapT F h).map (c.lift hw A) ≫ₐ src.map ((η w).app (i A)).hom ≫ₐ
      src.map ((b.Γ w).map (e.app A).hom) =
    ((incTIso F h).app (t.T hw ⊗ₒ A)).hom ≫ₐ (inc K).map
      ((F.mul _ _).inv ≫ₐ (τ hw).hom ▷ₐ F A) ≫ₐ b.lift hw (F A)

end OAI.NumberTheory.Langlands.FundamentalCurve.Cohom
