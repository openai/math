module

public import OAI.NumberTheory.Langlands.BlochKato.Poly.Levels
public import OAI.NumberTheory.Langlands.BlochKato.ArtinOrder
public import OAI.NumberTheory.Langlands.FRep.ModelComparison

import OAI.NumberTheory.Langlands.BlochKato.Poly.Split
import OAI.NumberTheory.Langlands.BlochKato.Poly.TwistForm
import OAI.NumberTheory.Langlands.FRep.ResBasic

/-!
# Verifying geometricity in each finite-coefficient Selmer group for art:common

Input `ArtinBasics` is provided (`artinBasics`, P9 equivariance).
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Poly.Family

open Analysis.Langlands ArithmeticGeometry.Langlands

variable [PeriodRings] {E F H : Type} [Field E] [NumberField E]
  [Field F] [NumberField F] [Group H]

lemma Healthy.level_geometric {Y : Family E F H} (h : Y.Healthy) (a : ArtinBasics)
    (v : FinPlace E) {K : Type} [Field K] [NumberField K] (i : ClosureHom F K) :
    let V := (Y.M0 v).galRes i
    V.IsContinuous ∧ V.FinitelyRamified ∧
    ∀ (w : FinPlace K) (b : (resChar w.Comp).val = v.p.val),
      (V.loc w).HasInvariantBasis (BdR.rep (pGal w.Comp v.p.val b)) := by
  refine ⟨(h.continuous_down v).galRes i, ?_⟩
  obtain ⟨x,rfl⟩ := atPlace v
  have X := (a (h.geometric x)).restriction i
  let := normedAlgebraOfIsometry _ x.τ.2
  have : IsScalarTower ℚ_[x.v.p.val] x.v.Comp (QpBar x.v.p.val) :=
    .of_algebraMap_eq fun a => (x.τ_comm a).symm
  refine (FRep.geometric_via_model X.isContinuous ?_).mp X
  exact .refl _

end OAI.NumberTheory.Langlands.BlochKato.Poly.Family
