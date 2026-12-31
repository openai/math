module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual.Cost
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual.AccessProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual.Partitions
import OAI.NumberTheory.Langlands.AG.SmallSupport
import OAI.NumberTheory.Langlands.AG.MorphismsBasic
import OAI.NumberTheory.Langlands.AG.ValuativeCriterion
import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Properness applications
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual

open AG Space ED

variable (k : Type) [Field k]

theorem properTest : ProperTest k where
  extend {R X} hp x v := by
    have h : ValuativeExistence (toPt X) :=
      hp.universallyClosed.valuativeExistence hp.finiteType.locallyFiniteType.representable
    let S := v.ν.valuationSubring
    have := v.trivial
    let : Algebra k S := ((algebraMap k v.F).codRestrict S
      (fun a => Valuation.IsTrivialOn.valuation_algebraMap_le_one v.ν a)).toAlgebra
    have : IsScalarTower k S v.F := .of_algebraMap_eq' rfl
    obtain ⟨y, hy, -⟩ := h.exists_lift (V := .of k S) (K := .of k v.F)
      (X.map (CommAlgCat.ofHom v.pt) x) () rfl
    exact ⟨.of k S, _, fun a => a.2, y, hy⟩

variable [Curve] [Algebra K0 k]

theorem good (hp : Proper (toPt (Ek k))) : Good k where
  inj h := hp.separated.map_injective h
  bijective f h :=
    letI := hp.finiteType.locallyFiniteType.representable.scheme
    point_bij_of_ring f _ h

theorem access [Theta k] [Valid k] [Good k] [Pieces k] : Points.AccessAPI k :=
  accessAPI (fun hp _ x => hp.finiteType.locallyFiniteType.small_support hp.separated x)

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual
