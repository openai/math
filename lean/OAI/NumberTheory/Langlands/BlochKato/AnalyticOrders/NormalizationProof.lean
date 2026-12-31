module

import OAI.NumberTheory.Langlands.LFunctionContinuation
public import OAI.NumberTheory.Langlands.BlochKato.AnalyticOrders.IndGood
public import OAI.NumberTheory.Langlands.BlochKato.AnalyticOrders.Rules
public import OAI.NumberTheory.Langlands.GeomAPI
import OAI.NumberTheory.Langlands.FRep.WeightsInd
import OAI.NumberTheory.Langlands.FRep.Geo
import OAI.NumberTheory.Langlands.EulerData.IsInduction.Induction

/-!
# AnalyticOrders conditional package
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.AnalyticOrders

open FRep

variable [PeriodRings] [LocalWDData]
  {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  {X Y : FRep (QpBar p) (AbsGal F)} {ι : QpBar p ≃+* ℂ} {w : ℤ}

variable [GeoAPI] [GeoWeightPurity] [IndGeomAPI] [IndFrobAPI] [LocalWDTheory] [PureAnalytic]

lemma ind (g : X.Geometric) (wgt : X.HasWeight ι (-1))
    {K : Type} [Field K] [NumberField K] (f : ClosureHom K F) :
    (X.galInd f).ordL ι ∅ = X.ordL ι ∅ := by
  have gi := g.galInd f
  obtain ⟨S,T,h⟩ := ind_omit (ι := ι) rules rules g gi
  have hr : (((X.galInd f).eulerData ι).omit S).IsInduction f.base
      ((X.eulerData ι).omit T) :=
    ⟨h, fun v => by simp [EulerData.omit,eulerData],rfl⟩
  rw [← central S rules gi (wgt.galInd g.finitelyRamified f), ← central T rules g wgt]
  obtain ⟨_,a⟩ := ((continuation (ι := ι) rules gi).omit S).exists_growth
  unfold ordL FRep.L
  rw [hr.L_eq a ((continuation rules g).omit T)]

theorem supply : AnalyticOrders where
  orders g ι := {
    continuation := fun T => ((continuation rules g).omit T).continues
    increment := fun T => increment T rules g
    iso := fun e T => iso T rules g e
    prod := fun h T => prod T rules g h
    dim_zero := fun h T => dim_zero T rules g h
    ses := fun e => ses rules g e
    tate := fun a T => tate T rules g a
    reflection := fun hx => by
      obtain ⟨w,k⟩ := g.simple_weight hx ι
      exact reflection g k (k.dual.tate 1)
    right := fun hx _ hw => right g hw (hw.dual.tate 1) hx
    no_one := fun hw => no_one g hw (by decide)
    central_nonneg := fun hw => central_nonneg g hw rfl
    central_dual := fun hw => central_dual g hw (hw.dual.tate 1) rfl
    central_ind := fun hw f => ind g hw f
  }


end OAI.NumberTheory.Langlands.BlochKato.AnalyticOrders
