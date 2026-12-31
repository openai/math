module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Scale
public import OAI.NumberTheory.Langlands.BlochKato.LocalZero.LocalZeroAPI
public import OAI.NumberTheory.Langlands.DualityAPI
import OAI.NumberTheory.Langlands.FRep.LocBasic
import OAI.NumberTheory.Langlands.FRep.ResBasic
import OAI.NumberTheory.Langlands.FRep.SelmerScalar
import OAI.NumberTheory.Langlands.GlobalMap
import OAI.NumberTheory.Langlands.FRep.IsContinuous.FiniteCocyclesBaire
import OAI.NumberTheory.Langlands.PeriodCoeff
import OAI.NumberTheory.Langlands.FRep.PeriodBasic
import OAI.NumberTheory.Langlands.FRep.Admissible
import OAI.NumberTheory.Langlands.FRep.Continuous
import OAI.NumberTheory.Langlands.FRep.ScalarHom
import OAI.NumberTheory.Langlands.FRep.ScalarOp
import OAI.NumberTheory.Langlands.FRep.RestrictAdj

/-!
# Scaling via one model

Descend each fact from the algebraic closure to the model,
then restrict scalars to Qp.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Solo

open FRep Module

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G]

private lemma iso_fixed [PeriodRings]
    {E : Type} [Field E] [Algebra ℚ_[p] E]
    {X Y : FRep E G} (e : X.Iso Y) {i : G →* Gp p}
    (h : Y.DCrisFixed i = ⊥) :
    X.DCrisFixed i = ⊥ := by
  obtain ⟨e⟩ := e
  refine le_bot_iff.mp fun x hx => ?_
  apply PT.map_injective (f := e.toIntertwiningMap.toLinearMap)
    (g := LinearMap.id) e.injective Function.injective_id
  rw [map_zero]
  rw [mem_DCrisFixed] at hx
  rw [← Submodule.mem_bot (R := E), ← h, mem_DCrisFixed]
  refine ⟨map_left_mem_periods e.toIntertwiningMap hx.1, ?_⟩
  conv_rhs => rw [← hx.2]
  unfold PT.crisPhi
  rw [PT.map_map, PT.map_map]
  rfl

section Model

variable {E : Type} [NontriviallyNormedField E] [NormedAlgebra ℚ_[p] E]
  [NormedAlgebra E (QpBar p)] [IsScalarTower ℚ_[p] E (QpBar p)] [FiniteDimensional ℚ_[p] E]

section

variable {V : FRep (QpBar p) G} {X : FRep ℚ_[p] G} (W : FRep E G)
  (r : (W.restrictScalars ℚ_[p]).Iso X)
  (e : (W.baseChange (QpBar p)).Iso V)

include r e

omit [IsScalarTower ℚ_[p] E (QpBar p)] in
private lemma scale_h0 : X.h0 = finrank ℚ_[p] E * V.h0 := by
  rw [← r.h0, ← e.h0, h0, h0, homDim_restrictScalars_right,
    (baseChange_one E).homDim (.refl _), ← homDim_baseChange (QpBar p) 1 W,
    (baseChange_one (QpBar p)).homDim (.refl _)]

variable [PeriodRings] {i : G →* Gp p}

private lemma scale_dR : X.DRAdmissible i ↔ V.DRAdmissible i := by
  rw [← r.dRAdmissible_iff, ← e.dRAdmissible_iff,
    dRAdmissible_restrict_iff, dRAdmissible_baseChange_iff]

private lemma scale_fixed (h : V.DCrisFixed i = ⊥) : X.DCrisFixed i = ⊥ := by
  have m := (W.baseChangeDCrisFixed (QpBar p) i).rank_eq
  rw [rank_baseChange, Cardinal.lift_id] at m
  have : Subsingleton (W.DCrisFixed i) := by
    rw [Submodule.subsingleton_iff_eq_bot, ← Submodule.rank_eq_zero, m, Submodule.rank_eq_zero]
    exact iso_fixed e h
  apply iso_fixed r.symm
  rw [← Submodule.subsingleton_iff_eq_bot]
  exact (W.restrictDCrisFixed ℚ_[p] i).toEquiv.subsingleton

end

variable [PeriodRings] [FiniteSelmer]
variable [CharZero E] [IsUltrametricDist E] [IsAlgClosure E (QpBar p)]

private lemma down
    {V : FRep (QpBar p) (AbsGal ℚ)} {W : FRep E (AbsGal ℚ)}
    (e : (W.baseChange (QpBar p)).Iso V) (g : V.Geometric) :
    FiniteDimensional E (W.selmerOver p ∅) ∧
    finrank E (W.selmerOver p ∅) = V.hSelmer ∅ := by
  have : CompleteSpace E := FiniteDimensional.complete ℚ_[p] E
  have hc : W.IsContinuous :=
    (isContinuous_baseChange_iff (isometry_algebraMap E (QpBar p)).isEmbedding.isInducing).mp
      (e.isContinuous_iff.mpr g.isContinuous)
  obtain ⟨e⟩ := e
  let i := (W.baseChangePair_selmerOver p (QpBar p) ∅).equiv (hc.finiteCocycles _ (X := W))
  let j := i.trans ((selmerOver_functorial p ∅).congr e)
  have h := j.rank_eq
  rw [rank_baseChange, Cardinal.lift_id] at h
  rw [FiniteDimensional, ← rank_lt_aleph0_iff, h, rank_lt_aleph0_iff]
  exact ⟨g.finite_selmer ∅, finrank_baseChange.symm.trans j.finrank_eq⟩

private lemma scale_selmer
    {V : FRep (QpBar p) (AbsGal ℚ)} {X : FRep ℚ_[p] (AbsGal ℚ)}
    {W : FRep E (AbsGal ℚ)}
    (r : (W.restrictScalars ℚ_[p]).Iso X)
    (e : (W.baseChange (QpBar p)).Iso V) (g : V.Geometric) :
    FiniteDimensional ℚ_[p] (X.selmerOver p ∅) ∧
    altitude X = finrank ℚ_[p] E * V.hSelmer ∅ := by
  obtain ⟨f, eq⟩ := down e g
  obtain ⟨r⟩ := r
  let i := ((selmerOver_functorial p ∅).congr r).symm.trans
    (W.restorePair_selmerOver p ℚ_[p] ∅).equiv
  rw [altitude, i.finrank_eq, ResScalar.finrank, eq]
  exact ⟨FiniteDimensional.of_injective i.toLinearMap i.injective, rfl⟩

end Model

variable [PeriodRings] [FiniteSelmer] [LocalZero]

private lemma plain_scale
    {E : Type} [Field E] [Algebra ℚ_[p] E] [Algebra E (QpBar p)]
    [IsScalarTower ℚ_[p] E (QpBar p)] [FiniteDimensional ℚ_[p] E]
    {V : FRep (QpBar p) (AbsGal ℚ)} {X : FRep ℚ_[p] (AbsGal ℚ)}
    {W : FRep E (AbsGal ℚ)}
    (r : (W.restrictScalars ℚ_[p]).Iso X)
    (e : (W.baseChange (QpBar p)).Iso V)
    {ι : QpBar p ≃+* ℂ} (g : V.Geometric) (w : V.HasWeight ι (-1)) :
    Flutters X ∧ altitude X = finrank ℚ_[p] E * V.hSelmer ∅ ∧
    TP.dPlus X = finrank ℚ_[p] E * V.dPlus := by
  -- Install the induced norm here to avoid a costly instance diamond at the application.
  let := NormedField.induced E (QpBar p) (algebraMap E (QpBar p)) (RingHom.injective _)
  let : NormedAlgebra E (QpBar p) :=
    ⟨fun a x => by rw [Algebra.smul_def, norm_mul]; exact le_rfl⟩
  let : NormedAlgebra ℚ_[p] E :=
    ⟨fun a x => by
      rw [Algebra.smul_def, norm_mul, ← norm_algebraMap' (QpBar p) (algebraMap _ E a),
        ← IsScalarTower.algebraMap_apply, norm_algebraMap']⟩
  let : NontriviallyNormedField E := .mk <| by
    obtain ⟨a, ha⟩ := @NontriviallyNormedField.non_trivial ℚ_[p] _
    exact ⟨algebraMap _ E a, by rw [norm_algebraMap']; exact ha⟩
  have : IsAlgClosure E (QpBar p) :=
    ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ_[p]) _⟩
  have : CharZero E := (algebraMap E (QpBar p)).charZero
  have : IsUltrametricDist E := ⟨fun _ _ _ => IsUltrametricDist.dist_triangle_max
    (algebraMap E (QpBar p) _) (algebraMap E (QpBar p) _) (algebraMap E (QpBar p) _)⟩
  obtain ⟨f, eq⟩ := scale_selmer r e g
  refine ⟨⟨?_, ?_, f, fun v => ?_⟩, eq, ?_⟩
  · exact (scale_dR (W.loc (pSpot p)) (r.loc _) (e.loc _)).mpr
      ((g.loc (pSpot p)).dRAdmissible pSpot_resChar)
  · exact scale_fixed (W.loc (pSpot p)) (r.loc _) (e.loc _)
      (LocalZero.fixed_bot g w (by decide) (pSpot p) pSpot_resChar)
  · rw [scale_h0 (W.loc v) (r.loc v) (e.loc v), LocalZero.h0_zero g w (by decide), mul_zero]
  · rw [FRep.dPlus, Fintype.sum_unique]
    exact scale_h0 (W.galRes archSpot.loc) (r.galRes _) (e.galRes _)

public theorem scaleSelmer_proved : ScaleSelmer := by
  rintro p _ V X f ι g w ⟨K, _, W, rfl, r, e⟩
  exact plain_scale r e g w

end OAI.NumberTheory.Langlands.BlochKato.TP.Solo
