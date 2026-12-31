module

public import OAI.NumberTheory.Langlands.BlochKato.TP.EuchreLower
public import OAI.NumberTheory.Langlands.BlochKato.LocalZero.LocalZeroAPI
public import OAI.NumberTheory.Langlands.FRep.GeomBasic
public import OAI.NumberTheory.Langlands.DualityAPI
import OAI.NumberTheory.Langlands.FRep.WeightsBasic
import OAI.NumberTheory.Langlands.FRep.SelmerScalar
import OAI.NumberTheory.Langlands.FRep.IsContinuous.FiniteCocyclesBaire
import OAI.NumberTheory.Langlands.PeriodCoeff
import OAI.NumberTheory.Langlands.FRep.PeriodBasic
import OAI.NumberTheory.Langlands.FRep.ScalarExact
import OAI.NumberTheory.Langlands.FRep.ScalarOp
import OAI.NumberTheory.Langlands.FRep.FRepOp

/-!
# Arithmetic facts for negative weight
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open FRep Module

public lemma h0_down {k l G : Type} [Field k] [Field l] [Group G] [Algebra k l]
    (X : FRep k G) (h : (X.baseChange l).h0 = 0) : X.h0 = 0 := by
  let Y : FRep k G := 1
  have hz : (Y.baseChange l).homDim (X.baseChange l) = 0 :=
    ((baseChange_one l).homDim (.refl _)).trans h
  have := finrank_zero_iff.mp hz
  exact finrank_zero_iff.mpr ⟨fun _ _ => Hom.baseChange_injective l (Subsingleton.elim _ _)⟩

variable [PeriodRings] [FiniteSelmer] [GeoAPI]

private lemma sum_formula {p : ℕ} [Fact p.Prime] :
    ∀ S [Fintype S] (X : S → FRep (QpBar p) (AbsGal ℚ)),
      (∀ s, (X s).Geometric) → (FRep.pi X).hSelmer ∅ = ∑ s, (X s).hSelmer ∅ := by
  apply Fintype.induction_empty_option
  · intro α β _ e ih X g
    let := Fintype.ofEquiv β e.symm
    rw [(pi_reindex X e).hSelmer, ih _ (fun i => g _)]
    exact e.sum_comp fun i => (X i).hSelmer ∅
  · intro X _
    have z := (@prod_zero _ _ _ _ (0 : FRep (QpBar p) (AbsGal ℚ))).hSelmer ∅
    have := geometric_zero (F := ℚ) (p := p) |>.finite_selmer ∅
    rw [hSelmer_prod] at z
    rw [(pi_empty X).hSelmer, Fintype.sum_empty]
    omega
  · intro α _ ih X g
    let h := geometric_pi_iff.mpr (fun i => g (some i))
    have := (g none).finite_selmer ∅
    have := h.finite_selmer ∅
    rw [(pi_option X).hSelmer, hSelmer_prod, ih _ (fun i => g _), Fintype.sum_option]

variable [LocalZero]

public theorem flutters_of_geom
    {p : ℕ} [Fact p.Prime] {X : FRep ℚ_[p] (AbsGal ℚ)}
    {Y : FRep (QpBar p) (AbsGal ℚ)} {ι : QpBar p ≃+* ℂ} {w : ℤ}
    (hc : X.IsContinuous) (e : (X.baseChange (QpBar p)).Iso Y)
    (hy : Y.Geometric) (hw : Y.HasWeight ι w) (n : w < 0) :
    Flutters X ∧ altitude X = Y.hSelmer ∅ := by
  have g := e.geometric_iff.mpr hy
  have w' := e.hasWeight_iff.mpr hw
  let f := (X.baseChangePair_selmerOver p (QpBar p) ∅).equiv (hc.finiteCocycles _)
  rw [← e.hSelmer]
  refine ⟨⟨?_,?_,?_, fun v => ?_⟩, finrank_baseChange.symm.trans f.finrank_eq⟩
  · exact (dRAdmissible_baseChange_iff (QpBar p)).mp
      ((g.loc (pSpot p)).dRAdmissible pSpot_resChar)
  · have h := ((X.loc (pSpot p)).baseChangeDCrisFixed (QpBar p) (pointGal p)).rank_eq
    rw [rank_baseChange, Cardinal.lift_id] at h
    rw [← Submodule.rank_eq_zero, h, Submodule.rank_eq_zero]
    exact LocalZero.fixed_bot g w' n (pSpot p) pSpot_resChar
  · have h := f.rank_eq
    rw [rank_baseChange, Cardinal.lift_id] at h
    rw [FiniteDimensional, ← rank_lt_aleph0_iff, h, rank_lt_aleph0_iff]
    exact g.finite_selmer ∅
  · exact h0_down (l := QpBar p) _ (LocalZero.h0_zero g w' n v)

public theorem wing_ocean : WingOcean := by
  intro p _ ι w X S _ A n hc e g hw
  rw [← sum_formula _ _ g]
  exact flutters_of_geom hc e (geometric_pi_iff.mpr g) (hasWeight_pi.mpr hw) n

end OAI.NumberTheory.Langlands.BlochKato.TP
