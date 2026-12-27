module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.KummerCoeff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RealizationGm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FiniteHeightDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PeriodCoords
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Theorem
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Roots
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.AInf.Theta

/-!
# Calibration for the multiplicative group

The Lie chart carries `t⁻¹` times the Betti generator to **minus** the
standard Lie generator. We use the first-order division formula, with
the explicit bounded lifts of the roots of unity as in [`Roots`](../../Hodge/Roots.lean).
-/

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Gm

open Hodge Filter Topology
open scoped TensorProduct

variable {p : Nat.Primes} (K : Base p)

private lemma delta (x : (Gm K).pts (Jet p 2))
    (hx : (unit x).val = 1 + algebraMap _ _ (BDRPlus.t p)) :
    (Gm K).jetDelta K (dlog K).toLinearMap x = algebraMap _ _ (BDRPlus.t p) := by
  let m : Jet.tangentIdeal p :=
    ⟨algebraMap _ _ (BDRPlus.t p),
      show Jet.θ _ = 0 by rw [Jet.θ_algebraMap, BDRPlus.θ_t]⟩
  have hz : (Gm K).thetaPt K x = 0 := ext_val (by
    change Jet.θ (unit x).val = 1
    rw [hx, map_add, map_one, Jet.θ_algebraMap, BDRPlus.θ_t, add_zero])
  have he : _ = (⟨x, mem_tangentIdeal K _ x hz⟩ : (Gm K).reductionKernel _) :=
    show ((Gm K).sqLog _ (Jet.tangentIdeal_sq p)).symm (m ⊗ₜ (dlog K).symm 1) = _
    from Subtype.ext (by
      rw [sqLog_symm_tmul]
      apply ext_val
      change DualNum.evalSq _ _ m (⟨1,1⟩ : DualNumber K) = (unit x).val
      rw [DualNum.evalSq_apply, hx]
      change algebraMap _ _ (1 : K) + algebraMap _ _ (1 : K) * _ = _
      rw [map_one, one_mul])
  rw [jetDelta_eq _ _ _ hz, ← he, sqCoord_exp,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, one_smul]

private lemma bounded_lift (a : ℕ → AInf p) (ha : ∀ n, IsUnit (a n)) :
    ∃ x ∈ (Gm K).bddFamiliesOver (Jet p 2) ℕ,
      ∀ n, (unit (x n)).val = algebraMap _ _ (a n) := by
  let b := fun (c : ℕ → AInf p) =>
    (⟨fun n => algebraMap _ _ (c n), 1, fun _ => Jet.norm_ainf_le ..⟩ :
      bddArrays ℕ (Jet p 2))
  have hb : IsUnit (b a) := by
    refine isUnit_iff_exists_inv.mpr
      ⟨b (fun n => ((ha n).unit⁻¹).val), bddArrays.ext fun n => ?_⟩
    change algebraMap _ (Jet p 2) (a n) * algebraMap (AInf p) (Jet p 2) _ = _
    rw [← map_mul, IsUnit.mul_val_inv, map_one]; rfl
  exact ⟨_, ((Gm K).mem_bddFamiliesOver _).mpr ⟨unit.symm hb.unit, fun _ => rfl⟩, fun _ => rfl⟩

private lemma jet_log :
    algebraMap _ (Jet p 2) (AInf.u p) = 1 + algebraMap _ _ (BDRPlus.t p) := by
  have h := BDRPlus.log_spec (BDRPlus.θ_u p) 2
  rw [logJet_two, ← BDRPlus.t, ← BDRPlus.span_t, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton, ← Jet.eq_zero, map_sub, map_sub,
    ← IsScalarTower.algebraMap_apply, map_one, sub_eq_zero] at h
  rw [h, add_sub_cancel]

variable (v : (Gm K).Tp p)
  (hv : ∀ n, (unit ((Gm K).tpCp K v n)).val = algebraMap _ (Cp p) (zeta p n))

include hv

private lemma jet_zeta :
    (Gm K).qTate K (dlog K).toLinearMap ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] v) =
      -algebraMap _ _ (BDRPlus.t p) := by
  choose a e hθ using Jet.u_root (p := p)
  have ha (n) : IsUnit (a n) := by
    rw [← isUnit_pow_iff (pow_ne_zero n p.prop.ne_zero), e,
      ← isUnit_map_iff AInf.θ, AInf.θ_u]
    exact isUnit_one
  obtain ⟨x,hx,hux⟩ := bounded_lift K a ha
  have he n : (Gm K).thetaPt K (x n) = (Gm K).tpCp K v n := ext_val (by
    change Jet.θ (unit (x n)).val = _
    rw [hv, hux, hθ])
  obtain ⟨C,h⟩ := (Gm K).qTate_error K (dlog K).toLinearMap (fun _ => v) id x hx he
  rw [eq_neg_iff_add_eq_zero, ← norm_le_zero_iff]
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (Padic.norm_p_lt_one
    (p := p.val)) |>.const_mul C
  rw [mul_zero] at hlim
  refine ge_of_tendsto' hlim fun n => ?_
  have hz : (unit (p.val ^ n • x n)).val = 1 + algebraMap _ _ (BDRPlus.t p) := by
    rw [unit_nsmul, Units.val_pow_eq_pow_val, hux, ← map_pow, e, jet_log]
  rw [← delta K _ hz]
  exact h n

public lemma calibrate (d : DR K ((Gm K).VpRep p))
    (h : BDR.t p • d.val = Periods.pure p _ ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] v)) :
    dlog K ((Gm K).lieChart K (Tangent.mk K _ d)) = -1 := by
  obtain ⟨q,hq,hjet⟩ := (Gm K).hasDivision K (dlog K).toLinearMap
  have e := hjet ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] v)
  rw [jet_zeta K v hv, ← h, map_smul, hq, smul_eq_mul] at e
  suffices ∀ a : K, MatchesJet (BDR.t p * algebraMap _ _ a)
    (-algebraMap _ (Jet p 2) (BDRPlus.t p)) → a = -1 from this _ e
  intro a hj
  have hz : algebraMap _ (Jet p 2) (BDRPlus.t p * algebraMap _ _ a) = _ :=
    (hj.unique ⟨_, by rw [map_mul, ← IsScalarTower.algebraMap_apply]; rfl, rfl⟩).symm
  rw [eq_neg_iff_add_eq_zero, ← map_add,
    ← show _ = _ from (mul_add_one (BDRPlus.t p) (algebraMap _ _ a)),
    show BDRPlus.t p = _ from (pow_one _).symm,
    Jet.last_eq_zero, map_add, map_one] at hz
  have hm : BDRPlus.θ (algebraMap _ (BDRPlus p) a) = algebraMap _ _ a :=
    (BDRPlus.θ.restrictScalars K).commutes _
  rw [hm, ← map_one (algebraMap K (Cp p)), ← map_add,
    map_eq_zero] at hz
  exact eq_neg_iff_add_eq_zero.mpr hz

omit hv

variable (p)

/-- Tate column calibration. -/
public theorem cofLieChart_tate (x : DR (base p) ((Gm ℚ).cof.localRep p).V)
    (hx : Periods.col p x.val = fun i => (BDR.t p)⁻¹ * (cofGen i : BDR p)) :
    (Gm ℚ).cofLieChart p (Tangent.mk (base p) _ x) =
      (Gm ℚ).lieExtend ℚ_[p] ((dlog ℚ).symm (-1)) := by
  let f := ((Gm ℚ).vpCofIsoAt p p).hom
  let e : (Gm ℚ).cof.ι → ℤ_[p] := fun i => (cofGen i : ℤ_[p])
  let v : (Gm ℚ_[p]).Tp p := ((Gm ℚ).tpCofIsoAt p p).hom e
  let d := DR.map (base p) f x
  apply (dlog ℚ_[p]).injective
  rw [dlog_lieExtend, LinearEquiv.apply_symm_apply, map_neg, map_one]
  change (dlog ℚ_[p]) ((Gm ℚ_[p]).lieChart (base p)
    (Tangent.map (base p) f (Tangent.mk (base p) _ x))) = -1
  rw [Tangent.map_mk]
  refine calibrate (base p) v (fun n => ?_) d ?_
  · rw [tpCp_apply]
    change algebraMap (PadicAlgCl p) (Cp p) ((ratPlace p).prolong
      (unit ((Gm ℚ).tateCofEquiv p e n)).val) = _
    erw [(Gm ℚ).tateCofEquiv_int p cofGen]
    change algebraMap (PadicAlgCl p) (Cp p) ((ratPlace p).prolong
      (unit ((Gm ℚ).emptyMotive.endpoint (p.val ^ n) cofGen)).val) = _
    rw [endpoint_cofGen]; rfl
  · have h : BDR.t p • x.val = Periods.pure p _ (fun i => (e i : ℚ_[p])) := by
      apply Periods.col_injective p _
      rw [map_smul, hx, Periods.col_pure]
      funext i
      rw [Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ (BDR.t_ne_zero p)]
      simp [e]
    change _ • (Periods.map p f.hom) x.val = _
    rw [← map_smul, h, Periods.map_pure]
    have he : f.hom (fun i => e i) = (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] v :=
      (Gm ℚ).vpCofIsoOver_coe p (L := ℚ_[p]) (ratPlace p).prolong e
    rw [he]; rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Gm
