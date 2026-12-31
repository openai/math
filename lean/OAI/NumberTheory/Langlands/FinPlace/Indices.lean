module

public import OAI.NumberTheory.Langlands.FinPlace.Relative
public import OAI.NumberTheory.Langlands.Place.Map
public import OAI.NumberTheory.Langlands.RingHom.Explicit
public import OAI.NumberTheory.Langlands.PadicIndices
import OAI.NumberTheory.Langlands.FinPlace.Residue
import OAI.NumberTheory.Langlands.LocalFieldFundamentalIdentity

/-! Comparison of ramification indices, residue degrees and local degrees. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.FinPlace

open Langlands

open scoped Langlands.Place.CompAlgebra

variable {K : Type} [Field K] [NumberField K]

section

variable {L : Type} [Field L] [NumberField L] [Algebra K L]
  {v : FinPlace K} {w : FinPlace L}

lemma ramIndex_comp (h : w.restrict (algebraMap K L) = v) :
    ramIndex v.Comp w.Comp = w.ramIdx K := by
  let : Fact _ := ⟨h⟩
  have hp : v.p = w.p := by rw [← h, p_restrict]
  apply Nat.eq_of_mul_eq_mul_left v.absRamIdx_pos
  rw [absRamIdx_mul h, mul_comm]
  have e := (ord_algebraMap v.Comp w.Comp v.p.val).symm
  rw [v.ord_comp_p, map_natCast (algebraMap v.Comp w.Comp), hp, w.ord_comp_p] at e
  simp only [← WithTop.coe_natCast, ← WithTop.coe_nsmul,
    WithTop.coe_eq_coe, nsmul_eq_mul] at e
  exact_mod_cast e

lemma resDegree_comp (h : w.restrict (algebraMap K L) = v) :
    resDegree v.Comp w.Comp = w.inertiaDeg K := by
  rw [resDegree, resCard_comp, resCard_comp, ← q_pow_inertiaDeg h,
    Nat.log_pow v.one_lt_q]

lemma finrank_comp (v : FinPlace K) (w : FinPlace L)
    [h : Fact (w.restrict (algebraMap K L) = v)] :
    Module.finrank v.Comp w.Comp = w.ramIdx K * w.inertiaDeg K := by
  rw [← ramIndex_mul_resDegree, ramIndex_comp h.out, resDegree_comp h.out]

lemma degree_map (h : w.restrict (algebraMap K L) = v) :
    (Place.map (algebraMap K L) (show w.toPlace.restrict _ = v.toPlace from
      congrArg Place.finite h)).degree = w.ramIdx K * w.inertiaDeg K := by
  let : Fact _ := ⟨h⟩
  change (algebraMap v.Comp w.Comp).degree = _
  rw [RingHom.degree_algebraMap, finrank_comp]

end

variable (v : FinPlace K) (p : ℕ) [Fact p.Prime] [h : Fact (v.p.val = p)]

lemma ramIndex_padic_comp :
    ramIndex ℚ_[p] v.Comp = v.absRamIdx := by
  have e := v.ord_comp_p
  rw [h.out, ord_p] at e
  exact_mod_cast e

lemma resDegree_padic_comp :
    resDegree ℚ_[p] v.Comp = v.resDeg := by
  rw [resDegree, resCard_padic, resCard_comp, ← h.out, q_eq, Nat.log_pow v.p.property.one_lt]

lemma absDegree_comp : absDegree v.Comp = v.absRamIdx * v.resDeg := by
  rw [absDegree_eq_padic_finrank v.p.val, ← ramIndex_mul_resDegree, ramIndex_padic_comp,
    resDegree_padic_comp]

end OAI.NumberTheory.Langlands.FinPlace
