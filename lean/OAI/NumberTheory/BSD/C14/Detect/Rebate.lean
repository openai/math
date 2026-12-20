module

public import OAI.NumberTheory.BSD.C14.Cost.Defs
public import OAI.NumberTheory.BSD.C03.Slope.Conv
public import OAI.NumberTheory.BSD.C03.Ops
import OAI.NumberTheory.BSD.C03.DetIneq
import OAI.NumberTheory.BSD.C03.Slope.Law
import OAI.NumberTheory.RankCircuits.Cash

noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.C14.Detect

open ShaFiniteness Stage Obj HeckeWeil.AR OrderDual
open scoped HeckeWeil.AR.DualLen

variable {A : AC} {B C : A.Bundle}

private lemma injection (f : B ⟶ᵦ C) (hi : Function.Injective f.fiber)
    (h : C.SlopesGE 0) {x : ℝ} (hx : 0 ≤ x) :
    C.put x ≤ B.put x + x * (C.rank - B.rank) := by
  refine C.put_le fun U hU => ?_
  have hlen : len (f.fiber.comap U) ≤ len U := by
    rw [← Hom.len_map_of_injective hi, Hom.map_comap]
    exact len_mono inf_le_right
  have det := f.det_ineq B.good_top hU
  rw [B.price_top, top_inf_eq] at det
  have pay := h.le_mass_sub ((B.good_top.map f).sup hU)
  cash only [pay,det,B.le_put (hU.comap f) x,hx,hlen]

private lemma put_sub (neutral : C.Neutral) {L : C.DCut} (hL : C.DGood L) :
    (C.sub _ hL.good).put 0 = C.fee L := by
  have h := (C.incl _ hL.good).integral.slopesLE
    (ofDual L).incl_injective neutral.slopesLE
  rw [AC.Bundle.put_eq, h.call_eq, zero_mul, add_zero, C.mass_sub, C.price_ofDual,
    neutral.1]
  ring

variable [A.Tensor]

private lemma lift_lower [A.TorsionComplete] (v : A.Place) {T r : ℝ}
    (neutral : C.Neutral) (hT : 0 ≤ T) (hr : 0 ≤ r) (hr' : r ≤ 1)
    {X K : (v.RL T C).DCut} (le : X ≤ K) (m : ℝ)
    (low : ∀ J, C.DGood J →
      r * T * len J ≤ (C.fee J + gap (v.dspec T C J) K) + m) :
    r * len X ≤ liftQuote v T C X + m := by
  rw [← sub_le_iff_le_add]
  refine le_liftQuote v T C (fun J hJ => ?_)
  let Y := v.dspec T C J
  have len_le : len X - len Y ≤ gap X Y := by
    rw [gap_eq]
    exact sub_le_sub le_rfl (len_mono inf_le_right)
  rw [show len Y = T * len J by rw [show Y = _ from rfl, v.len_dspec, max_eq_left hT]] at len_le
  rw [dist_eq_d1,d1]
  cash only [hr,hr',len_le,gap_nonneg X Y,low J hJ,
    neutral.fee_nonneg hJ,gap_anti_right Y le]

/-- Peel mechanism, `P` the bundle we're trying to locate a cheap cut in,
`W` a modification of `C` penalizing leakage outside specialization of `H`.
`D` the spectator and `L` the floor. -/
public theorem peel_test [A.Ambient] (v : A.Place) {T r c : ℝ}
    (hT : 0 < T) (hr : 0 < r) (hr' : r ≤ 1) (hc : 0 < c)
    (neutral : C.Neutral) (vol : 0 < C.rank)
    (P W D : A.Bundle)
    (rank : C.rank = P.rank * D.rank) (same : W.rank = C.rank)
    (H : C.DCut)
    (mods : W.SlopesGE 0)
    (low : ∀ J, C.DGood J → r * T * len J ≤
      (C.fee J + gap (v.dspec T C J) (v.dspec T C H)) + W.put (r*T))
    (dn : D.Neutral) {L : D.DCut} (hL : D.DGood L)
    (hfee : D.fee L ≤ r*c/4 * T * D.rank)
    (large : P.rank * len L + c * C.rank ≤ len H)
    (cheap : liftPrice v T C H < r*c/4)
    (f : P ⊗ᵦ D.sub _ hL.good ⟶ᵦ W) (hi : Function.Injective f.fiber) :
    ¬ P.SlopesGE (r*T) := by
  intro bad
  have lb := lift_lower v neutral hT.le hr.le hr' le_rfl _ low
  rw [v.len_dspec, max_eq_left hT.le, ← mul_liftCost v hT vol, ← liftPrice] at lb
  have ub := injection f hi mods (mul_pos hr hT).le
  have tensor := P.put_tens_le (D.sub _ hL.good) (r*T) 0
  rw [add_zero, bad.put_eq, put_sub dn hL, zero_mul, zero_add] at tensor
  rw [same,rank,P.rank_tens,D.rank_sub, ← mul_sub] at ub
  change _ ≤ _ + r*T * (P.rank * len L) at ub
  rw [rank] at lb vol large
  cash only [lb,ub,tensor,hT,hr,hc,vol,large,cheap,hfee,P.rank_nonneg]

end OAI.NumberTheory.BSD.C14.Detect
