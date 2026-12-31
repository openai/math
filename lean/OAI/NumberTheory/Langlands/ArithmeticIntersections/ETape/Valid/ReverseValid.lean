module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ReverseCore
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.ReverseCross
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReverseSharp
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ShortCriterion

/-!
## Primal tape by reversal
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape

open scoped Ac
open Arith

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : ETape P L}

variable (ht : t.Valid)
variable {S : Arith} {r : Reversal R S} {Q : PrimePlaces S}
  {p : Nat.Primes} {B C : Box L}

open Reversal Filter

include ht

variable (r Q)

lemma Valid.rev_neutral {w} (hw : 0 ≤ w) : ((t.rev r Q).T w).Neutral := by
  rw [rev_T]
  refine ⟨by rw [deg_bundle, (ht.neutral hw).deg, neg_zero], ?_⟩
  rintro D
  obtain ⟨X,rfl⟩ := r.cut_surjective D
  rw [d_cut, (ht.neutral hw).deg, EReal.coe_zero, sub_zero]
  exact (ht.neutral hw).nonpos _

lemma Valid.rev_ev_epic {B : Box L} {w} (hw : B.mass < w) :
    ((t.rev r Q).ev B w).Epic :=
  (r.epic_map _ _ _).mpr (ht.ev_sat hw)

lemma Valid.rev_res_epic (w) (hc : C ≤ B) :
    ((t.rev r Q).res B C w).Epic :=
  (r.epic_map _ _ _).mpr (ht.res_sat w hc)

lemma Valid.rev_full : (t.rev r Q).Full := by
  let u := t.rev r Q
  intro B
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop B.mass, eventually_ge_atTop 0] with w hw hw'
  have hk : (u.T w).d (u.evG B w).ker = ↑((u.T w).deg - (u.S B w).deg) :=
    (((u.T w).epic_iff_degree (u.S B w) _).mp (ht.rev_ev_epic r Q hw)).2
  have hz : (u.T w).deg = 0 := (ht.rev_neutral r Q hw').deg
  change 0 = (u.S B w).deg + _
  rw [hk, EReal.toReal_coe, hz, zero_sub, add_neg_cancel]

variable {r Q}

lemma Valid.rev_valid (hq : Q.Valid)
    (hr : ∀ p, r.Reflects (P.place p) (Q.place p)) :
    (t.rev r Q).Valid where
  places := hq
  mult_pos := ht.mult_pos
  neutral := ht.rev_neutral r Q
  rank hw := by rw [rev_T, rank_bundle, ht.rank hw, rev_mult]
  pos := ht.pos
  short := ht.short
  sparse := by
    rw [rev_uses, Set.compl_univ]
    exact fun _ ↦ hasSum_fintype _ |>.summable
  rankS B w := by rw [rev_S, rank_bundle, ht.rankS, rev_mult]
  res_self B w := by rw [rev_res, ht.res_self, map_aid]; rfl
  res_res w h k := by rw [rev_res, rev_res, ← r.map_seq, ht.res_res w h k, rev_res]
  ev_res h hw := by rw [rev_ev, rev_res, ← r.map_seq, ht.res_ev h hw, rev_ev]
  radT_self _ hu := by rw [rev_radT, ht.radT_self _ hu, map_aid]; rfl
  radT_trans _ hu h k := by
    rw [rev_radT, rev_radT, ← r.map_seq, ht.radT_trans _ hu h k, rev_radT]
  radT_comm _ _ hu hv hv' e := by
    rw [rev_radT, rev_radT, rev_radT, rev_radT, ← r.map_seq, ← r.map_seq,
      ht.radT_comm _ _ hu hv hv' e]
  radS_self _ _ _ := by rw [rev_radS, ht.radS_self, map_aid]; rfl
  radS_trans _ _ _ _ _ h k := by rw [rev_radS, rev_radS, ← r.map_seq, ht.radS_trans _ _ h k, rev_radS]
  radS_comm _ _ _ _ _ _ _ hv hv' e := by
    rw [rev_radS, rev_radS, rev_radS, rev_radS, ← r.map_seq, ← r.map_seq,
      ht.radS_comm _ _ _ hv hv' e]
  radS_res _ hc hw := by
    rw [rev_radS, rev_res, rev_res, rev_radS, ← r.map_seq, ← r.map_seq, ht.res_radS _ hc hw]
  radT_ev _ _ _ _ hu hw := by
    rw [rev_radT, rev_ev, rev_ev, rev_radS, ← r.map_seq, ← r.map_seq, ht.ev_radT _ _ hu hw]
  twoPrime _ _ ne hu hv e := r.bip_iso _ _ _ _ _ (ht.twoPrime ne hu hv e)
  sharp _ _ _ _ h := (hr _).sharp_map _ _ (ht.sharp _ _ h)
  lower _ _ _ _ h := (hr _).vanishesTo_map _ _ (ht.lower _ _ h)
  price := by
    obtain ⟨C,hC⟩ := ht.price
    refine ⟨C, fun B w ↦ ?_⟩
    rw [rev_S, deg_bundle]
    exact hC B w
  period hh _ _ _ _ := ht.rev_period (hr _) hh
  ev_cross _ h := (ht.good_cross (hr _) h).ev
  radS_cross _ _ h := (ht.good_cross (hr _) h).rad _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape
