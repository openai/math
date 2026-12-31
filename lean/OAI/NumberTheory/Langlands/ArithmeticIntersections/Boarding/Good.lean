module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Boarding.Load
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Color.Valid.CellSplit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Lanes
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Supermodular
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ShortDegree

/-!
# Primal cargo operations and prices
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Boarding

open scoped Ac
open Arith

variable {R : Arith}

open Filter
noncomputable section

variable {P : PrimePlaces R} {L : ℝ} {t : ETape P L}
  {F : GField} {c : t.Color F} (hc : c.Valid)
  {R' : Arith} (r : Reversal R R') (Q : PrimePlaces R')

theorem good : (load hc r Q).Good (c.rev r Q) where
  epic B s w := (r.epic_map ..).mpr (hc.rational B w s).satMono_incl
  ker B s w := by
    rw [ETape.Color.rev_cell, compl_compl]
    dsimp only [load, Ray.port, ray, ETape.rev_S]
    rw [r.map_map, ← r.cut_range, (hc.rational B w s).subbundle_map, Sb.range_incl]
  ev B s w := (r.map_seq ..).symm
  rad p B s _ _ hu := by
    dsimp only [load, Ray.port, ray]
    rw [ETape.rev_radS, ← r.map_seq, ← r.map_seq, hc.rad_incl p B s hu]
  rank B s w := by
    dsimp only [load, Ray.port, ray]
    rw [r.rank_bundle, ETape.rev_S, r.rank_bundle]
    exact hc.rank B w s
  price B s w := by
    have p := hc.price B w s
    dsimp only [load, Ray.port, ray]
    rw [r.deg_bundle]
    rwa [(hc.rational B w s).d_eq_subbundle, EReal.toReal_coe] at p
  cell_price B s w := by
    rw [ETape.Color.rev_cell]
    dsimp only [ETape.rev_S]
    rw [r.d_cut, (hc.rational B w _).d_eq_subbundle,
      ← EReal.coe_sub, EReal.toReal_coe]
    refine le_trans ?_ (hc.price B w s)
    rw [(hc.rational B w s).d_eq_subbundle, EReal.toReal_coe]
    have k := (t.S B w).d_add_d_le (c.cell B w s) (c.cell B w sᶜ)
    rw [hc.cell_compl.sup_eq_top, hc.cell_compl.inf_eq_bot, Bundle.d_top, Bundle.d_bot, add_zero,
      (hc.rational B w s).d_eq_subbundle, (hc.rational B w sᶜ).d_eq_subbundle,
      ← EReal.coe_add, EReal.coe_le_coe_iff] at k
    linarith only [k]

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Boarding
