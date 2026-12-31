module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Gauge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TotalOn

import OAI.NumberTheory.Langlands.FundamentalCurve.Gauge.Between.GaugeCross
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SizeMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SizeBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.TotalZero
import OAI.NumberTheory.Langlands.FundamentalCurve.Gauge.GaugeIneq
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalBounds

/-!
# Peeling off an auxiliary place

To calibrate at v we need gauges whose degree is spent there. Suppose instead
that some degree also falls at w, with bounded depth. We can subtract it if
we already have good gauges at w. This lets us use braid calibrators at
both primes and infinity, despite the Archimedean tail at primes.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Gauge

open ArithmeticIntersections Arith
open scoped Ac

variable {R S : Arith}

/-- Gauge spends at v,w jointly; with desired behavior at v and bounded at w. -/
public structure Two (g : Gauge R) (i : TMap R S) (v w : S.Place) (s t d : ℝ) : Prop where
  spends : v.total (i.c g.U.quot) + w.total (i.c g.U.quot) = S.deg (i.c g.U.quot)
  between (e : v.Eval) : g.Between i e s t
  upper (f : w.Eval) : f.Done (i.c g.U.quot) d

variable (g h : Gauge R)

def peelMap : Mor (g.B.obj ⊗ₒ h.U.obj) (g.U.quot ⊗ₒ h.B.obj) :=
  (g.U.proj ▷ₐ _) ≫ₐ (_ ◁ₐ h.U.incl)

lemma rank_eq : R.rk g.B.obj = g.B.rank := R.rank_iso g.B.iso

lemma rank_u : R.rk h.U.obj = h.B.rank := by
  have e := R.rk_exact h.U.short
  rw [IsTorsion.rk_eq h.U.quot, add_zero, rank_eq] at e
  exact e.symm

/-- Gauge from g with the h slice subtracted. -/
public def peel : Gauge R where
  B := Bundle.of _
  U := (peelMap g h).ker
  pos := by
    change 0 < R.rk _
    rw [R.rk_tensor, rank_eq, rank_u]
    exact mul_pos g.pos h.pos
  torsion := IsTorsion.of_iso (peelMap g h).quotKerIsoRange

lemma rank_peel : (g.peel h).B.rank = g.B.rank * h.B.rank := by
  change R.rk (g.B.obj ⊗ₒ h.U.obj) = _
  rw [R.rk_tensor, rank_eq, rank_u]

def peelIso : IsoA (g.peel h).U.quot (h.probe g.U.quot) :=
  (peelMap g h).quotKerIsoRange.trans (.ofEq (by
    have he : (g.U.proj ▷ₐ h.U.obj).Epic := (R.rightExact_right _).map_epic g.U.short.epic
    rw [peelMap, he.range_seq]
    exact congrArg Sb.obj
      ((R.rightExact_left g.U.quot h.U.short.exact h.U.short.epic).1.range)))

variable {g h} {i : TMap R S} (hr : ∀ A, S.rank (i.g A) = R.rank A)
include hr

lemma tor (k : Gauge R) : IsTorsion (i.c k.U.quot) :=
  S.rk_eq_zero.mp ((S.rank_iso (i.fiber.app _)).trans
    ((hr _).trans (IsTorsion.rk_eq _)))

variable [TotalOnKit S] [SlopeTensor S]
    {v w : S.Place} {s t d l m : ℝ}

omit [SlopeTensor S] in
/-- At any other place a tight gauge has zero depth. -/
public theorem Tight.other (hh : h.Tight i w l m) (hvw : v.Coprime w)
    (e : v.Eval) : e.Done (i.c h.U.quot) 0 := by
  have := tor hr h
  have ht := Place.total_add_le_deg hvw (i.c h.U.quot)
  rw [hh.spends] at ht
  exact (v.total_zero_iff _).mp
    (le_antisymm (by linarith) (v.isBoundedSize_total.nonneg _)) e

omit [TotalOnKit S] in
lemma peel_between {e : v.Eval} (hg : g.Between i e s t)
    (he : e.Done (i.c h.U.quot) 0) :
    (g.peel h).Between i e s t := by
  have hh : h.Between i e 0 0 := ⟨by simp; exact e.trace_of_nonpos _ le_rfl, he⟩
  have hl := (hh.done_tensor g.U.quot).loss
  have heq (a) : e.trace (i.c (g.peel h).U.quot) a =
      h.B.rank * e.trace (i.c g.U.quot) a := by
    have h0 : e.trace (i.c (g.U.quot ⊗ₒ h.U.quot)) a = 0 := by
      have hb := e.trace_le_loss (i.c (g.U.quot ⊗ₒ h.U.quot)) a
      rw [hl, e.trace_of_nonpos _ (show (0 : ℝ) ≤ 0 by rfl),
        ENNReal.ofReal_le_ofReal_iff le_rfl] at hb
      exact le_antisymm hb (e.trace_nonneg ..)
    rw [e.trace_iso (i.c.iso (g.peelIso h)), ← eval_trace_tensor_bundle hr]
    have hs := i.exactC (short h g.U.quot)
    exact le_antisymm (e.trace_le_of_monic hs.monic _)
      (by simpa only [probe, h0, add_zero] using e.trace_short hs a)
  constructor
  · rw [heq, hg.lower, rank_peel, ← mul_assoc, mul_comm h.B.rank]
  · apply iSup_le
    intro a
    rw [heq, heq, ENNReal.ofReal_mul h.pos.le, ENNReal.ofReal_mul h.pos.le]
    exact mul_le_mul' le_rfl ((e.trace_le_loss ..).trans hg.upper)

public theorem Two.peel (hg : g.Two i v w s t d) (hh : h.Tight i w l m)
    (hvw : v.Coprime w) (hl : 0 ≤ l) (hdl : d ≤ l) :
    (g.peel h).Tight i v s t := by
  refine ⟨?_, fun e => peel_between hr (hg.between e) (hh.other hr hvw e)⟩
  have := tor hr (g.peel h)
  have hz : w.total (i.c (g.peel h).U.quot) = 0 := by
    rw [w.total_zero_iff]
    intro f
    have hb : g.Between i f 0 d := ⟨by simp; exact f.trace_of_nonpos _ le_rfl, hg.upper f⟩
    rw [f.done_iff, f.slope_iso (i.c.iso (g.peelIso h))]
    exact le_antisymm ((hh.between f).probe_le_zero hr hb hl hdl) (f.slope_nonneg ..)
  let r := (S.deg - v.total - w.total) ∘ i.c
  have hr' : IsTorsionSize r :=
    (v.isBoundedSize_total.compl.sub w.isBoundedSize_total.toIsTorsionSize
      (fun X _ => le_sub_iff_add_le'.mpr (Place.total_add_le_deg hvw X))).toIsTorsionSize.compTMap i hr
  have hr0 : r g.U.quot = 0 := sub_eq_zero.mpr (sub_eq_iff_eq_add'.mpr hg.spends.symm)
  have hrp : r (g.peel h).U.quot = 0 := by
    rw [hr'.iso (g.peelIso h), probe]
    apply le_antisymm _ (hr'.nonneg _)
    exact (hr'.le_of_monic (short h g.U.quot).monic).trans_eq
      (by rw [hr'.tensor_right, hr0, mul_zero])
  unfold Spends
  symm
  simpa [r, hz, sub_eq_zero] using hrp

end OAI.NumberTheory.Langlands.FundamentalCurve.Gauge
