module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimBridge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SlopeBreak
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.UITail
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Coherent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic

/-!
# Clipping bundle representatives
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac Topology
open Filter (Tendsto)

variable {I : Type} {U : UFrame I} {R : I → Arith}
  {S T L : Arith} {s : Map T L} {p : Passage U R S}
  {A : ∀ i, (R i).Bundle} {B : S.Bundle}


open Filter

variable {x : I → ℝ}

theorem UI.breaks [∀ i, Coherent (R i)] (h : UI U A)
    (z : ∀ i, (A i).Break (x i)) :
    UI U (fun i => (z i).high) ∧ UI U (fun i => (z i).low) := by
  obtain ⟨r,hr⟩ := h.rank
  constructor
  · refine of_escape ⟨r,hr.mono (fun i hi => (z i).rankHigh.trans hi)⟩ (fun ε hε => ?_)
    obtain ⟨t,ht⟩ := (h.eventually_escape ε hε).exists
    exact ⟨t,ht.mono fun i hi => (add_le_add ((z i).plusHigh t) ((z i).negHigh _)).trans hi⟩
  · refine of_escape ⟨r,hr.mono (fun i hi => (z i).rankLow.trans hi)⟩ (fun ε hε => ?_)
    obtain ⟨t,ht⟩ := (h.eventually_escape ε hε).exists
    exact ⟨t,ht.mono fun i hi => (add_le_add ((z i).plusLow t) ((z i).negLow _)).trans hi⟩

namespace Bridge

private theorem reduce (B : S.Bundle) (h : 0 < B.rank → False) : IsZeroA B.obj :=
  S.rk_eq_zero_bundle.mp ((S.rank_iso B.iso).trans (le_antisymm (not_lt.mp h) (S.rank_nonneg _)))

variable (z : ∀ i, (A i).Break (x i))

theorem zero_high (b : Bridge p (fun i => (z i).high) B) (h : Tendsto x U.f atTop) :
    IsZeroA B.obj := by
  have := p.coherent_src
  refine reduce B fun r => ?_
  obtain ⟨y,hy⟩ := exists_gt (B.deg / B.rank)
  apply ((div_lt_iff₀ r).mp hy).not_ge
  refine le_of_tendsto_of_tendsto (b.tendsto_rank.const_mul y) b.tendsto_deg ?_
  filter_upwards [h.eventually (eventually_ge_atTop y)] with i hi
  refine (mul_le_mul_of_nonneg_right hi ((R i).rank_nonneg _)).trans (sub_nonneg.mp ?_)
  erw [(z i).peak]
  exact (A i).dPlus_nonneg _

theorem zero_low (b : Bridge p (fun i => (z i).low) B) (h : Tendsto x U.f atBot) :
    IsZeroA B.obj := by
  have := p.coherent_src
  refine reduce B fun r => ?_
  obtain ⟨y,hy⟩ := exists_lt (B.deg / B.rank)
  apply ((lt_div_iff₀ r).mp hy).not_ge
  refine le_of_tendsto_of_tendsto b.tendsto_deg (b.tendsto_rank.const_mul y) ?_
  filter_upwards [h.eventually (eventually_le_atBot y)] with i hi
  refine le_trans (sub_nonneg.mp ?_) (mul_le_mul_of_nonneg_right hi ((R i).rank_nonneg _))
  rw [(z i).valley]
  exact (A i).dNeg_nonneg _

variable (b : Bridge p A B)

include b

theorem break_low (h : Tendsto x U.f atTop) :
    Nonempty (Bridge p (fun i => (z i).low) B) := by
  have := p.coherent_src
  obtain ⟨u,v⟩ := b.ui.breaks z
  let a := p.bridge u
  let c := p.bridge v
  have e := a.mor_short b c (.of_forall fun i => (z i).short)
  have k := e.exact.monic_iff.mpr ((a.zero_high z h).eq_from _)
  exact ⟨c.via (k.isIso e.epic).iso.symm⟩

theorem break_high (h : Tendsto x U.f atBot) :
    Nonempty (Bridge p (fun i => (z i).high) B) := by
  have := p.coherent_src
  obtain ⟨u,v⟩ := b.ui.breaks z
  let a := p.bridge u
  let c := p.bridge v
  have e := a.mor_short b c (.of_forall fun i => (z i).short)
  have k := e.exact.epic_iff.mpr ((c.zero_low z h).eq_to _)
  exact ⟨a.via (e.monic.isIso k).iso⟩

theorem clip (h : Tendsto x U.f atTop) :
    ∃ M : ∀ i, (R i).Bundle,
      Nonempty (Bridge p M B) ∧
      ∀ i, (M i).rank ≤ (A i).rank ∧ (M i).dPlus (x i) = 0 ∧ (M i).dNeg (-(x i)) = 0 := by
  have := p.coherent_src
  let u i := ((A i).exists_break (x i)).some
  obtain ⟨a⟩ := b.break_low u h
  let v i := ((u i).low.exists_break (-(x i))).some

  exact ⟨_,a.break_high v (tendsto_neg_atTop_atBot.comp h),fun i =>
    ⟨(v i).rankHigh.trans (u i).rankLow,
      le_antisymm (((v i).plusHigh _).trans (u i).low_zero.le) ((v i).high.dPlus_nonneg _),
      (v i).high_zero⟩⟩

end Bridge
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
