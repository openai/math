module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.EpochWire.Criteria
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.Valid.MotionValid
public import OAI.NumberTheory.Langlands.Port.PortObserve
import OAI.NumberTheory.Langlands.ArithPortBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CellOps

/-! # Plugging an epoch wire into a neutral bundle -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.EpochWire

open Filter Packet

variable {R : Arith} {B : R.Bundle} {G : Type} [TopologicalSpace G] [MeasurableSpace G]

/-- Transport through a bundle port. -/
@[implicit_reducible]
def plug (Q : EpochWire R G) (p : BPort Q.bundle B) : EpochWire R G :=
  ⟨B, fun f => p.cut (Q.slot f)⟩

variable [Group G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G]
  [Port.Observe] [R.Ambient] {Q : EpochWire R G}
  {P : PrimePlaces R} {m : PrimeMotion P G} {w : ℝ}

theorem Budget.plug {b : Cell G} {d : ℝ} {X Y : ℝ → ℝ → Q.bundle.Cut}
    (h : Q.Budget m b d X Y) (p : BPort Q.bundle B) (ha : 0 < Q.bundle.rank) (hm : m.Valid) :
    (Q.plug p).Budget m b d (fun n t => p.cut (X n t)) (fun n t => p.cut (Y n t)) := by
  obtain ⟨C, h⟩ := h
  refine ⟨(B.rank / Q.bundle.rank) * C, ?_⟩
  filter_upwards [h] with n hn q hq t
  let := hm.places.spec hq
  rw [mul_assoc]
  refine (p.eval_gap_cut ha _ _ _ _ _ _).le.trans ?_
  exact mul_le_mul_of_nonneg_left (hn q hq t) (div_nonneg (R.rank_nonneg _) ha.le)

theorem Ready.plug (h : Q.Ready w) (p : BPort Q.bundle B) (hB : B.Neutral)
    (hb : 0 < B.rank) : (Q.plug p).Ready w := by
  let r := B.rank / Q.bundle.rank
  have hr : 0 < r := div_pos hb h.rank_pos
  have hb' : r * Q.bundle.rank = B.rank := div_mul_cancel₀ _ h.rank_pos.ne'
  have shift_eq (f : Profile G) (t : ℝ) :
      (Q.plug p).shift t f = p.cut (Q.shift t f) := rfl
  have cost {C : ℝ} {Y : Q.bundle.Cut} (hY : -Q.bundle.d Y ≤ C) :
      -B.d (p.cut Y) ≤ ((r * C : ℝ) : EReal) := by
    rw [p.d_cut h.neutral hB hb, ← mul_neg, EReal.coe_mul]
    exact mul_le_mul_of_nonneg_left hY (EReal.coe_nonneg.mpr hr.le)
  refine ⟨hB, hb, h.width_pos, fun f => ?_, fun f g => ?_, ?_, ?_⟩
  · rw [show (Q.plug p).slot f = p.cut (Q.slot f) from rfl, p.rank_cut h.rank_pos,
        h.slot_rank, ← mul_assoc]
    exact congrArg (· * _) hb'
  · exact (congrArg p.cut (h.slot_sup ..)).trans (p.cut_sup ..)
  · intro f ε hε
    obtain ⟨C, hC⟩ := h.cheap f (ε / r) (div_pos hε hr)
    refine ⟨r * C, fun t => ?_⟩
    obtain ⟨Y, he, hc⟩ := hC t
    refine ⟨p.cut Y, ?_, by rw [mul_assoc]; exact cost hc⟩
    rw [shift_eq, ← p.cut_sup, ← p.cut_inf, p.rank_cut h.rank_pos, p.rank_cut h.rank_pos, ← mul_sub]
    exact (le_div_iff₀' hr).mp he
  · have ht := h.tiny
    rw [Tiny, Cell.fine_iff] at ht ⊢
    intro x
    filter_upwards [ht x] with c hc ε hε
    filter_upwards [hc ε hε] with a ha t
    obtain ⟨Y, hs, hY, hcost⟩ := ha t
    refine ⟨p.cut Y, p.cut_mono hs, ?_, ?_⟩
    · rw [p.rank_cut h.rank_pos, mul_left_comm]
      refine (mul_le_mul_of_nonneg_left hY hr.le).trans ?_
      rw [← mul_assoc, hb']
      exact le_rfl
    · refine (cost hcost).trans ?_
      rw [← mul_assoc, ← mul_assoc, hb']
      exact le_rfl

theorem Good.plug (h : Q.Good m w) (p : BPort Q.bundle B) (hB : B.Neutral)
    (hb : 0 < B.rank) (hm : m.Valid) :
    (Q.plug p).Good m w := by
  refine ⟨h.toReady.plug p hB hb, fun M => ?_⟩
  obtain ⟨adm, hf, hb⟩ := h.close M
  refine ⟨adm, hf, ?_⟩
  intro x y hx hy ax ay b d hd
  obtain ⟨hearly, hlate⟩ := hb x y hx hy ax ay b d hd
  exact ⟨fun ha => (hearly ha).plug p h.rank_pos hm, fun ha => (hlate ha).plug p h.rank_pos hm⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.EpochWire
