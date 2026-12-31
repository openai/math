module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.EpochWire.Criteria
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Epoch.Source
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Outcome.Image
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Thin

/-! # Arithmetic slots in the stabilized space -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Epoch

open Packet Filter
open scoped ENNReal Topology

variable {R : Arith} {P : PrimePlaces R}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

/-- Arithmetic seed slots, on designated wires of the bank. -/
structure Seed (B : Wires R) (m : PrimeMotion P G) where
  slot (n : ℕ) : Profile G → (B.bundle (.inl n)).Cut
  good (n : ℕ) : EpochWire.Good ⟨_, slot n⟩ m (levelWidth n)

namespace Seed

variable {B : Wires R} {m : PrimeMotion P G}
    (E : Seed B m) (O : Outcome B)

@[instance_reducible]
def wire (p : Pack) : EpochWire R G :=
  ⟨B.bundle p.wire.tag, E.slot p.level⟩

theorem wire_good (p : Pack) : (E.wire p).Good m p.size := E.good p.level

def fee (p : Pack) (c : Cell G) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ t : ℝ, ∃ y,
    O.image p.wire ((E.wire p).shift t (c.strip a)) ≤ y ∧
    p.size * O.space.len y ≤ (c.strip a).mass + a * ε ∧
    (O.gauge.rescale (Real.exp (-t))) y ≤ ENNReal.ofReal ((c.strip a).moment + a * ε)

private theorem gauge_image_le (w : Wire) (x : (B.bundle w.tag).Cut) {t r : ℝ}
    (h : -(B.bundle w.tag).d x ≤ (((B.bundle w.tag).rank * Real.exp t * r : ℝ) : EReal)) :
    (O.gauge.rescale (Real.exp (-t))) (O.image w x) ≤ ENNReal.ofReal r := by
  let b := (B.bundle w.tag).rank
  have hb : 0 < b := B.pos w.tag
  have hx : (B.bundle w.tag).height x ≤ ENNReal.ofReal (b * Real.exp t * r) := by
    exact EReal.toENNReal_le_toENNReal h
  rw [Space.Gauge.rescale_val, O.gauge_image, ← mul_div_assoc]
  apply ENNReal.div_le_of_le_mul
  refine le_trans (mul_le_mul' le_rfl hx) ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, Real.exp_neg,
    show (Real.exp t)⁻¹ * (b * Real.exp t * r) = b * r by
      field_simp,
    ENNReal.ofReal_mul hb.le]
  exact (mul_comm ..).le

theorem fine_fee (p : Pack) : Cell.Fine (E.fee O p) := by
  have ht := (E.wire_good p).tiny
  rw [EpochWire.Tiny, Cell.fine_iff] at ht
  rw [Cell.fine_iff]
  refine fun z => (ht z).mono ?_
  intro c h ε hε
  filter_upwards [h ε hε] with a ha t
  obtain ⟨x, hx, hr, hg⟩ := ha t
  refine ⟨O.image p.wire x, O.image_mono _ hx, ?_, gauge_image_le O _ x hg⟩
  rw [O.len_image, ← mul_div_assoc, div_le_iff₀ (B.pos _)]
  exact hr.trans (mul_comm ..).le

theorem cheap (p : Pack) (f : Profile G) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ t : ℝ, ∃ y,
      dist (O.image p.wire ((E.wire p).shift t f)) y ≤ ε ∧
      (O.gauge.rescale (Real.exp (-t))) y ≤ ENNReal.ofReal C := by
  let b := (B.bundle p.wire.tag).rank
  have hb : 0 < b := B.pos _
  obtain ⟨C,h⟩ := (E.wire_good p).cheap f _ (mul_pos hε hb)
  refine ⟨C / b, fun t => ?_⟩
  obtain ⟨x, hd, hg⟩ := h t
  refine ⟨O.image p.wire x, ?_, gauge_image_le O _ x ?_⟩
  · rw [dist_comm, O.dist_image, div_le_iff₀ hb, dist_eq_rdist, rdist_eq]
    exact hd
  · rw [show (B.bundle p.wire.tag).rank = b from rfl,
        show b * Real.exp t * (C / b) = C * Real.exp t by field_simp]
    exact hg

@[instance_reducible]
def source : Source G O.space where
  slot p f := O.image p.wire ((E.wire p).slot f)
  gauge := O.gauge
  good p a c := ((E.wire_good p).close a).choose c ∧ E.fee O p c
  slot_sup p f g := by rw [(E.wire_good p).slot_sup, O.image_sup]
  slot_len p f := by
    rw [O.len_image]
    change p.size * (R.rank ((E.wire p).slot f).obj / (E.wire p).bundle.rank) = _
    rw [(E.wire_good p).slot_rank, mul_div_cancel_left₀ _ (E.wire_good p).rank_pos.ne',
        mul_min_of_nonneg _ _ p.size_pos.le, mul_one,
        mul_div_cancel₀ _ p.size_pos.ne']
  slot_smul g p f := (O.smul_image g p.wire _).symm
  fine p a := by
    rw [Cell.fine_iff]
    exact fun z => (((E.wire_good p).close a).choose_spec.1.eventually z).and
      ((E.fine_fee O p).eventually z)
  cheap := E.cheap O
  fee _ _ hc := hc.2

theorem source_slot (p : Pack) (f) :
    (E.source O).slot p f = O.image p.wire (E.slot p.level f) := rfl

end Seed

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Epoch
