module

public import OAI.NumberTheory.Langlands.BlochKato.World.Aligned
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TransferAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Energization
public import OAI.NumberTheory.Langlands.Port.PortObserve
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalDegree
import OAI.NumberTheory.Langlands.ReversalNeutral

/-! # Transfer of world packet energy to the RF tape -/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.World

open ArithmeticIntersections Packet
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  [E.R.Ambient] [Port.Observe]
  {s : Stock E.R} {W : World C k B E r s}
  {h : ℝ → Profile (C.G k) → ℝ≥0∞} {D : (TimeGroup (C.G k) → ℝ) → ℝ≥0∞}

theorem Aligned.height_eq_pack (v : W.Aligned) (e : W.stage.Energized h D)
    (p : Pack) (f : Profile (C.G k)) :
    h p.size f = W.P.label.source.height p.size f := by
  erw [← e.slot_eq 0 p, ← v.active p, W.full.realizes.gauge_putCut]
  rw [KernelSource.height_of_nonneg _ p.size_pos.le]
  have l := v.projector.phase.tape
  have nt := l.neutral p.size_pos.le
  let q : BPort (r.bundle (W.P.t.T p.size)) (W.bank.bundle (.inl p.level)) := W.rf p.level
  change ENNReal.ofReal p.size * (W.bank.bundle (.inl p.level)).height
    (q.cut (r.cut (W.P.label.kernel p.size f))) = _
  rw [q.height_cut (r.neutral nt) (W.bank.neutral _) (W.bank.pos _),
    W.full.rank_bundle, r.rank_bundle, l.rank p.size_pos.le,
    Arith.Bundle.height, r.d_cut, nt.deg]
  rw [EReal.coe_zero, sub_zero, ← mul_assoc, ← ENNReal.ofReal_mul p.size_pos.le]
  have eq : p.size * (1 / (W.P.t.mult * p.size)) = 1 / W.P.t.mult := by
    rw [← mul_div_assoc, mul_comm p.size 1, mul_div_mul_right _ _ p.size_pos.ne']
  rw [eq, ENNReal.ofReal_div_of_pos l.mult_pos, ENNReal.ofReal_one, div_eq_mul_inv, one_mul, mul_comm]
  rfl

variable [B.R.Ambient] [HaveTapeTransfer]

theorem Aligned.energy_eq (v : W.Aligned) (e : W.stage.Energized h D)
    (f : Profile (C.G k)) : D f.signal = W.P.label.energy f.signal := by
  obtain ⟨n,g⟩ := exists_nat_gt f.mass
  let p : Pack := ⟨n+1, default⟩
  have l : f.mass < p.size := by
    change f.mass < ((n+1 : ℕ) : ℝ)
    exact lt_trans g (by exact_mod_cast n.lt_succ_self)
  have hh := v.height_eq_pack e p f
  rw [e.affine _ _ l, v.projector.phase.affine _ _ l] at hh
  exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).mp hh

theorem Aligned.affine (v : W.Aligned) (e : W.stage.Energized h D) :
    HasAffineHeight h W.P.label.energy := by
  intro f w hw
  rw [e.affine _ _ hw, energyHeight, energyHeight, v.energy_eq e f]

end OAI.NumberTheory.Langlands.BlochKato.World
