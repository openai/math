module

public import OAI.AlgebraicGeometry.ZilberPink.Lengths.UniformCover
import all OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.LengthEstimates
import OAI.NumberTheory.Transcendence.PeriodBounds.Arena.CalculusProofs

/-!
# One length synchronization

Uses OAI.NumberTheory.Transcendence Current.LengthProof and similar Ticket comparison as Tail.Feeder.

-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Lengths
open OAI.NumberTheory.Transcendence
open scoped OAI.Analysis.Harmonic

open PeriodBounds HodgeBounds DiagramBounds FourierGates VolumeComparison PriceSelection Groups Grid Transport Filter Arena
open OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice
open scoped OAI.NumberTheory.Transcendence.Schanuel

variable {I : Type} {L : Leaf I} {d : PacketField L} {k : ℝ}

namespace Call

def charge (b : Call d k) (α β₀ C : ℝ) :=
  b.P.fare b.t b.c.M C * k ^ (1 + α - 2*β₀)

private def Agrees (b : Call d k) (q : Probe b.m.Y) (β C : ℝ) : Set (SampleChoice d k) :=
  { H | ∀ r r' : b.RealizationData β C H,
      |r.sought q - r'.sought q| ≤ 100 * b.P.ε }

variable {b : Call d k} {α β₀ β C : ℝ}
    (v : b.Valid) (pay : b.Paid α β) (lo : β₀ ≤ β) (hi : β ≤ 1) (hc : 1 ≤ C)
include v pay lo hi hc

private lemma agreement (q : Probe b.m.Y) :
    HasCostBound (b.charge α β₀ C) (Agrees b q β C) := by
  obtain ⟨job,hj,near⟩ := window v q pay hi hc
  choose t ht tight using fun n =>
    uniform_recovery hc b.P.clip_pos v.good.ε_pos v.big (samplingFilter d) (hj n).1 hi (hj n).2
  refine ⟨t, fun n => (ht n).weaken ?_, ?_⟩
  · rw [(hj n).1]
    change _ / L.δ ≤ _
    have hk := zero_lt_one.trans v.one
    have pos := L.pos
    refine le_trans (b := b.charge α β C) (le_of_eq ?_)
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le v.one.le (by linarith))
        (v.good.totalCharge_nonneg _ _ (zero_lt_one.trans_le hc)))

    rw [charge,Real.rpow_sub hk,two_mul,Real.rpow_add hk, Real.rpow_add hk,Real.rpow_one]
    unfold rank Settings.fare
    field_simp
  · intro H pass r r'
    obtain ⟨n,cleared,h₁,h₂⟩ := (pass.and_eventually ((near H r).and (near H r'))).exists
    exact tight n _ _ (h₁ _ cleared) (h₂ _ cleared)

open LimitLength

lemma transaction :
    HasCostBound (2 * b.charge α β₀ C) (b.Common β C) := by
  have := OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds
  obtain ⟨f⟩ := finer b.m.measure
  let q : Probe b.m.Y := ⟨_, _, f.e, f.chart⟩
  let p : Probe b.m.Y := ⟨_, _, b.m.measure.left, b.m.measure.good_left⟩
  obtain ⟨t, h, ht⟩ := (agreement v pay lo hi hc q).inter (agreement v pay lo hi hc p)
  rw [two_mul]
  refine ⟨t,h,?_⟩
  intro H pass r r'
  have cap (w : b.RealizationData β C H) := w.disk.caps _ (specDom_zero _)
  have bound (u : Probe b.m.Y) (hu : H ∈ Agrees b u β C) :
      |probe u.e (r.y 0) b.P.heat - probe u.e (r'.y 0) b.P.heat| ≤
      100 * b.P.ε * √(Real.log k) := by
    rw [← div_le_iff₀ (Real.sqrt_pos.mpr v.log),
      ← abs_of_nonneg (Real.sqrt_nonneg _), ← abs_div, sub_div]
    exact hu r r'
  unfold RealizationData.cost Diagram.cost
  rw [← sub_div,div_le_iff₀ v.log]
  have he := v.good.ε_pos
  exact LimitLength.compare v.good.heat_pos (by positivity) v.good.funded
    b.m.measure f v.log v.width_le (cap r) (cap r') r.error r'.error
    (bound q (ht H pass).1) (bound p (ht H pass).2)

end Call
end OAI.AlgebraicGeometry.ZilberPink.Lengths
