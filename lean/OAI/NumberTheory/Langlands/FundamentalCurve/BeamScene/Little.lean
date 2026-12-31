module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Zone
public import OAI.NumberTheory.Langlands.FundamentalCurve.BeamScene
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TransferAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Phase.EnergyBox
import OAI.NumberTheory.Langlands.ArithmeticIntersections.FullBox
import OAI.NumberTheory.Langlands.Profile.Weight

/-! Choosing a little bar whose slot quotient has degree per rank at most w+ε. -/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.BeamScene

open ArithmeticIntersections Arith Filter Topology Strand
open scoped NNReal

variable {B : Base} [Ambient B.R] {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] [IsCompactLie G] [Subsingleton G]
    {L : ℝ} {t : Tape B.P L} {l : t.Label G} {m : PrimeMotion B.P G}
    (h : BeamScene l m) [HaveTapeTransfer]
include h

theorem little {w r d ε : ℝ} (hw : 0 < w) (hr : 0 < r) (hd : 0 < d) (he : 0 < ε)
    (A : Zone) (ha : A.r ≤ 0) :
    ∃ c : ℝ, 0 < c ∧ c < d ∧ (A.bar G c).mass < r ∧ Good l w (A.bar G c) ∧
      B.R.deg (K l w (A.bar G c)).quot ≤ (w+ε) * (t.mult * (A.bar G c).mass) := by
  obtain ⟨n,p,-⟩ := h.speaks.phase
  let E (c : ℝ) := (l.energy (A.bar G c).signal).toReal
  have scale (c : ℝ≥0) : E c = (c : ℝ)^2 * E 1 := by
    let X := A.bar G 1
    unfold E
    rw [A.multiple G c, Profile.signal_smul]
    change (l.energy (c • X.signal.toFun)).toReal = _
    rw [p.isEnergy.smul X.signal.isSignal X.signal.nonneg c, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.coe_toReal]
  have small (b : ℝ) (hb : 0 < b) (k : ℝ) : ∀ᶠ c : ℝ in 𝓝 0, c*k < b :=
    (continuous_id.mul continuous_const).continuousAt.eventually (gt_mem_nhds (by simpa using hb))
  obtain ⟨c,hc,cd,sm,sm',cc⟩ := ((frequently_gt_nhds (0:ℝ)).and_eventually
    ((eventually_lt_nhds hd).and ((small _ hr A.span).and ((small _ hw A.span).and
      (small _ (mul_pos he A.pos) (E 1)))))).exists
  rw [← A.mass G hc.le] at sm sm'
  have g : Good l w (A.bar G c) := ⟨h.prep.step (A.step G hc.le),sm'⟩
  refine ⟨c,hc,cd,sm,g,?_⟩
  have k := p.height_energy g.regular sm'
  rw [Tape.Label.height_toReal p.tape hw.le, (h.rat g).d_eq, EReal.toReal_coe] at k
  have e : -(B.R.deg (K l w (A.bar G c)).obj) = B.R.deg (K l w (A.bar G c)).quot :=
    neg_eq_of_add_eq_zero_right ((B.R.deg_exact (K l w (A.bar G c)).short).symm.trans (h.neutral hw.le).deg)
  rw [mul_left_comm, mul_comm t.mult, ← e, ← div_le_iff₀ h.toOrbitScene.mult_pos]
  refine k.trans_le ?_
  rw [add_mul]
  refine add_le_add (mul_le_mul (sub_le_self _ (Profile.mass_nonneg _))
    (A.moment G hc.le ha) (Profile.moment_nonneg _) hw.le) ?_
  rw [A.mass G hc.le, mul_left_comm ε]
  refine (show E c = _ from scale ⟨c,hc.le⟩).trans_le ?_
  change c^2 * E 1 ≤ _
  rw [sq, mul_assoc]
  exact mul_le_mul_of_nonneg_left cc.le hc.le

end OAI.NumberTheory.Langlands.FundamentalCurve.BeamScene
