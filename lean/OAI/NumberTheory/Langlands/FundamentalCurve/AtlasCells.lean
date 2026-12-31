module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ProductAtlasAxes
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModesAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TransferAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveMesh.Mesh
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProjBasic
import OAI.NumberTheory.Langlands.BaseAmbient
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Phase.EnergyBox
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SlotPrice
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.Bars
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfileMore
import OAI.NumberTheory.Langlands.Profile.Weight
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Straight.BoxEnergy

/-!
# Simultaneous cell bound
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open MeasureTheory.Langlands

open scoped Ac

open ArithmeticIntersections Arith Tower

variable {B : Base} [B.Valid] {T : Tower B} [T.Valid] {L : ℝ} {t : Tape B.P L}

open scoped ENNReal
open Set

private theorem lower (I : FBand L) : Real.exp I.lo * I.len ≤ I.moment := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp I.len) (Real.exp_pos I.lo).le
  rw [mul_add, mul_one, ← Real.exp_add, show I.lo + I.len = I.hi by simp [FBand.len]] at h
  exact le_sub_iff_add_le.mpr h

/-- Cell coda to flow:boxenergy, at any straight Lie level
and hence in particular any simultaneous atlas. -/
theorem Tower.Straight.cells [HaveMesh] [ModesTheory.{0}] [HaveTapeTransfer]
    [HaveTiltTrick] {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
    [MeasurableSpace G] [BorelSpace G] {m : PrimeMotion B.P G}
    (h : T.Straight m) (hm : m.IsLevel) (D γ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ {L : ℝ} {t : Tape B.P L} {y : t.Label G}
      (_ : t.Full) (_ : y.Phase m)
      (b : Box L) (_ : b.band.len ≤ 1) {s} (hs : ThinBoundary s D γ),
      let f := b.bar hs.measurableSet
      y.Regular f ∧ ∀ w, y.qdeg b w f ≤
        b.moment * (w * (haarProb G).real s + C * b.age * Real.log (2 / b.band.len)) := by
  obtain ⟨C, hc, hb⟩ := h.box_energy hm D γ
  refine ⟨C, hc, ?_⟩
  intro L t y full hyp b hs s hD f
  have u := b.band.len_pos
  have log : 0 ≤ Real.log (2 / b.band.len) := Real.log_nonneg ((one_le_div u).mpr (hs.trans (by norm_num)))
  have bound : y.energy f.signal ≤
      ENNReal.ofReal (C * b.age ^ 2 * Real.exp b.band.lo * b.band.len * Real.log (2 / b.band.len)) := by
    rw [hyp.spectral_energy.eq_spectralEnergy f.signal.isSignal f.signal.nonneg]
    change modeEnergy _ _ f.signal ≤ _
    have hf : f.toFun = {z | z.1.toAdd ∈ b.band.region ∧ z.2 ∈ s}.indicator (fun _ => b.age) := by
      classical
      ext z
      simpa only [indicator, mem_ofPred] using b.bar_apply hD.measurableSet z
    rw [show f.signal.toFun = _ from funext f.signal_apply, hf]
    have he : b.band.lo + b.band.len = b.band.hi := by simp [FBand.len]
    apply hb hD measurableSet_Ioc _ _ u hs b.pos.le <;> rw [he]
    · exact Ioo_subset_Ioc_self
    · exact Ioc_subset_Icc_self
  have reg : y.Regular f := (hyp.energy_ne_top _).mp (bound.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨reg, fun w => ?_⟩
  have fit : f ≤ b.profile := b.bar_le_profile _
  refine (reg.runs_qdeg hyp.label hyp.tape b w).le.trans ?_
  dsimp only
  rw [inf_eq_left.mpr fit, show f.moment = _ from b.moment_bar hD.measurableSet,
    mul_add, mul_left_comm _ w, add_comm (w * _)]
  apply add_le_add_left
  calc
    _ ≤ (y.energy f.signal).toReal := by
      rw [hyp.energy_fit full reg fit]
      exact le_add_of_nonneg_right (mul_nonneg f.mass_nonneg f.moment_nonneg)
    _ ≤ _ := ENNReal.toReal_le_of_le_ofReal (by positivity) bound
    _ ≤ C * b.age ^ 2 * b.band.moment * Real.log (2 / b.band.len) := by
      rw [mul_assoc (C * _)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (lower _) (by positivity)) log
    _ = _ := by unfold Box.moment; ring

theorem atlasAxes_via [HaveMesh] [ModesTheory.{0}] [HaveTapeTransfer]
    [HaveTiltTrick] [HaveRestoration] (h : SimultaneousScope) : AtlasAxes := by
  refine { h, (inferInstance : HaveRestoration) with cells := ?_ }
  intro B _ T _ q D γ
  obtain ⟨C, hc, hb⟩ := Straight.cells (T := T)
    ⟨_, T.proj_motion q⟩ (Valid.level q) D γ
  refine ⟨C, hc, ?_⟩
  intro L t l hl b hs s hD
  exact hb hl.full (hl.phase q) b hs hD

end OAI.NumberTheory.Langlands.FundamentalCurve
