module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Vertical
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.GateAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Process
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Helpers
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.MosaicAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Stature
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Center
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Challenges
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN.Snapshot.Match

/-!
# Vertical comparison: applying the analytic criterion
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN

open Oscillator OC Literal Vertical Filter

variable {p : ℕ} [Fact p.Prime] {N : Type} {L : Type}

open Salon

variable [Process] [Helpers] [GateStartAPI] [Mosaic.API] [Amir]

lemma Show.teachable [Nontrivial N] [Finite L] {H T : Type} {c : LocalScene p N}
    (width : Stature c) (sh : Show c L H T) : Teachable c.frame sh.pay := by
  intro B a crowd _ bounded inc cheap
  apply Show.pay_le Reading.input Reading.score a
  intro f hf
  by_contra! fail
  obtain ⟨r,h,rlt⟩ := EReal.exists_between_coe_real fail
  have grow := hf.challenges bounded inc cheap (sub_pos.mpr (EReal.coe_lt_coe_iff.mp h))
  rw [add_sub_cancel] at grow
  exact (grow.bound hf.wf width ⟨f.bg, rfl⟩).not_gt rlt

theorem combine [StatureAPI] [Conference] : JensenClaim := by
  intro _ _ _ _ _ _ _ c _ bridge compat _ _ _ sh
  exact ⟨fun u s => ⟨sh.kit_good, sh.stamp_legal _⟩,
    Conference.vertical (sh.uniform sh.stamp_legal)
      (sh.teachable (StatureAPI.discharge c bridge compat))⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.RAIN
