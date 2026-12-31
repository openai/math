module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Good.SlotCapacity
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CapacityTail
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Chi

/-!
# Uniform integrability on slots
-/


public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource

open Arith Filter TimeGroup
open scoped Ac Topology

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G]
variable {R : Arith}

variable {k : KernelSource R G} {F : Filter (Profile G)} {w : ℝ} {z : TimeGroup G}

namespace Good

variable [T2Space G] [SecondCountableTopology G] [R.Ambient] [FocusSlopeAPI]
    {P : PrimePlaces R} {s : Sample P G} {m : ℝ}
    (hk : k.Good s m) (hw : 0 < w) (hF : F ≤ k.focusing w z)
include hk hw hF

variable [DeviationAPI]

theorem chi_small_slot (X : R.C) [IsBundle X] {ε : ℝ} (he : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ᶠ f in F, ∀ U : Sb ((k.slot w f).obj ⊗ₒ X),
      R.rk U.obj ≤ f.mass * δ → R.chi f.moment U.obj ≤ f.mass * ε := by
  -- Probe capacity at a very negative parameter
  have hc := (R.tendsto_capacity_atBot_bundle X).const_mul k.mult
  rw [mul_zero] at hc
  obtain ⟨t, ht, htc⟩ := ((eventually_lt_atBot (w * scale z)).and
    (hc.eventually (gt_mem_nhds (half_pos he)))).exists
  have hp : 0 < w * scale z - t := sub_pos.mpr ht
  refine ⟨_, div_pos (half_pos he) hp, ?_⟩
  have a := aims_of_le hF
  have hc' := hk.tendsto_capacity_slot hw hF X (a.moment.sub_const (w * scale z - t))
  rw [show 0 - (w * scale z - t) + w * scale z = t by ring] at hc'
  filter_upwards [a.mass_pos, hc'.eventually (ge_mem_nhds htc)] with f hf hc
  intro U hU
  have h₁ : R.chi (f.moment - (w * scale z - t)) U.obj ≤ f.mass * (ε/2) :=
    (R.sb_le_capacity _ U).trans ((div_le_iff₀' hf).mp hc)
  have h := add_le_add h₁ (mul_le_mul_of_nonneg_left hU hp.le)
  rwa [← R.chi_add, sub_add_cancel, mul_left_comm (w * scale z - t) f.mass,
    mul_div_cancel₀ _ hp.ne', ← mul_add, add_halves] at h

end Good

end OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource
