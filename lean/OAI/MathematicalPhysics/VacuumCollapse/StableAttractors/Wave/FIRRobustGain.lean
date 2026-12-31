module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRRobustDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportGainDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportHighOps -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportPath -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas

/-!
# Decay to gain
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave

set_option autoImplicit false

noncomputable section

open Set Filter Torus
open scoped Topology Matrix.Norms.Elementwise

namespace FIR

theorem period_slice {E : Type} {f : X 4 → E} {P : ℝ}
    (h : Function.Periodic f (X.cons P 0)) (i : ℤ) (q : ℝ) :
    slice f (q + i * P) = slice f q := by
  have hp : Function.Periodic (slice f) P := fun t => by
    funext y
    simpa only [slice, ← X.cons_add, add_zero] using h (X.cons t y)
  simpa using hp.zsmul i q

end FIR

variable {ι : Type} [Fintype ι]

namespace LinearBlock.TorDecay

open FIR

variable [DecidableEq ι]
  {L : LinearEq ι} {s t u : ℝ} {D : Set (X 3)}
  {b : LinearBlock ι} (h : b.TorDecay L s D t u)
include h

theorem slice_n (n : ℕ) (r : ℝ) : slice L (r + n * (u - t)) = slice L r := by
  simpa only [Int.cast_natCast] using period_slice h.periodic (n : ℤ) r

/-- A small high-frequency gain bound through many periods on all rays
staying in the closed periodicized domain. Convert `TorDecay` to the gain
because endpoint penalties are uniformly bounded there. -/
theorem gain {q : ℝ} (hq : 0 < q) : ∀ᶠ n : ℕ in atTop, ∀ z : Ray.Phase 3, z.2 ≠ 0 →
    (∀ r ∈ Icc t (t + n * (u - t)), (traj L.prin true t r z).1 ∈ closure (cell D)) →
      HF.gain L s t (t + n * (u - t)) z ≤ q := /-impl-/ by
  obtain ⟨C, hC, hh⟩ := h.ready.endpoint (isCompact_singleton (x := t)) (subset_univ _)
  obtain ⟨ε, hε, hεq⟩ := exists_pos_mul_lt hq (C * C)
  have ht := hh t rfl
  filter_upwards [h.decay ε hε] with n hn
  have hu : HF.Endpoint L (t + n * (u - t)) C := by
    intro x ξ hξ
    change HF.penalty ι (slice L _ _).p _ ≤ _
    rw [h.slice_n n]
    exact ht x ξ hξ
  intro z hz hd
  apply le_trans _ hεq.le
  refine (h.ready.mono (subset_univ _)).gain_le ht hu hz (hn true z ⟨hz, ?_, hd⟩)
  exact (h.ready.backdrop.track (by decide) (subset_univ _) hz true).flows

end LinearBlock.TorDecay

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave
