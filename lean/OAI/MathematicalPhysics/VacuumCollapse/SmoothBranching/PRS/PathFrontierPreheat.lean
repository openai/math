module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.PathSchedule
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabPortControlNode

/-!
# Station helpers

Uniform continuity of matched card families on a segment,
even for packets with no restriction on their slot.
And the packet lifetime schedule.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter Stab.Port
open scoped unitInterval Topology

section Match

variable {α : Type*} [PseudoMetricSpace α] {S : Schedule} {shift : ℝ → α → α} {f : Cards α}

/-- Passage from individual continuity to a common neighborhood uses the
echo rule; there are only finitely many fundamental IDs. -/
theorem Cards.Match.uniform (h : f.Match S shift) (iso : ∀ k, Isometry (shift k))
    (n : ℕ) (t : I) {ε : ℝ} (hp : 0 < ε) :
    ∀ᶠ t' in 𝓝 t, ∀ i : UnitID, i.Active n → dist (f n t' i) (f n t i) < ε := by
  have core : ∀ᶠ t' in 𝓝 t, ∀ i ∈ UnitID.roster n (S.ticks n),
      dist (f n t' i) (f n t i) < ε := by
    rw [Finset.eventually_all]
    intro i hi
    exact Metric.tendsto_nhds.mp ((h.cont n (UnitID.mem_roster.mp hi).1).tendsto t) ε hp
  filter_upwards [core] with t' ht' i hi
  have hj : (i.reduce (S.ticks n)).Active n := hi
  rw [← i.shift_reduce (S.ticks n), h.echo _ _ hj, h.echo _ _ hj, (iso _).dist_eq]
  exact ht' _ (UnitID.mem_roster.mpr ⟨hj, i.reduce_home (S.pos n)⟩)

theorem node_shift_iso (k : ℝ) : Isometry (Node.shift k) := by
  rw [isometry_iff_dist_eq]
  intro a b
  rw [Prod.dist_eq, Prod.dist_eq]
  simp only [Node.shift, dist_add_right]
  rfl

end Match

namespace Kiln

/-- Waiting time in ticks: late enough for wave packets to have decayed
below every algebraic power, early enough for the ray geometry to cost only
sub-power losses. -/
def delay (n : ℕ) (K : ℝ) : ℕ := ⌈Real.sqrt n * Real.log K⌉₊

/-- Timing condition; robust to changing stations and using neighboring
frequencies. Allows the previous segment for a packet at a join. -/
def Timed (n : ℕ) (K : ℝ) (wait : ℕ) : Prop :=
  ∃ m K', (m = n ∨ m = n-1) ∧ |K'-K| ≤ 1 ∧ wait = delay m K'

end Kiln

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS
