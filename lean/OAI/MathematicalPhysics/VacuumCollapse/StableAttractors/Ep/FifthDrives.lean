module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochCarrier
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.SendSpot

/-!
# Reservation of actuator drives at the late sender

Reserve space for any standard number of spools; the whole circuit can be
designed with these drives even before we know just how many actuators
will be needed after placement and tuning. Unused entries needn't emit.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

/-- Reserve actuators for an unbounded number of eventual dictionary entries. -/
def spools : ℋ (Finset ℕ) :=
  Finset.range (slow 0 + 1)

theorem spools_nonempty [Cur] : spools.Nonempty :=
  ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩

theorem spools_mem (i : ℕ) : Ev (i ∈ spools) := by
  evt [le_slow 0 (fun _ => i)] with hi
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le hi)

theorem spools_bd : K.Bd 0 (Nat.cast (R := ℝ) spools.card) :=
  slow_bd 1 (fun v => Nat.cast ((Finset.range (v 0 + 1)).card))

/-- Drive indices: two per spool. -/
def drives : ℋ (Finset Fifth.Spout) :=
  spools ×ˢ Finset.univ

@[simp] theorem mem_drives [Cur] {i : Fifth.Spout} : i ∈ drives ↔ i.1 ∈ spools := by
  simp [drives]

theorem drives_nonempty [Cur] : drives.Nonempty :=
  spools_nonempty.product Finset.univ_nonempty

theorem drives_bd : K.Bd 0 (Nat.cast (R := ℝ) drives.card) :=
  slow_bd 1 (fun v => Nat.cast (((Finset.range (v 0 + 1)) ×ˢ (Finset.univ : Finset Bool)).card))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
