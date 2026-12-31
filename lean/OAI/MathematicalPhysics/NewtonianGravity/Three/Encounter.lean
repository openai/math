module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.ProcessorSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Three.TerminalSpec

@[expose] public section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

open Two.Final Filter

structure Installation (D : Dim) extends Terminal D where
  bus : BusFn D
  proc : ProcessorFn D

variable {D : Dim}

namespace Installation

/-- Processor problem instance at index n and setting s. -/
noncomputable abbrev goal (t : Installation D) (S : Setup D) (k : Knobs) (V : Virtual D)
    (K : D.Env) (C : ℝ) (w : D.Weights) (n : ℕ) (s : Setting D) : Digital.Goal D :=
  S.goal k t.j V t.charts t.bus K C w n s

/-- Specification of an installation in the encounter theorem. -/
structure Spec (t : Installation D) (S : Setup D) (k : Knobs) (speeds : Set ℝ)
    (V : Virtual D) : Prop where
  valid : ∃ ℓ N c : ℕ, 4 ≤ ℓ ∧ 4 ≤ N ∧ t.plant.Valid ℓ N c
  fast : t.plant.Fast
  rich : ∃ ε, Match.Rich t.plant speeds ε
  spin : ∃ q : ℚ, t.j = q
  terminal : t.toTerminal.Spec S k
  charts : ChartsSpec S k t.j t.microcode t.charts
  decode : BusDecode S k t.j t.microcode t.bus
  executes : RunsDigital S k t.j t.microcode V t.charts t.bus t.proc

/-- End-to-end processor conclusion. -/
theorem Spec.digital {t : Installation D} {S k speeds V}
    (h : t.Spec S k speeds V) (K) (hK : Dim.Bounded S.idx K) (B : ℝ) (hB : 1 ≤ B) :
    ∀ᶠ n in atTop, ∀ s : Setting D, s.Ready S k t.microcode n →
      ∀ w, Digital (t.goal S k V K B w n s) (t.proc w K B n s) := by
  obtain ⟨cp, e⟩ := h.executes
  exact (e K hK B hB).mono fun _ a s hs w => (a s hs w).digital

end Installation

/-- Programmable encounter: observation and steering.

`V` gives the circuit executed for any particular setting; the budget for
prescribing it is expressed by `VirtualFor` (and see separately the reversible
compiler theorem for bit algorithms). In particular V is common to all setups
of given dimensions with given knobs.

This statement also gives the measured transport theorem of §1 directly
(see `Spec.digital`).
-/
def EncounterTheorem : Prop :=
  ∀ D : Dim, ∀ᶠ k in hierarchy,
    ∃ V : Virtual D, VirtualFor k V ∧
      ∀ (S : Setup D) speeds, IsCompact speeds → speeds ⊆ Set.Ioi 0 →
        ∃ t : Installation D, t.Spec S k speeds V

end OAI.MathematicalPhysics.NewtonianGravity.Three
