module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Trace
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SystemEquations
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Box.SolveBox

/-!
# Compact AP slab and data for the far end

The building blocks of the pulse insertion are done in compact slabs,
up to and including past null infinity `w = 0`.
The advanced time origin here is **the beginning of the spin pulse**.
The box goes well beyond the pulses. In the end part (v ≥ 0.01)
the width extends inward even beyond 1/r = 0.5; one need not have such
a width near the beginning of the experiment. It is only in this end
part that we require a high-derivative near-Kerr comparison.

`Chest` holds the solution together with the full incoming shear prescription
which also tells us how to continue making the solution beyond the slab.
`Chest.Late` concerns only the end part. This is to interface to the spatial
end and the launch of the Kerr stability argument.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set AP AP.Scri
open scoped ContDiff Topology

structure Chest where
  u : Pt → State
  S : Beam

instance : Zero Chest := ⟨⟨0,0⟩⟩

namespace Chest
variable (c : Chest)

/-- AP slab on a given box with a given lapse, with the prescribed scri trace.
We use with `B.bot = 0`. -/
structure OnBox (k : ℕ∞ω) (B : Box) (L : Tilt) : Prop where
  equiv : IsEquiv c.u
  full (p) : p ∈ B.set → FullAt 1 (lapse L) c.u p
  /-- Regularity on a neighborhood (also for infinite order). -/
  ev_cd (p) : p ∈ B.set → ∀ᶠ y in 𝓝 p, ContDiffAt ℝ k c.u y
  live : Live L c.S (Ici B.lo)
  trace {v} {q : Q} : v ∈ Icc B.lo B.hi → q ≠ 0 → ∃ b, c.u ((v,0), q) = emit 1 L c.S (v,q) b
  tail {p : Sky} : p.1 ∈ Icc 0 1 → p.2 ≠ 0 → ContDiffAt ℝ ∞ (tail c.S) p

def late (Z : ℝ) : Box :=
  ⟨0.01, Z, 0, fun _ => 0.65⟩

/-- AP slab on the end box. -/
abbrev Late (k : ℕ∞ω) (Z : ℝ) : Prop :=
  c.OnBox k (late Z) level

variable {c} {B : Box} {L : Tilt} {k n : ℕ∞ω}

lemma OnBox.cd (h : c.OnBox k B L) (p) (hp : p ∈ B.set) : ContDiffAt ℝ k c.u p :=
  (h.ev_cd p hp).self_of_nhds

lemma OnBox.lower (h : c.OnBox k B L) (hle : n ≤ k) : c.OnBox n B L :=
  { h with ev_cd := fun p hp => (h.ev_cd p hp).mono fun _ h => h.of_le hle }

end Chest

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse
