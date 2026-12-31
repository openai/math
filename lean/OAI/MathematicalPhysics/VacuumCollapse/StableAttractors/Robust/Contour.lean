module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Seed
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Construction.Shell

-- internal

/-!
# Torus-periodic extension

A consequence of the extension theorem in Shell. No ray arguments are
needed here: a small interface for working with
a `Seed` absent a bound on its energy costs.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust

set_option autoImplicit false

open Wave Aug Torus Set

variable {ι : Type} [Fintype ι]

/-- Ambient periodic coefficients extending the seed's pair. Outside
the domain in the principal spatial cell we retain power gain without a
spine loss (as usual, with potential replaced). -/
structure Envelope (K : Scale) (s : Stage) (L : LinearEq ι) (a : ℋ (LinearEq ι))
    (B : LinearEq ι) (A : ℋ (LinearEq ι)) : Prop where
  ref : Reference 110 B
  ref_per : Cyl.Periodic B s.L
  ref_eq : EqOn B L s.D
  ready : Ev (Reference 6 A)
  periodic : Ev (Cyl.Periodic A s.L)
  eq : Ev (EqOn A a s.D)
  outside (x : ℋ (X 4)) : Ev (x.tail ∈ cube 3 ∧ x ∉ s.D) → Tame K B A x

/-- Extend the reference, then the difference, using CK extension. -/
theorem Seed.envelope {K : Scale} {s : Stage} {L : LinearEq ι} {a : ℋ (LinearEq ι)}
    (h : Seed K s L a) : ∃ B A, Envelope K s L a B A := /-impl-/ by
  obtain ⟨B, A, g⟩ := Construction.seed_jacket h
  exact ⟨B, A, g.ref.toReference, g.ref.periodic, g.equal,
    g.globalA.mono (fun h => h.toReference), g.globalA.mono (fun h => h.periodic),
    g.agrees, g.outside⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust
