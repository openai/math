module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Band

/-!
# Transition waves: palette

Index types, used both for the long-chord waves (G0) and for all the waves
in this family (G). See ADS dann; compare F.C2 ("Chords, phase labels and
linear control"). Each color of each band has a mask (a clock); there is
an interval on that clock for each pool. Hard labels have digits indexed
by pool. We can use just two types of digits: ordinary and slot. They
encode signed counts and first moments against the slot number. The
method doesn't use the large arrays of higher moments of F.C2.

* `Pool`: indices for pairs, physical transactions and optical
  transactions; needed are copies with different polarizations, and
  families of transactions (for the offset difference or the stencil)
* `Pin`: hard digit and mask clock indices
* `Key`: these indices for all colors
* `Wire`: together with clocks used for the axial reduction (E)
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D

set_option autoImplicit false
set_option genSizeOf false

@[expose] public section

noncomputable section

section
namespace G

/-- Choice of polarization at each vertex. -/
abbrev Form := Fin 24 → Bool

variable [Request] [Design] [Forecast]

namespace Spice

/-- Degree for polynomial cancellation. -/
abbrev degree (m : Menu) : ℕ := m.v 243

/-- Number of samples in an optical stencil. -/
abbrev samples (m : Menu) : ℕ := degree m + optic m + 8

end Spice

/-- Lines to generate optical jets. -/
abbrev Stripe (m : Menu) := Fin (Spice.optic m + 1)

/-- Stencil nodes for optical transactions. -/
abbrev Node (m : Menu) := Fin (Spice.samples m)

/-- Pools for a given color. -/
inductive Pool (m : Menu) where
  | solo (v : Fin 6)
  | stress (offset : Fin 4) (pol : Form)
  | pole (line : Stripe m) (node : Node m) (pol : Form)

@[no_expose]
instance (m : Menu) : Fintype (Pool m) := by
  classical
  refine Fintype.ofSurjective (α := Fin 6 ⊕ (Fin 4 × Form) ⊕ (Stripe m × Node m × Form))
    (Sum.elim Pool.solo (Sum.elim
      (fun q => .stress q.1 q.2)
      (fun q => .pole q.1 q.2.1 q.2.2))) ?_
  rintro (v | ⟨o, p⟩ | ⟨l, n, p⟩)
  · exact ⟨.inl v, rfl⟩
  · exact ⟨.inr (.inl (o, p)), rfl⟩
  · exact ⟨.inr (.inr (l, n, p)), rfl⟩

/-- Clock indices for a given color. For a transaction we take digits
modulo the constant vector, and for a solo pool only index 0 is needed. -/
inductive Pin (m : Menu) where
  | mask
  | knot (p : Pool m) (i : Fin 23)
  | tick (p : Pool m) (i : Fin 23)

@[no_expose]
instance (m : Menu) : Fintype (Pin m) := by
  classical
  refine Fintype.ofSurjective (α := Unit ⊕ (Pool m × Fin 23) ⊕ (Pool m × Fin 23))
    (Sum.elim (fun _ => .mask) (Sum.elim
      (fun q => .knot q.1 q.2)
      (fun q => .tick q.1 q.2))) ?_
  rintro (_ | ⟨p, i⟩ | ⟨p, i⟩)
  · exact ⟨.inl (), rfl⟩
  · exact ⟨.inr (.inl (p, i)), rfl⟩
  · exact ⟨.inr (.inr (p, i)), rfl⟩

/-- Index set of the clock components specific to the G waves. -/
abbrev Key (m : Menu) := Hue m × Pin m

end G
end

/-- Number of extra hard clock digits for the axial reduction. -/
class E.Size [Request] [Design] [Forecast] where
  bits : Menu → ℕ

namespace G

variable [Request] [Design] [Forecast] [E.Size]

/-- All clock indices (the same throughout, with some clocks inactive).
The `none` slot is for a special clock of the axial reduction. -/
abbrev Wire (m : Menu) := Key m ⊕ Option (Fin (E.Size.bits m))

/-- Dimension of the clock torus. -/
def dim (m : Menu) : ℕ := Fintype.card (Wire m)

/-- Numbering of the clocks. -/
def dial (m : Menu) : Wire m ≃ Fin (dim m) := Fintype.equivFin _

end G

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D
