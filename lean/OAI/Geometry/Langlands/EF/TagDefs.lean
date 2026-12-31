module

public import OAI.Geometry.Langlands.EF.DSLCore

/-!
# Tagged permutations

This is a particular integer tensor used as one ingredient of the EF
diagonal identity.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF

/-- Pins of a `tag` tensor. Each source address has a designated destination
address, an outgoing payload and an incoming payload. -/
abbrev TagPins (g w : ℕ) := BitVec g → BitVec g × BitVec w × BitVec w

/-- Check that the addresses give a permutation and that each outgoing
payload agrees with the incoming payload at its destination. -/
def tag {g w : ℕ} (p : TagPins g w) : ℤ :=
  iv (Function.Bijective (fun i => (p i).1) ∧
    ∀ i, (p i).2.1 = (p (p i).1).2.2)

/-- Realizable by a tensor in trivalent volume `tv` after plugging tags,
with total tag (outgoing) payload volume at most `vol`.

Throughout the application, the bits structure here is always induced by
the standard one on bitvectors; we parametrize just so that there's no
dependency on that instance in this file. -/
def HasTag (g w vol tv : ℕ) [Bits (TagPins g w)]
    {α : Type} [Bits α] (T : α → ℤ) : Prop :=
  ∃ (m : ℕ) (F : α × (Fin m → TagPins g w) → ℤ),
    m * w * 2 ^ g ≤ vol ∧ TV tv F ∧
    ∀ x, T x = ∑ᶠ p, F (x, p) * ∏ᶠ i, tag (p i)

end OAI.Geometry.Langlands.EF
