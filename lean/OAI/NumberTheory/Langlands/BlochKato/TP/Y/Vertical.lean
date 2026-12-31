module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Chart

/-!
# Vertical slot hypothesis
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Pad

variable {P : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]
variable (A : Chart P) (w : Widths)

/-- Critical lift axiom for the seam.

`W` is the rectangular space; `Z` its seam kernel filtration
at relative depth; `p` a root pin; `a` a unit auxiliary pin.
For the joint read at depths `s,t`, the critical rectangle of
widths s·|p|, t·seamHeight complements the kernel at arbitrarily
wide auxiliary increases.

Acceptance both for positive bands and pulses.
-/
def Vertical (x y : ℕ) (p a : P) (height : ℝ) {G : Type} [AddCommGroup G]
    (W : Cost P → AddSubgroup G) (Z : Cost P → ℝ → AddSubgroup G) : Prop :=
  ∀ s t : ℝ, 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 →
  ∀ d, A.wide w (.inl x) d = s * A.width p → A.wide w (.inl y) d = t * height →
  ∀ h₀ : ℝ, ∃ h ≥ h₀,
    let e := d + h • (poi x a + poi y a)
    let K := W (e - poi x (s • p)) ⊔ Z e t
    W e ≤ W d ⊔ K ∧ W d ⊓ K = ⊥

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
