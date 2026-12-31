module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Scene
public import OAI.NumberTheory.Langlands.RankedBasic
public import Mathlib.Order.Hom.CompleteLattice

/-!
# External coefficients in a square scene

The external coefficient lattice injects into fractional families: the resulting
elements are invariant under shifts and implement coefficient restrictions by meets.
Application to the lattice of unit predicates in **section** convention (opposite
of slot convention).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

open ArithmeticIntersections.Packet

variable {D : DivSys}

/-- External coefficient realization in a family lattice. -/
structure External (F : Fam D) [Scene F] (E : Type) [CompleteLattice E] [Ranked E]
    [MulAction Sym E] where
  /-- External cut. -/
  inc : CompleteLatticeHom E F
  injective : Function.Injective inc
  inc_smul (g : Sym) (a) : inc (g • a) = g • inc a
  cut (p a) : F.cut p (inc a) = inc a
  /-- Exact size on sections separate from coefficient. -/
  length (w) {x : F} {a} (hx : F.Small x) (ha : Apart x a) :
    F.ell w (x ⊓ inc a) ⊥ = ENNReal.ofReal (rk a) * F.ell w x ⊥

attribute [simp] External.cut

end OAI.NumberTheory.Langlands.BlochKato.Section
