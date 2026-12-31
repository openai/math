module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Raw
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid
public import OAI.NumberTheory.Langlands.CatLimit

/-!
# Coding of an ultralimit grid
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script

open Filter
open scoped Ac

variable {I : Type} {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Measured (C i)]
variable [Serre.Available.{0}] {U : UFrame I}
variable {P : Type} [SemilatticeSup P] [Nonempty P]

namespace Raw

/-- A grid whose cells arise from a raw wire model. -/
structure Coding (a : ∀ i, Raw (C i) P) (g : Grid (U.ranked C).cat P) where
  out (p : P) (i : I) : Mor ((g.obj p).rep i) (a i).Y
  onto (p : P) : ∀ᶠ i in U.f, (out p i).Monic ∧ (out p i).range = (a i).w p
  map {p q} (h : p ≤ q) :
    ∃ f, (U.ranked C).map (g.obj p) (g.obj q) f = g.inc h ∧
      ∀ᶠ i in U.f, f i ≫ₐ out q i = out p i

end Raw

end OAI.NumberTheory.Langlands.BlochKato.TP.Script
