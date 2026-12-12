module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Refine.Base

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.GridRefinement
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard PadCalculus ValuedLattice
variable [Nonempty Arena]

open OAI.NumberTheory.Transcendence.Groups
section
variable [M : World]

abbrev two : Ix := ☆(FI.of Bool)

@[implicit_reducible] def couple {e : ★ Engine} (x y : ShortPad e) :
    Roll (engineArena e) rig two := ☆(pair x y)

variable [Arith M]

@[implicit_reducible] def Beat {e : ★ Engine} (x y : ShortPad e) : Prop :=
  (couple x y).Speed (sExp (rate * engineK e))

end

theorem beat : ∀ᵂ M, ∀ [BandRules M] {e} (b : Base e) (p q u v),
    Beat (b.S p q) (b.S u v) := by
  eventually M =>
  intro _ e b p q u v
  have finite : Finite two.E := IndexWorld.finite _ 2 (by transfer; simp [FI.of])
  obtain ⟨z,k,g⟩ :
      ∃ z : Files (engineArena e) rig two,
        couple (b.S p q) (b.S u v) = z.stack ∧
        ∀ i, b.S p q = z i ∨ b.S u v = z i := by
    transfer
    exact ⟨pick _ _,rfl, Bool.rec (Or.inl rfl) (Or.inr rfl)⟩
  rw [Beat,k]
  exact b.speed _ fun i => (g i).elim (fun h => ⟨(p,q),h⟩) (fun h => ⟨(u,v),h⟩)

end OAI.AlgebraicGeometry.ZilberPink.Grid.GridRefinement
