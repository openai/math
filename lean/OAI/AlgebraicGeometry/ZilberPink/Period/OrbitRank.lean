module

public import OAI.NumberTheory.Transcendence.Groups.Hodge.Defs
public import OAI.NumberTheory.Transcendence.Groups.Lie.Defs

/-!
# Rank of a flag orbit

For the use of pointwise Mumford–Tate groups in the individual
period comparison argument. We can use bare tangent-space rank
throughout.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Period

open OAI.NumberTheory.Transcendence.Groups Matrix

variable {n : Type} [Fintype n]

/-- Endomorphisms preserving the filtration F. -/
def parabolic (F : ℤ → Submodule ℂ (n → ℂ)) : Submodule ℂ (Matrix n n ℂ) where
  carrier := {m | ∀ p, ∀ v ∈ F p, m *ᵥ v ∈ F p}
  zero_mem' := by simp
  add_mem' := fun ha hb p v hv => by rw [add_mulVec]; exact add_mem (ha p v hv) (hb p v hv)
  smul_mem' := fun z _ ha p v hv => by rw [smul_mulVec]; exact (F p).smul_mem z (ha p v hv)

/-- Dimension modulo the parabolic. -/
def orbitRank (g : Submodule ℂ (Matrix n n ℂ))
    (F : ℤ → Submodule ℂ (n → ℂ)) : ℕ :=
  Module.finrank ℂ (g.map (parabolic F).mkQ)

variable [DecidableEq n]
attribute [local instance 100] LieRing.ofAssociativeRing

abbrev tangent (G : Subgroup (GL n ℂ)) : Submodule ℂ (Matrix n n ℂ) :=
  (lieOf G).toSubmodule

/-- Rank of the MT-period orbit. -/
def mtRank (M : MHS n) : ℕ := orbitRank (tangent M.mt) M.F

end OAI.AlgebraicGeometry.ZilberPink.Period
