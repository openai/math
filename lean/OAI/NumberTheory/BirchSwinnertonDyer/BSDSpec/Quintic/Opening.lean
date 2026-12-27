module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Conductor.Basis
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Hub
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Quintic.QuinticFiber

/-!
# One set of witnesses for the quintic example

In particular to pose several problems together on the same varieties,
using the same trace kernel, generator y of F(ℚ), generator
of the quintic group, and autoduality.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Quintic

open CategoryTheory Abelian Conductor

abbrev eleven : Nat.Primes := ⟨11, by decide⟩
abbrev base := K eleven 5
abbrev two : (ZMod 11)ˣ := ⟨2, 6, rfl, rfl⟩

structure Case where
  F : Points ℚ
  M : Model F
  y : F.pts ℚ
  /-- Negative-principal identification. -/
  P : BiLine F F
  χ : Character eleven 5
  hub : Hub F χ.κ
  av : F.IsAV
  coord : Coord M y 13 33
  dual : P.IsDuality
  polar : P.IsPolarization (-𝟙 F)
  orientation : χ two = 1

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Quintic
