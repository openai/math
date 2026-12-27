module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Libra.Arch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Sill
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Color
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra.Double
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Survey

/-!
# Interfacing arch tests with the internal color test

A common interface for construction of tapers,
their analysis, and the final archivally expressed result.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra

open P4 P3.Spec Chroma
open BSDSpec.Libra

variable {C : Context} (B : Bead C)

/-- Arch sectors. -/
abbrev Patch := BSDSpec.Laurent.Zone (Globe.star north)

abbrev staff := (sill B).span

def Accurate (Y : Primary) (j : Y.obj.ι) (U : Patch)
    (test : ArchTest (staff B double) (staff B Y)) : Prop :=
  ∀ k hx hy f, test k hx hy f ↔ ∀ n,
    colored C (sill B).scene (sill B).here B.hi (width (2*k)) (by rw [width_arch]; simp)
      double Y ((sill B).high_hi _ hx) ((sill B).high_hi _ hy)
      () j (Globe.area U) k ⟨2,Nat.prime_two⟩ n (f.red _ n)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Libra
