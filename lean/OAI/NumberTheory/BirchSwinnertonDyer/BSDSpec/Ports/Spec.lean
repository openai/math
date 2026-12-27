module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Base
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Thermo.Heat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Pin

/-!
# Arithmetic comparison

A rigidity result about arithmetic systems from our recipe.
Fix geometry and coefficients. Ask for inventories with
quantitative calibration, including heating prices and pinning.
Then:

* integral interleaving,
* agreement even kinetically.

In particular, for determining analytic potentials, it matters
little how integral models are constructed once they meet
our conditions.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports

open Laurent

variable {P : Plaza} {L : Alphabet P} {C : Chamber L} {D : Dock C.Z}
    {K : Sky L} {M : Menu} {S : Finset Nat.Primes} {s : Scene M S}

/-- Further conditions making a calibrated inventory quantitative in
its arch heating coordinates and in inversion at finite places. -/
structure Shield.Strong (A : Shield D K s) : Prop where
  bandwise : A.i.Bandwise s
  seasoned (I h) : (A.e I h).Seasoned

/-- Rigidity theorem. See Base for the comparison assertions. -/
def Rigid : Prop :=
  ∀ {P : Plaza} {L : Alphabet P} {C : Chamber L} {D : Dock C.Z}
    {K : Sky L} {M : Menu} {S : Finset Nat.Primes} {s : Scene M S}
    (A B : Shield D K s),
    A.Strong → B.Strong → A.Exact B ∧ A.Accord B

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports
