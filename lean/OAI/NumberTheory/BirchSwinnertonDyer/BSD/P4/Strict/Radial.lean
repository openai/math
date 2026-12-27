module
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Parity.Based

/-!
# Boundedness in the local comparison
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open _root_.CategoryTheory CategoryTheory Function

namespace Strict
open Limits Probe SharedCat

local notation:max "Q" p:max => Frac.obj (some (p : ℕ))
local notation:max "♭" p:max => CategoryTheory.Functor.map (Frac.functor (some (p : ℕ)))

/-- A rational basis in degree one, with actual clearing on the
given columns; bounded torsion in each higher degree. -/
structure Sharp (p : Nat.Primes) {ι : Type} {P : Probe} {W L : P.RAb}
    (u : ι → (W ⟶ L)) (A : CochainComplex P.RAb ℤ)
    (f : Q p L ⟶ Q p (A.homology 1)) : Prop where
  iso : IsIso f
  clear (i) : ∃ n : ℕ, ∃ x : W ⟶ A.homology 1, ♭ p x = p.val ^ n • (♭ p (u i) ≫ f)
  high (j : ℤ) : 2 ≤ j → ∃ n : ℕ, p.val ^ n • 𝟙 (A.homology j) = 0

/-- Degreewise single. This does not refer to a product; escape issues
are addressed separately when we use `Based`. -/
def Solo (p : Nat.Primes) {P : Probe} {L : P.RAb}
    (A : CochainComplex P.RAb ℤ) (b : Q p L ⟶ Q p (A.homology 1)) : Prop :=
  IsIso b ∧ ∀ j ≠ (1:ℤ), IsZero (Q p (A.homology j))

end Strict
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
