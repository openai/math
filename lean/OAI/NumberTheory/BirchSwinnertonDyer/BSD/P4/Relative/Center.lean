module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Formation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relative.Balance
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.ChargeAccess
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Primary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BlochSemi
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Blossom
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Garland

/-!
# Central arithmetic output

Boundary of the arithmetic comparison of the marked fold.
See also:

* `Graph.Blossom`: primary-part finiteness by finite comparisons,
  independently of global ascent
* [Period readout and central torsion comparison](../Garland.lean)
-/

set_option autoImplicit false

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relative

open Common P3 Lambda

/-- Finiteness of each primary part, via the arithmetic complex.
No finite support assertion is needed in this step. -/
theorem favorable (A : AV ℚ) (p : Nat.Primes) : Finite (A.ShaPrimary p) := by
  exact Graph.favorable A p

/-- Torsion comparison at `S`, with identification of the class and even
the key of the Lie displacement. -/
theorem center_key (B : Basin) (A : AV ℚ) [A.BlochSetup]
    {S : Finset Nat.Primes} (hs : Guarded S) (g : ∀ p ∉ S, A.GoodAt (ratPlace p)) :
    ∃ hg,
      Dyad.Acyclic (atCenter B A S hs hg) ∧
      ∃ ρ t, Shifts (B.lambda A.G) A S (Dyad.τ (atCenter B A S hs hg)) ρ t ∧
        Key.entry (both ρ t) = B.pool.stamp A.G := by
  exact center_key_impl B A hs g

/-- Torsion comparison, class version. -/
theorem center_arithmetic_at (B : Basin) (A : AV ℚ) [A.BlochSetup]
    {S : Finset Nat.Primes} (hs : Guarded S) (g : ∀ p ∉ S, A.GoodAt (ratPlace p)) :
    ∃ hg,
      Dyad.Acyclic (atCenter B A S hs hg) ∧
      ∃ ρ t, Shifts (B.lambda A.G) A S (Dyad.τ (atCenter B A S hs hg)) ρ t := by
  obtain ⟨hg, h, ρ, t, v, _⟩ := center_key B A hs g
  exact ⟨hg, h, ρ, t, v⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relative
