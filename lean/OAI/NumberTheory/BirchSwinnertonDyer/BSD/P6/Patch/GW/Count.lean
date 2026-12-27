module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.GW.Defs
public import Mathlib.Algebra.Module.CharacterModule
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.GW.CountImpl.Coords

/-!
# Greenberg--Wiles count of concrete cocycles with local witnesses
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch
namespace GW

open Nat (Primes)
open Common Function

variable {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι]
  [Finite R] [TopologicalSpace R] [DiscreteTopology R]
  {S B : Finset Primes} {ρ : RepMat Γ ι R}
  (p : Primes) [Algebra ℤ_[p] R]
  (hp : p ∈ S) (h : Ready S ρ)
  (M : Type) [AddCommGroup M] [Module R M] [Finite M]

include hp h

lemma finite_plain : Finite { z : Γ → ι → M // Plain S ρ z } := by
  exact CountImpl.finite_plain p hp h M

lemma count (hs : B ⊆ S) (hb : p ∉ B) :
    Nat.card (Pr S ρ B (CharacterModule M)) =
    Nat.card M ^ Nat.card ι * Nat.card (Du p S (twin p ρ) (S \ insert p B) M) := by
  exact CountImpl.count p hp h M hs hb

lemma finite_pr (B : Finset Primes) : Finite (Pr S ρ B M) := by
  have := finite_plain p hp h M
  exact Finite.of_injective
    (fun z => ((⟨z.1.1, z.2.1⟩ : { z : Γ → ι → M // Plain S ρ z }), z.1.2)) (by
      intro x y h
      exact Subtype.ext (congrArg (fun z => (z.1.val, z.2)) h))

lemma finite_du (A : Finset Primes) : Finite (Du p S ρ A M) := by
  have := finite_plain p hp h M
  exact Finite.of_injective
    (fun z => ((⟨z.1.1, z.2.1⟩ : { z : Γ → ι → M // Plain S ρ z }), z.1.2)) (by
      intro x y h
      exact Subtype.ext (congrArg (fun z => (z.1.val, z.2)) h))

end GW
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch
