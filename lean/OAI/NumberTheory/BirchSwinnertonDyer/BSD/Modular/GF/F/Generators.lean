module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Orbit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.F.GeneratorsImpl

/-!
# Two applications of the elliptic markings

* Generation by packets with integral q-expansion.
* Simultaneous uniformizer over a j fiber.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.F

open Auto UpperHalfPlane

theorem integral_packets (N : ℕ) [NeZero N] (K : IntermediateField ℂ F)
    (h : ∀ u : GL2 (ZMod N) → F, Weight N 0 (fun A ↦ (u A).mer) →
      ∀ A, Hol (u A) → (∀ i, IsIntegral ℤ ((qexp N (u A)).coeff i)) → u A ∈ K) :
    levelField N ≤ K := by
  exact integral_packets_impl N K h

theorem uniformizer (N : ℕ) (hn : 2 ≤ N) (a : ℂ) :
    ∃ f : F, Level f N ∧ ∀ z : ℍ, j.mer z = a →
      ∀ γ, (Mer.expansion z (slash (GQ.int γ) f).mer).orderTop = 1 := by
  exact uniformizer_impl N hn a

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.F
