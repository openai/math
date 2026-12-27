module

public import Mathlib
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato.Theorem
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Theorem

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato

open Nat (Primes)

open scoped Matrix

namespace Tower

variable {p : Primes} {ι : Type} [Fintype ι] (W : Tower p) (s : Shelf p) [DecidableEq ι]

/-- Length assertion on all lattices, given the classes with common denominator b. -/
def lengthFormula (κ : Γ → ℤ_[p]ˣ) (ρ : Γ →* Matrix ι ι ℤ_[p]) (P : Places)
    (h : W.One s (W.induced κ ρ) P)
    (b : ℤ_[p]) (z : (ι → ℤ_[p]) → h.H) : Prop :=
  ∀ (ρ' : Γ →* Matrix ι ι ℤ_[p]) (A : Matrix ι ι ℤ_[p]),
    A.det ≠ 0 → (∀ g, A * ρ' g = ρ g * A) →
    ∃ (h' : W.One s (W.induced κ ρ') P) (k' : W.Two s (W.induced κ ρ'))
      (f : h'.H →ₗ[W.Ω] h.H),
      (∀ x n, ∃ proof, s.map 1 (inclusion A n) proof (h'.proj n x) = h.proj n (f x)) ∧
        letI : AddCommGroup k'.H := k'.add
        letI : Module W.Ω k'.H := k'.mod
        ∀ (v : Ideal W.Ω) [v.IsPrime], v.height = 1 → (↑(2 : ℕ) : W.Ω) ∉ v →
          Contains (LocalizedModule.map v.primeCompl f)
            (algebraMap W.Ω _ (algebraMap ℤ_[p] W.Ω b))
            (fun x => LocalizedModule.mk (z (A *ᵥ x)) 1)
            (LocalizedModule v.primeCompl k'.H)

end Tower

/-- Kato's cyclotomic main conjecture for elliptic curves over ℚ.
The period law determines the zeta classes after inverting p. For every
Galois-stable lattice, containment and equality of lengths hold at every
height-one prime not containing 2. -/
theorem kato_main_conjecture :
    HasModels ∧ ∀ W : WeierstrassCurve ℤ, (W.baseChange ℚ).IsElliptic →
      IsMinimal W → ∀ p : Primes,
      ∃ (P : Places) (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
        (F : Frame W p P ι)
        (pin : Pin P (κ p) F.ρ F.J F.ζ F.v F.s)
        (T : Tower p) (s : Shelf p) (h : T.One s (T.induced (κ p) F.ρ) P),
        KummerPin F pin ∧
        Nonempty (System F pin h) ∧
        (∀ (Z Z' : System F pin h) v, ∃ c : ℤ_[p], c ≠ 0 ∧
          algebraMap ℤ_[p] T.Ω (c * Z'.b) • Z.value v =
            algebraMap ℤ_[p] T.Ω (c * Z.b) • Z'.value v) ∧
        ∀ Z : System F pin h,
          T.lengthFormula s (κ p) F.ρ P h Z.b Z.value := by
  have h := BSD.Comparator.Kato.main
  refine ⟨h.1, ?_⟩
  intro W hW hmin p
  obtain ⟨_, P, ι, fin, dec, F, pin, T, s, H, hk, he, hu, hall⟩ := h.2 W hW hmin p
  exact ⟨P, ι, fin, dec, F, pin, T, s, H, hk, he, hu, fun Z => (hall Z).1⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato

end
