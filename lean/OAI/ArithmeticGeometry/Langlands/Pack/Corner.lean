module

public import OAI.ArithmeticGeometry.Langlands.Pack.Transfer

/-!
# Asymmetric transfer

See Paper 8 "Integrality at every good prime".
-/

@[expose] public section

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Pack

open Analysis.Langlands NumberTheory.Langlands
open Filter

variable {K : Type} [NormedField K]

/-- Short tester arithmetic progression. No fixed aspect ratio. -/
def shortSet (N : ℕ) (θ : K) : Set K :=
  Set.range (fun i : Fin N ↦ θ * i.val)

/-- Integrality transfer: given a unit window with no denominator
issues except very small mass, the same holds at one power in that
window. We state it here in the language of asymmetric boxes. -/
def Corner (s : Seq K) : Prop :=
  ∀ (I : Type) (U : UFrame I) (T : I → ℝ) (B : I → Box K)
    (N : I → ℕ) (θ : I → K)
    (exc : I → Finset Nat.Primes) (c : I → ℝ)
    (p : I → Nat.Primes) (j : I → ℕ),
    let k := U.cls (fun i ↦ slow (T i))
    let D := fun i ↦ shortSet (N i) (θ i)
    Ready U T B →
    Moderate k (U.cls (fun i ↦ (B i).m / T i)) →
    Negligible k (U.cls (fun i ↦ c i / (B i).m)) →
    Negligible k (U.cls (fun i ↦ mass (exc i))) →
    ((∀ n : ℕ, ‖(n : K)‖ ≤ 1) ∨
      Negligible (U.cls T).exp (U.cls (fun i ↦ ‖θ i‖ * N i))) →
    (∀ᶠ i in U.f, (B i).err ≤ c i ∧
      0 < N i ∧ Real.log (N i) ≤ (B i).m ∧ θ i ≠ 0 ∧ ‖θ i‖ ≤ 1 ∧
      (∀ q ∈ band 0 (cutoff (T i)), Near (B i) (c i) (s q 1)) ∧
      (∀ q ∈ band (T i - 10) (T i + 10), q ∉ exc i →
        (B i).Small (4 * (B i).m) (c i) (s q 1) (D i)) ∧
      0 < j i ∧ T i = tau (p i) (j i)) →
    ∃ cost : I → ℝ, Negligible k (U.cls (fun i ↦ cost i / (B i).m)) ∧
      ∀ᶠ i in U.f, (B i).Thin (4 * (B i).m) (cost i) (s (p i) (j i)) (D i)

end OAI.ArithmeticGeometry.Langlands.Pack
