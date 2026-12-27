module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Quotes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Window
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Vanish

/-!
The positive-power test. Accounting by a meromorphic Window,
we want unit values at all sufficiently positive power weights,
hence on the closure in each branch.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open P6 Patch Brand
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

structure Parity (E : EC ℚ) (p : Primes) : Prop where
  presentation : ∀ {S τ y b z D}, E.Kato (p := p) S τ y b z →
    Model S (E.gear p (wind τ)) D → ∃ c h, E.Window S τ y D b z c h ∧ c ≠ 0
  power : ∀ {S τ y D b z c h}, E.Window (p := p) S τ y D b z c h →
    ∀ n : ℕ, 2 ≤ n → (n : Branch p) = τ → ‖weight p n h‖ = ‖weight p n c * b‖

variable {E : EC ℚ} {p : Primes} {S : Finset Primes} {τ : Branch p} {y : E.cofShape → ℤ}
variable {D : Screen (Λ p) (Γ × E.cofShape)} {b : ℤ_[p]} {z : Γ → E.cofShape → Λ p} {c h : Λ p}

lemma Parity.coset (par : Parity E p) (g : E.Window S τ y D b z c h)
    (k : ℤ) (hk : (k : Branch p) = τ) (u : ℤ_[p]) :
    Associated (point p (k + period p * u) c * b) (point p (k + period p * u) h) :=
  associated_of_norm.mp <|
    closure_power (P := fun x => ‖point p x h‖ = ‖point p x c * b‖)
      (isClosed_eq (continuous_point p h).norm ((continuous_point p c).mul_const b).norm)
      (fun n hn ht => by simpa [weight] using par.power g n hn ht)
      k hk u

lemma Parity.weight_value (par : Parity E p) (g : E.Window S τ y D b z c h)
    (k : ℤ) (hk : (k : Branch p) = τ) :
    Associated (weight p k c * b) (weight p k h) := by simpa [weight] using par.coset g k hk 0

open PowerSeries in
/-- Removability on the coset: a single presentation regular throughout.
Cancel local parameters at any lingering common zero. -/
theorem Parity.opens (par : Parity E p) (hz : E.Kato S τ y b z)
    (hd : Model S (E.gear p (wind τ)) D) :
    ∃ c h, E.Window S τ y D b z c h ∧
      ∀ k : ℤ, (k : Branch p) = τ → ∀ u : ℤ_[p], point p (k + period p * u) c ≠ 0 := by
  obtain ⟨c,⟨h,g,nc⟩,min⟩ := wellFounded_dvdNotUnit.has_min
    {c | ∃ h, E.Window S τ y D b z c h ∧ c ≠ 0} (par.presentation hz hd)
  refine ⟨_,_,g,fun k hk u hc => ?_⟩
  let x := (k : ℤ_[p]) + period p * u
  let d := X - C (point p x X)
  have hh : point p x h = 0 := (par.coset g k hk u).eq_zero_iff.mp (by rw [hc, zero_mul])
  have dvd (f : Λ p) (hf : point p x f = 0) : d ∣ f := by
    have := dvd_sub_eval _ (point_C p x) f
    rwa [hf, map_zero, sub_zero] at this
  have nd : ¬ IsUnit d := fun h => (h.map (point p x)).ne_zero (by simp [d, point_C])
  obtain ⟨c',rfl⟩ := dvd c hc
  obtain ⟨h',rfl⟩ := dvd h hh
  obtain ⟨nd',nc'⟩ := mul_ne_zero_iff.mp nc
  exact min c' ⟨_,g.cancel nd',nc'⟩ ⟨nc',d,nd,mul_comm ..⟩

def Generating (E : EC ℚ) (p : Primes) : Prop :=
  ∀ {S : Finset Primes} {τ : Branch p} {y b z},
    E.Kato S τ y b z → ∀ {D}, Model S (E.gear p (wind τ)) D →
      (∃ u, wedge (E.columns S τ y z) u ≠ 0) ∧
        ∃ c : (Λ p)ˣ, D.Credit (E.columns S τ y z) (algebraMap _ (Λ p) b * c)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
