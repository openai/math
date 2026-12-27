module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Kato
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Euler
public import Mathlib.RingTheory.Ideal.Height
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Critical
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Portfolios
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Portfolio.Refinance
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.PatchEll

/-!
# The cyclotomic classes

Existence and uniqueness. We also use these existence results
with sponsorship: access to an Euler system at each height-one
point of interest, up to scaling.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open P6 Patch Brand
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

open Filter

variable {p : Primes}

/-- Locally proportional to an Euler system cocycle. -/
def Sponsored (E : EC ℚ) (S : Finset Primes) (τ : Branch p)
    (z : Γ → E.cofShape → Λ p) (v : Ideal (Λ p)) : Prop :=
  ∃ c ∉ v, ∃ d : Λ p, ∃ w, c • z = d • w ∧ Nonempty (Patch.Euler S (E.cof.act p) τ w)

variable {E : EC ℚ} {S : Finset Primes} {τ : Branch p} {y : E.cofShape → ℤ}
variable {a b : ℤ_[p]} {z w : Γ → E.cofShape → Λ p}

theorem exists_sponsored (hs : E.Eligible p S) (hy : E.Vane (sign τ) y) :
    ∃ b z, E.Kato S τ y b z ∧ ∀ (v : Ideal (Λ p)) [v.IsPrime], v.height = 1 →
      (p.val : Λ p) ∉ v → E.Sponsored S τ z v := by
  obtain ⟨h, hh⟩ := E.exists_comm_det p
  obtain ⟨_, _, _, g⟩ := exists_portfolio hy hh
  obtain ⟨_, _, hz, he⟩ := g.refinance hy hh hs
  exact ⟨_, _, hz, fun v _ hv _ => he v hv⟩

theorem eventually_sponsored (E : EC ℚ) :
    ∀ᶠ p in cofinite, ∀ (S : Finset Primes) (τ : Branch p) y,
      E.Eligible p S → E.Vane (sign τ) y →
      ∃ b z, E.Kato S τ y b z ∧ IsUnit b ∧
        ∀ (v : Ideal (Λ p)) [v.IsPrime], v.height = 1 →
          (p.val : Λ p) ∈ v → E.Sponsored S τ z v := by
  filter_upwards [E.eventually_portfolio, E.exists_comm_unit] with p hp ha S τ y hs hy
  obtain ⟨h, (hh : IsUnit (E.axle p _))⟩ := ha
  obtain ⟨_, hb, _, _, g⟩ := hp τ y h hy hh
  obtain ⟨_, _, hz, he⟩ := g.refinance hy hh.ne_zero hs
  exact ⟨_, _, hz, hb, fun v _ hv _ => he v hv⟩

theorem exists_kato (hs : E.Eligible p S) (hy : E.Vane (sign τ) y) :
    ∃ b z, E.Kato S τ y b z := by
  obtain ⟨_, _, hz, _⟩ := exists_sponsored hs hy
  exact ⟨_, _, hz⟩

/-- Uniqueness modulo the infinity column after inverting p. -/
theorem Kato.unique (hz : E.Kato S τ y a z) (hw : E.Kato S τ y b w) :
    ∃ c : ℤ_[p], c ≠ 0 ∧ ∃ r : Λ p,
      algebraMap _ (Λ p) (c * b) • z =
        algebraMap _ (Λ p) (c * a) • w + r • E.mast y τ := by
  obtain ⟨c,hc,h⟩ := verse_unique hz.vane hz.relative.law hz.relative.continuous hz.crit.verse
    hw.relative.law hw.relative.continuous hw.crit.verse
  rw [← map_mul, ← map_mul] at h
  exact ⟨c,hc,hz.vane.mast_coin (wind_conj τ)
    (IsRegular.of_ne_zero (by
      intro h
      have := congrArg (PowerSeries.constantCoeff (R := ℤ_[p])) h
      rw [map_ofNat, map_zero] at this
      norm_num at this))
    (by simp [hz.relative.arch, hw.relative.arch]) h⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
