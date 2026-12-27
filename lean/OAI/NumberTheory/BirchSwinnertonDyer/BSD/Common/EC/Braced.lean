module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Verse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Dues
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# Normalized branch cocycles

Normalization by specifying vanishing at an axis commutator.
`Bonded` upgrades such an interpolating cocycle to an Euler-system
origin (literal; no localizations).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open P6 Patch
open Nat (Primes)
open Brand
open scoped PowerSeries.WithPiTopology

variable {p : Primes}

/-- Normalized cocycle interpolating with given multiplier. -/
structure Braced (E : EC ℚ) (τ : Branch p) (y : E.cofShape → ℤ) (h : Γ)
    (d : Λ p) (z : Γ → E.cofShape → Λ p) : Prop where
  continuous : Continuous z
  law : Law (E.gear p (wind τ)) z
  verse : E.Verse y p (wind τ) {p} d z
  axis : z (axis h) = 0

/-- A normalized interpolating cocycle with Euler-system funding. -/
structure Bonded (E : EC ℚ) (τ : Branch p) (y : E.cofShape → ℤ) (h : Γ)
    (d : Λ p) (z : Γ → E.cofShape → Λ p) : Prop extends E.Braced τ y h d z where
  fund {S} : E.Eligible p S → Nonempty (Patch.Euler S (E.cof.act p) τ z)

variable {E : EC ℚ} {τ : Branch p} {y : E.cofShape → ℤ} {h : Γ}
variable {c d : Λ p} {z w : Γ → E.cofShape → Λ p}

theorem Verse.braced (h : Γ) (hz : E.Verse y p (wind τ) {p} d z)
    (hl : Law (E.gear p (wind τ)) z) (hc : Continuous z) :
    E.Braced τ y h (algebraMap _ _ (E.axle p h) * d) (E.fasten p (wind τ) h z) where
  continuous := E.continuous_fasten _ _ _
    (E.continuous_gear _ _ PowerSeries.WithPiTopology.continuous_C (continuous_wind τ)) hc
  law := E.fasten_law _ _ _ hl
  verse := (hz.smul _).coin (continuous_wind τ) (E.fasten_coin _ _ _ _).symm
  axis := E.fasten_axis _ _ _ _

namespace Braced

theorem relative (hz : E.Braced τ y h d z) (hh : E.axle p h ≠ 0)
    {S} (hs : E.Eligible p S) :
    Relative S (E.gear p (wind τ)) z where
  law := hz.law
  continuous := hz.continuous
  quiet := hs.quiet_wind hz.law hz.continuous
  arch := E.axis_arch _ _
    (IsRegular.of_ne_zero ((map_ne_zero_iff _ PowerSeries.C_injective).mpr hh))
    hz.law hz.axis

theorem add (hz : E.Braced τ y h c z) (hw : E.Braced τ y h d w) :
    E.Braced τ y h (c + d) (z + w) where
  continuous := hz.continuous.add hw.continuous
  law := hz.law.add hw.law
  verse := hz.verse.add hw.verse
  axis := by rw [Pi.add_apply, hz.axis, hw.axis, add_zero]

theorem smul (hz : E.Braced τ y h d z) (r : Λ p) :
    E.Braced τ y h (r * d) (r • z) where
  continuous := hz.continuous.const_smul _
  law := hz.law.smul _
  verse := hz.verse.smul _
  axis := by rw [Pi.smul_apply, hz.axis, smul_zero]

theorem diff (hz : E.Braced τ y h d z) (hw : E.Braced τ y h d w) :
    E.Braced τ y h 0 (z - w) := by
  simpa [sub_eq_add_neg] using hz.add (hw.smul (-1))

end Braced

/-- Horizontal tests: the bonded multipliers generate locally.
We will use the contrapositive form to substitute the generic
identity simultaneously for all coordinates of a character-weighted
multiplier *before* selecting a local unit among the coordinates. -/
def Liquid (E : EC ℚ) (τ : Branch p) (y : E.cofShape → ℤ) (h : Γ) : Prop :=
  ∀ (v : Ideal (Λ p)) [v.IsPrime], (p.val : Λ p) ∉ v →
    ¬ ∀ d z, E.Bonded τ y h d z → d ∈ v

/-- A vertical denominator and matrix representative.
The latter interpolates with coefficient α b. Alpha should be
cancelable at critical points, invertible vertically. -/
structure Backer (E : EC ℚ) (τ : Branch p) (y : E.cofShape → ℤ) (h : Γ)
    (b : ℤ_[p]) (α : Λ p) (M : Γ → E.cofShape → Λ p) : Prop where
  ne : b ≠ 0
  matrix : E.Bonded τ y h (α * algebraMap _ _ b) M
  vertical : ¬ (p.val : Λ p) ∣ α
  good : ∀ j f, Test p (wind τ) j f → f α ≠ 0

structure Portfolio (E : EC ℚ) (τ : Branch p) (y : E.cofShape → ℤ) (h : Γ)
    (b : ℤ_[p]) (α : Λ p) (M : Γ → E.cofShape → Λ p) : Prop extends
    E.Backer τ y h b α M where
  liquid : E.Liquid τ y h

theorem Backer.alpha_ne {b α M} (g : E.Backer τ y h b α M) : α ≠ 0 :=
  fun e => g.vertical (e ▸ dvd_zero _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
