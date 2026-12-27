module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Braced
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Cash
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.PatchEll
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Braced.Rig

/-!
# Rigidity for interpolation

Given vanishing of a normalized class interpolating zero,
derive general uniqueness (no normalization required).
In particular for power-specialization comparisons.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open P6 Patch
open Nat (Primes)
open Brand
open scoped PowerSeries.WithPiTopology

variable {E : EC ℚ} {p : Primes} {τ : Branch p} {y : E.cofShape → ℤ} {h : Γ}
variable {a b : Λ p} {z w : Γ → E.cofShape → Λ p}

theorem Braced.eq_zero (hy : E.Vane (sign τ) y) (hh : E.axle p h ≠ 0)
    (hz : E.Braced τ y h 0 z) :
    z = 0 := by
  exact hz.eq_zero_proof hy hh

theorem Braced.unique (hy : E.Vane (sign τ) y) (hh : E.axle p h ≠ 0)
    (hz : E.Braced τ y h a z) (hw : E.Braced τ y h b w) :
    b • z = a • w := by
  have hg := hz.smul b
  rw [mul_comm b] at hg
  exact sub_eq_zero.mp ((hg.diff (hw.smul a)).eq_zero hy hh)

variable {S : Finset Primes}

/-- Critical interpolation determines the class up to p-power torsion. -/
theorem verse_unique (hy : E.Vane (sign τ) y)
    (hl : Law (E.gear p (wind τ)) z) (hc : Continuous z)
    (hz : E.Verse y p (wind τ) S a z)
    (kl : Law (E.gear p (wind τ)) w) (kc : Continuous w)
    (hw : E.Verse y p (wind τ) S b w) :
    ∃ c : ℤ_[p], c ≠ 0 ∧ Coin (E.gear p (wind τ))
      ((algebraMap _ _ c * b) • z) ((algebraMap _ _ c * a) • w) := by
  have hv : E.Verse y p (wind τ) S 0 (b • z - a • w) := by
    have hg := (hz.smul b).add (hw.smul a).neg
    rwa [mul_comm b, add_neg_cancel, ← sub_eq_add_neg] at hg
  have hv' : E.Verse y p (wind τ) {p} 0 (b • z - a • w) :=
    verse_zero.mpr (verse_zero.mp hv).change_zero
  obtain ⟨h, hh⟩ := E.exists_comm_det p
  have hf := hv'.braced h ((hl.smul _).sub_ring (kl.smul _))
    ((hc.const_smul _).sub (kc.const_smul _))
  rw [mul_zero] at hf
  have he := (E.fasten_coin p (wind τ) h (b • z - a • w)).symm
  rw [hf.eq_zero hy hh, smul_sub, smul_smul, smul_smul] at he
  refine ⟨E.axle p h, hh, ?_⟩
  obtain ⟨x, hx⟩ := he
  rw [zero_add, sub_eq_iff_eq_add, add_comm] at hx
  exact ⟨x, hx⟩

variable {n : ℕ}

theorem cash_unique (hy : E.Vane (sign (n : Branch p)) y)
    (hl : Law (E.gear p (wind (n : Branch p))) z) (hc : Continuous z)
    (hz : E.Verse y p (wind (n : Branch p)) S a z)
    (kl : Law (E.gear p (wind (n : Branch p))) w) (kc : Continuous w)
    (hw : E.Verse y p (wind (n : Branch p)) S b w) :
    Coin ((E.cof.shift n).actQ p)
      (cash p n b • rinse (cash p n) z)
      (cash p n a • rinse (cash p n) w) := by
  obtain ⟨c, hc', h⟩ := verse_unique hy hl hc hz kl kc hw
  have hs := (h.map (cash p n)).smul (c : ℚ_[p])⁻¹
  have hn : (c : ℚ_[p]) ≠ 0 := by simpa
  rwa [cash_gear, rinse_smul, rinse_smul (v := w), map_mul, map_mul, cash_base, smul_smul,
    inv_mul_cancel_left₀ hn, smul_smul, inv_mul_cancel_left₀ hn] at hs

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
