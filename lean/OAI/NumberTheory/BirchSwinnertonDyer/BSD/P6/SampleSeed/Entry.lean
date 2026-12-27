module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Seed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Entry
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.SeedAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.NOSGlobal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GoodAt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ByPlace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.GaussAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Promotion

/-! Support exactly for sample shifts. -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed
open Common P4 CategoryTheory

variable (Y : SampleSeed) (n : ℕ) (S : Finset Nat.Primes)

theorem entry_shift_iff (J : Primary) (e : J.obj ≅ Y.obj n) :
    Entry S J ↔ Y.Supports S := by
  constructor
  · intro h
    rw [supports_iff]
    intro p hp
    obtain ⟨ℓ,hℓ⟩ := exists_ne p
    have hgood := (h p hp).of_iso e
    apply (Y.inertia_iff hℓ).mp
    rw [MatRep.ker_toCRep]
    rintro _ ⟨g,hg,rfl⟩
    have ha : (Y.coeff.shift n).act ℓ ((ratPlace p).loc g) = 1 :=
      hgood.unram hℓ hg
    have χ : cyc ℚ ℓ ((ratPlace p).loc g) = 1 :=
      cyc_inertia (ratPlace p) hℓ.symm ⟨g, hg, rfl⟩
    rw [Coeff.shift_act, χ,
      Units.val_one, one_pow, one_smul] at ha
    exact ha
  · intro h p hp
    suffices hv : Y.coeff.GoodAt p from (hv.shift n).of_iso e.symm
    cases Y with
    | tate => exact Coeff.GoodAt.tate p
    | ell E =>
      exact AV.cof_goodAt ((E.goodAt_iff_degree _).mpr
        (by rw [E.dim_eq_one, mul_one]; exact h p hp))
    | rose => exact (Coeff.GoodAt.tate p).gauss (h p hp)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed
