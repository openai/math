module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Eval
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Pay

/-!
Payment with clouded denominators: denominators specializing at zero
to a power of p (to 1 in the vertical case).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch

open Nat (Primes)
open PowerSeries

variable (p : Primes) (vertical : Prop) (R : Type) [CommRing R]

def vapor : Submonoid R where
  carrier := {x | ∃ n : ℕ, (vertical → n = 0) ∧ x = (p.val : R) ^ n}
  one_mem' := ⟨0, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨m, hm, rfl⟩ ⟨n, hn, rfl⟩
    exact ⟨m + n, fun h => by simp [hm h, hn h], (pow_add ..).symm⟩

def cloud : Submonoid (PowerSeries R) :=
  (vapor p vertical R).comap constantCoeff

variable {p vertical R}

theorem map_cloud {A : Type} [CommRing A] (φ : R →+* A)
    (f : PowerSeries R) (h : f ∈ cloud p vertical R) :
    map φ f ∈ cloud p vertical A := by
  obtain ⟨n, hn, e⟩ := h
  exact ⟨n, hn, show φ (constantCoeff f) = _ by simp [e]⟩

theorem unit_cloud (hv : vertical) {f : PowerSeries R} (h : f ∈ cloud p vertical R) :
    IsUnit f := by
  obtain ⟨n, hn, e⟩ := h
  simp [isUnit_iff_constantCoeff, e, hn hv]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch
