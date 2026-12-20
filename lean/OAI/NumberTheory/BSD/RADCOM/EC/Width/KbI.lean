module
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.OptI
public import OAI.NumberTheory.BSD.RADCOM.KB
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Gaussian root over KB

We select once and for all the root of minus one with complex image i.
Also: integral root, restriction to valuation subrings.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

def complexRootI : RootI ℂ := ⟨Complex.I, Complex.I_sq⟩

@[simp] theorem complexRootI_val : complexRootI.val = Complex.I := rfl

namespace RootI

variable {A B : Type*} [CommRing A] [CommRing B]
variable {K : Type*} [Field K]

instance [IsAlgClosed K] : Nonempty (RootI K) := by
  obtain ⟨x,h⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (by decide : 0 < 2)
  exact ⟨⟨x,h⟩⟩

theorem map_surjective (f : A →+* B) [Nonempty (RootI A)] [NoZeroDivisors B] :
    Function.Surjective (fun i : RootI A => i.map f) := by
  intro j
  obtain ⟨i⟩ := ‹Nonempty (RootI A)›
  rcases j.eq_or_eq_neg (i.map f) with rfl | rfl
  · exact ⟨i,rfl⟩
  · exact ⟨-i,i.neg_map f⟩

theorem isIntegral (i : RootI A) : IsIntegral ℤ i.val :=
  IsIntegral.of_pow (by decide : 0 < 4) ((i.pow_four).symm ▸ isIntegral_one)

end RootI

/-- The root mapping to i under our complex embedding. -/
def kbRootI : RootI KB :=
  Classical.choose (RootI.map_surjective (algebraMap KB ℂ) complexRootI)

@[simp]
theorem kbRootI_map : kbRootI.map (algebraMap KB ℂ) = complexRootI :=
  Classical.choose_spec (RootI.map_surjective (algebraMap KB ℂ) complexRootI)

@[simp]
theorem kbRootI_val_map : algebraMap KB ℂ kbRootI.val = Complex.I :=
  congrArg RootI.val kbRootI_map

/-- Opt in to Gaussian coefficients for M with our standard choice of root. -/
abbrev kbI : OptI KB := .some kbRootI

@[simp] theorem kbI_isSome : kbI.isSome := trivial

variable {K : Type*} [Field K]

namespace RootI

variable (i : RootI K) (R : ValuationSubring K)

theorem inv_val : i.val⁻¹ = -i.val := inv_eq_of_mul_eq_one_right i.mul_neg_eq

@[simp] theorem val_mem : i.val ∈ R := by
  rcases R.mem_or_inv_mem i.val with h | h
  · exact h
  · rw [i.inv_val] at h
    exact neg_mem_iff.mp h

def valRestrict : RootI R :=
  ⟨⟨i.val,i.val_mem R⟩, Subtype.ext i.sq⟩

@[simp] theorem valRestrict_map : (i.valRestrict R).map R.subtype = i := rfl

@[simp] theorem map_valRestrict (j : RootI R) : (j.map R.subtype).valRestrict R = j := rfl

end RootI

namespace OptI

variable (I : OptI K) (R : ValuationSubring K)

/-- The Gaussian data viewed over a valuation subring. -/
abbrev valRestrict : OptI R := ⟨I.isSome, fun h => (I.get h).valRestrict R⟩

@[simp] theorem valRestrict_isSome : (I.valRestrict R).isSome ↔ I.isSome := Iff.rfl

@[simp] theorem valRestrict_get (h : I.isSome) :
    (I.valRestrict R).get h = (I.get h).valRestrict R := rfl

@[simp] theorem valRestrict_map : (I.valRestrict R).map R.subtype = I := rfl

@[simp] theorem map_valRestrict (J : OptI R) : (J.map R.subtype).valRestrict R = J := rfl

end OptI
end OAI.NumberTheory.BSD.RADCOM
