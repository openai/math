module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldAction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.Fiber
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Law
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RamificationDefs

/-!
# The laws in the explicit formula

We use **arithmetic** Frobenius throughout, and allow negative powers too.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Common.Law

variable {G : Type*} [Group G] [Finite G]

/-- Uniform law on a subgroup. -/
def subgroup (S : Subgroup G) : Law G := coset S 1

lemma subgroup_apply (S : Subgroup G) (x : G) [Decidable (x ∈ S)] :
    subgroup S x = if x ∈ S then (Nat.card S : ℝ)⁻¹ else 0 := by
  classical
  simp [subgroup, coset_apply]

lemma expect_subgroup {V : Type*} [AddCommMonoid V] [Module ℝ V]
    (S : Subgroup G) [Fintype S] (f : G → V) :
    (subgroup S).expect f = (Nat.card S : ℝ)⁻¹ • ∑ x : S, f x := by
  simp [subgroup, expect_coset]

@[simp] lemma subgroup_bot : subgroup (⊥ : Subgroup G) = point 1 := by
  classical
  ext
  simp [subgroup_apply, point_apply]

end BSD.Common.Law

namespace BSD

open Common

variable {F : Type} [Field F] [NumberField F] [Places F]

namespace FPlace
variable (K : Type) [Field K] [NumberField K] [Algebra K F] (w : FPlace F)

/-- Uniform law on an upper ramification group. -/
def ramDist (r : ℝ) : Law Gal(F/K) :=
  Law.subgroup (w.upper K r)

variable [IsGalois K F]

/-- Uniform law on a coset of inertia by a power of arithmetic Frobenius. -/
def frobDist (j : ℤ) : Law Gal(F/K) :=
  Law.coset (w.inertiaOver K) (w.frobOver K ^ j)

@[simp] lemma frobDist_zero :
    w.frobDist K 0 = Law.subgroup (w.inertiaOver K) := by
  simp [frobDist, Law.subgroup]

end FPlace

namespace Common

variable (F)

theorem nonempty_iPlace : Nonempty (IPlace F) :=
  Nonempty.map IPlace.equivInfinite.symm inferInstance

/-- Finite places over p. -/
abbrev AbovePrime (p : Nat.Primes) :=
  {w : FPlace F // w.below ℚ = ratPlace p}

/-- Law of a uniform element of an upper ramification group,
with the place over p also chosen uniformly. -/
def ramLaw (p : Nat.Primes) (r : ℝ) : Law Gal(F/ℚ) :=
  (Law.uniform (AbovePrime F p)).bind (fun w => w.1.ramDist ℚ r)

/-- Law of conjugation at a uniformly chosen infinite place. -/
def archLaw : Law Gal(F/ℚ) :=
  letI := nonempty_iPlace F
  (Law.uniform (IPlace F)).map (fun w => w.conjOver ℚ)

/-- Law of a uniform lift of a power of arithmetic Frobenius,
with the place over p also chosen uniformly. -/
def frobLaw [IsGalois ℚ F] (p : Nat.Primes) (j : ℤ) : Law Gal(F/ℚ) :=
  (Law.uniform (AbovePrime F p)).bind (fun w => w.1.frobDist ℚ j)

variable {F}
variable {V : Type*} [AddCommMonoid V] [Module ℝ V]

lemma expect_ramLaw (p : Nat.Primes) (r : ℝ) (f : Gal(F/ℚ) → V) :
    (ramLaw F p r).expect f =
      (Nat.card (AbovePrime F p) : ℝ)⁻¹ •
        ∑ w : AbovePrime F p, (w.1.ramDist ℚ r).expect f := by
  rw [ramLaw, Law.expect_bind, Law.expect_uniform]

lemma expect_archLaw [Fintype (IPlace F)] (f : Gal(F/ℚ) → V) :
    (archLaw F).expect f =
      (Nat.card (IPlace F) : ℝ)⁻¹ • ∑ w : IPlace F, f (w.conjOver ℚ) := by
  let := nonempty_iPlace F
  simp [archLaw, Law.expect_uniform]

lemma expect_frobLaw [IsGalois ℚ F] (p : Nat.Primes) (j : ℤ) (f : Gal(F/ℚ) → V) :
    (frobLaw F p j).expect f =
      (Nat.card (AbovePrime F p) : ℝ)⁻¹ •
        ∑ w : AbovePrime F p, (w.1.frobDist ℚ j).expect f := by
  rw [frobLaw, Law.expect_bind, Law.expect_uniform]

end Common

end BSD

end OAI.NumberTheory.BirchSwinnertonDyer
