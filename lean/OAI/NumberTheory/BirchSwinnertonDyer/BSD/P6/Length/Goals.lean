module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length.Port
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.MagDefs
public import Mathlib.RingTheory.Ideal.Height


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length

open Common Function CategoryTheory
open Nat (Primes)

variable {R : Type} [CommRing R] {S : Finset Primes}

/-- Primes at which we impose the unramified local condition. -/
abbrev Away (p : Primes) (S : Finset Primes) := {q : Primes // q ∈ S ∧ q ≠ p}

abbrev localAt (M : CRep R (GalS ℚ S)) (q : Primes) :=
  M.loc (.canon ℚ) (.finite (ratPlace q))

abbrev restriction (M : CRep R (GalS ℚ S)) (q : Primes) (i : ℤ) :
    M.H i →ₗ[R] (localAt M q).H i :=
  (HomologicalComplex.homologyMap (M.locAt (.canon ℚ) (.finite (ratPlace q))) i).hom

abbrev restrictionAway (p : Primes) (M : CRep R (GalS ℚ S)) (i : ℤ) :=
  LinearMap.pi (fun q : Away p S => restriction M q i)

/-- Kernel of restriction from global H² to local H² at places away from p. -/
abbrev minimal (p : Primes) (M : CRep R (GalS ℚ S)) :=
  LinearMap.ker (restrictionAway p M 2)

/-- Mapping anchored cocycles to classes. -/
def forgetPr (M : CRep R (GalS ℚ S)) : M.Pr →ₗ[R] M.H1 :=
  CRep.H1.mk.comp
    ({ toFun := fun z => ⟨z.val,z.property.1⟩
       map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } : M.Pr →ₗ[R] M.Z1)

/-- Generation of det⁻¹ of the plus complex by (y ∧ z)/b. -/
structure Captures (M : CRep R (GalS ℚ S)) (y z : M.Pr) (b : R) : Prop where
  amplitude (i : ℤ) : i ≠ 1 → i ≠ 2 → Subsingleton (M.plusH i)
  coherent (i : ℤ) : Module.Finite R (M.plusH i)
  reads : Nonempty (M.Pr ≃ₗ[R] M.plusH 1)
  independent : LinearIndependent R ![y,z]
  at_prime (v : Ideal R) [v.IsPrime] (height : v.height = 1) :
    gauge v.primeCompl (M.Pr ⧸ Submodule.span R (Set.range ![y,z])) =
      gauge v.primeCompl (R ⧸ Ideal.span {b}) + gauge v.primeCompl (M.plusH 2) ∧
    gauge v.primeCompl (M.plusH 2) ≠ ⊤

abbrev localized (T : Submonoid R) {A B : Type} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] (f : A →ₗ[R] B) :
    LocalizedModule T A →ₗ[Localization T] LocalizedModule T B :=
  (Port.std T A).map (Port.std T B) f

/-- Zeta lengths in the localized modules. X on the varying lattice,
Y on the standard lattice, C minimal H² on the varying lattice.
Here z is b times the normalized class on the standard lattice,
and r(v) the sign-projected input coordinate on the standard lattice.
The equation asserts inclusion of all zeta classes, and the length
of the quotient by them computes the length of C. -/
def Settled {V X Y : Type} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    (i : X →ₗ[R] Y) (z : Y) (b : R) (r : V → R)
    (C : Type) [AddCommGroup C] [Module R C] : Prop :=
  Nonempty (X ≃ₗ[R] R) ∧ Module.length R C ≠ ⊤ ∧
    ∃ w : V → X, (∀ v x, b • i x = r v • z ↔ x = w v) ∧
      Module.length R (X ⧸ Submodule.span R (Set.range w)) = Module.length R C

/-- Assertion that local H¹ has only unramified classes away from p,
so that global H¹ and `minimal` give minimal cohomology. -/
def FullyUnram (p : Primes) (M : CRep R (GalS ℚ S)) : Prop :=
  ∀ q : Primes, q ≠ p → ∀ z : (localAt M q).Z1, ∃ x,
    ∀ g ∈ localInertia (ratPlace q).Completion, z g = (localAt M q).ρ g x - x

/-- Zeta length assertion on a lattice Mk mapping into M. -/
structure Settlement (p : Primes) {Mk M : CRep R (GalS ℚ S)} (i : Mk ⟶ M)
    (z : M.H1) (b : R) {V : Type} (r : V → R) : Prop where
  unram : FullyUnram p Mk
  at_prime (v : Ideal R) [v.IsPrime] (height : v.height = 1) (away : (2 : R) ∉ v) :
    Settled (localized v.primeCompl i.H1) (LocalizedModule.mk z 1)
      (algebraMap R _ b) (fun x => algebraMap R _ (r x))
      (LocalizedModule v.primeCompl (minimal p Mk))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length
