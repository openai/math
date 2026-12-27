module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cascade.Coeff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.ForgetAb
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CompactSES

/-!
# Arithmetic columns

Regard ordinary cochains (global, local or compact) as engines.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cascade

open _root_.CategoryTheory CategoryTheory Limits
open BSD.Common BSD.SharedCat
open Replay

variable {K : Type} [Field K] [NumberField K] [Places K]
  {S : Finset Nat.Primes}
  {R : Type} [CommRing R]
  {p : Nat.Primes}

open _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex

/-- Engine preserving short exact sequences. -/
def Firm (A : Engine (Domain K S R) (Modules R)) : Prop :=
  ∀ ⦃X Y Z : Domain K S R⦄ ⦃f : X ⟶ Y⦄ ⦃g : Y ⟶ Z⦄,
    CRep.StrictSES f g → IsSES (A.F.map f) (A.F.map g)

variable (R) (r : Ref K) (a : Arms K S)

/-- Global or local cochains. -/
def arm : Engine (Domain K S R) (Modules R) where
  F := CRep.resFunctor (placeInto r a) ⋙ CRep.cochainsFunctor R _
  add := inferInstance
  ge _ := (isStrictlyGE_iff _ _).mpr fun _ ↦ CRep.cochains_isZero_neg

instance : (arm R r a).F.Linear R :=
  inferInstanceAs ((CRep.resFunctor (placeInto r a) ⋙ CRep.cochainsFunctor R _).Linear R)

lemma arm_firm : Firm (arm R r a) := by
  intro _ _ _ _ _ h
  exact (h.res (placeInto r a)).cochains

variable (S)

/-- Ordinary compact cochains. -/
def compact : Engine (Domain K S R) (Modules R) where
  F := CRep.compactFunctor R S r
  add := inferInstance
  ge M := (isStrictlyGE_iff _ _).mpr fun i hi ↦
    Engine.isZero_biprod (CRep.cochains_isZero_neg (M := M) hi)
      (CRep.localCochains_isZero_neg (M := M) (r := r) (show i - 1 < 0 by omega))

instance : (compact S R r).F.Linear R :=
  inferInstanceAs ((CRep.compactFunctor R S r).Linear R)

lemma compact_firm : Firm (compact S R r) := by
  intro _ _ _ _ _ h
  exact h.compact r

/-- Forgetting scalars. -/
def compactAbMap :
    CRep.abFunctor ⋙ (compact S ℤ r).F ⟶ (compact S R r).F ⋙ CRep.forgetComplex R :=
  ⟨fun M ↦ M.compactAb r, fun _ _ f ↦ CRep.compactAb_naturality r f⟩

instance : IsIso (compactAbMap S R r) := by
  have (M : Domain K S R) : IsIso ((compactAbMap S R r).app M) :=
    inferInstanceAs (IsIso (M.compactAb r))
  exact NatIso.isIso_of_isIso_app _

def compactAb :
    CRep.abFunctor ⋙ (compact S ℤ r).F ≅ (compact S R r).F ⋙ CRep.forgetComplex R :=
  asIso (compactAbMap S R r)

/-- Ambient compact; restricts to ordinary. -/
def ambient : Engine (Domain K S R) (Modules R) where
  F := CRep.ambientCompactFunctor R S r
  add := inferInstance
  ge M := (isStrictlyGE_iff _ _).mpr fun i hi ↦
    Engine.isZero_biprod (CRep.ambient_isZero_neg hi)
      (CRep.ambientLocal_isZero_neg (M := M) (r := r) (show i - 1 < 0 by omega))

lemma ambient_firm : Firm (ambient S R r) := by
  intro _ _ _ _ _ h
  exact h.ambientCompact r

def res : (ambient S R r).F ⟶ (compact S R r).F :=
  CRep.ambientCompactResNat R S r

lemma quasi_res (M) : QuasiIso ((res S R r).app M) :=
  CRep.quasiIso_ambientCompactRes r

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cascade
