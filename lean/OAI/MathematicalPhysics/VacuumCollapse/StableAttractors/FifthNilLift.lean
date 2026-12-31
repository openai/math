module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthNilJetCosts
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.FifthNilSheet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ShortWave.FourthPathShortDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.FourthAxialComplex
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeff

/-!
# Jet lift: definitions

Real and complex arrays passed to the asymptotic-jet differential ring at
a point of spacetime. The relations `CJ` (complex fields) and `RJ` (real fields)
express matching the given complex jets, and include differentiability and
moderateness to every order, componentwise.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

variable {ι : Type}

namespace Scale

variable (K : Scale)

abbrev J4 := K.J (Fin 4) ℂ

def diff4 : Diff (Fin 4) K.J4 := Diff.jet _ _

def CJ (x : ℋ (X 4)) (f : ℋ (X 4 → ι → ℂ)) (j : ι → K.J4) : Prop :=
  ∀ i, K.HasJet x (fun y => f y i) (j i)

def RJ (x : ℋ (X 4)) (f : ℋ (X 4 → ι → ℝ)) (j : ι → K.J4) : Prop :=
  K.CJ x (fun y i => Complex.ofReal (f y i)) j

def jetC4 (x : ℋ (X 4)) (f : ℋ (X 4 → ι → ℂ)) : ι → K.J4 :=
  fun i => K.jet x (fun y => f y i)

def jetR4 (x : ℋ (X 4)) (f : ℋ (X 4 → ι → ℝ)) : ι → K.J4 :=
  K.jetC4 x (fun y i => Complex.ofReal (f y i))

end Scale

namespace ER

/-- The reduced state lifts to a sheet over the differential ring, with
denominators invertible. -/
structure Frozen.Lift (K : Scale) (x : ℋ (X 4)) (fr : ℋ Frozen)
    (g : ℋ TenF) (s : Sheet K.J4) : Prop where
  jet : K.RJ x (fr.sheet g) s
  good : s.Good

end ER

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
