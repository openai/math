module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.SRep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep.MatLattice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.MagDefs

/-!
# The magnitude and fullness for based coefficients

Fullness: strict cocycles (vanishing at conjugation) have the expected dimension.
Magnitude: signed logarithmic colength of the given columns for the relative determinant.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff
open Common
open Function

variable (V : Coeff) (S : Finset Nat.Primes) (p : Nat.Primes)

local notation "Γ" => GalAbs ℚ
local notation "R" => ℤ_[p]
local notation "K" => ℚ_[p]

/-- Local extremes vanish at rational level. -/
structure Rigid : Prop where
  h0 (q) : Subsingleton (V.atPrime q p).V.invariants
  h2 (q) : Subsingleton ((V.atPrime q p).V.H 2)

/-- Euler factor at points of unramified descent, evaluated at one.
Uses geometric (= arithmetic inverse) Frobenius. -/
def seep (q : Nat.Primes) : K :=
  (1 - (V.atPrime q p).rational.act ((localFrob ℚ_[q])⁻¹)).det

lemma seep_det (q : Nat.Primes) :
    V.seep p q =
    LinearMap.det (1 - (V.atPrime q p).V.ρ (localFrob ℚ_[q])⁻¹) := by
  rw [seep, ← LinearMap.det_toLin', map_sub, Matrix.toLin'_one]
  rfl

abbrev sDrops : Submodule K (Γ → V.ι → K) :=
  (V.matRep p).V.PrAbs

def Full : Prop :=
  Module.finrank K (V.sDrops p) = Nat.card V.ι

variable {ι : Type} (z : ι → Γ → V.ι → ℚ_[p])

variable {S p} in
abbrev prLift (h : V.Small S p) :=
  (V.repS h).prLift (V.matRep p).zInc.hom

open Classical in
def Mag : ℤ :=
  if h : V.Small S p then (V.repS h).mag (V.matRep p).zInc.hom z else 0

lemma Mag_eq (h : V.Small S p) :
    V.Mag S p z = (V.repS h).mag (V.matRep p).zInc.hom z := by
  rw [Mag,_root_.dite_eq_left h]

lemma Mag_eq_weight (h : V.Small S p) :
    V.Mag S p z =
      ZWeight.weight p (V.prLift h) z - (V.repS h).shortfall :=
  V.Mag_eq S p z h

variable (d : Nat.Primes → ℚ)

variable {V S} in
lemma Small.mono {p} {T : Finset Nat.Primes} (h : V.Small S p) (le : S ⊆ T) :
    V.Small T p :=
  fun v hv => h v (fun h' => hv (le h'))

/-- Compatibility of Euler factors away from the punctures. -/
structure Falls (d : Nat.Primes → ℚ) (S : Finset Nat.Primes) : Prop where
  small (p : Nat.Primes) : V.Small (insert p S) p
  seep (p q : Nat.Primes) : q ≠ p → q ∉ S → V.seep p q = d q

variable {V S d} in
lemma Falls.mono {T : Finset Nat.Primes} (h : V.Falls d S) (le : S ⊆ T) :
    V.Falls d T where
  small p := (h.small p).mono (Finset.insert_subset_insert p le)
  seep _ _ ne nq := h.seep _ _ ne (fun h' => nq (le h'))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff
