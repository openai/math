module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant.Strain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Ledger
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Blocker

/-!
# The target component
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant
open Common Patch
open Nat (Primes)
local notation "c" => qbarConj

open scoped West

open Duplex Brand
open PowerSeries
open scoped PowerSeries.WithPiTopology
variable {p : Primes}
local notation "L" => Λ p
local notation "Z" => ℤ_[p]
local notation "YZ" => PowerSeries Z
local notation "YL" => PowerSeries L


variable {hp : p.val ≠ 2}
variable (τ : Branch p)

/-- In particular: for OUR elliptic component, the full CM strain is
primitive. Two variables here; see `Concert` for collapse of the second
variable at 0 to a cyclotomic Kato numerator.
-/
theorem Pressure.two_variable (h : Pressure hp) :
    ∃ o, High p o ∧ ∃ B : Strain τ (pearl p) o, B.D.volume ≠ ⊥ ∧ IsUnit B.r := by
  obtain ⟨o,ho,hr⟩ := find_rotor hp
  obtain ⟨G⟩ := ho.unit_gift τ (free_ref hp)
  obtain ⟨B,_⟩ := strain_exists G (by rw [pearl_base]; exact ho.gate)
  obtain ⟨b,hb⟩ := anchors_exists hp
  refine ⟨o,ho,B,?_⟩
  have f := h.strain (τ := τ) hr hb (aim_on hp τ hb)
  rw [part_aim] at f
  exact f B

theorem Pressure.peak_proof (h : Pressure hp) :
    ∃ y D b z r,
      refE.Ledger {evenPrime,p} τ y D b z r ∧ IsUnit b ∧ IsUnit r := by
  obtain ⟨o,ho,B,_,hu⟩ := h.two_variable τ
  rw [← arena_two]
  refine ⟨_,B.D.map constantCoeff,1,B.G.down,constantCoeff B.r,
    ⟨?_,B.G.kato ho.axis one_ne_zero (by simp),?_⟩,isUnit_one, hu.map _⟩
  · rw [← Gift.gear]
    exact B.model.map _
  rw [EC.columns, fare, one_smul, EC.mast]
  simpa [wood,rod,Function.comp_def] using! B.credit_map _ Gift.gear

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Cant
