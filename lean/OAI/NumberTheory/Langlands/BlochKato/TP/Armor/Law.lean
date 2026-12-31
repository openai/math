module

public import OAI.NumberTheory.Langlands.FinPlace.Relative
public import OAI.NumberTheory.Langlands.PlacesGalois
public import OAI.NumberTheory.Langlands.PlacesLocal
public import OAI.NumberTheory.Langlands.LocalFieldDegree
public import OAI.NumberTheory.Langlands.GField.Qi
public import OAI.NumberTheory.Langlands.PrimeDefs
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.Topology.Instances.Matrix

/-!
# Input data for the finite-coefficient motions
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Armor

/-- A large enough set of places for paying the motion tariff, and
having clean wind behavior away. -/
structure Safe (p : ℕ) (S : Finset (Place ℚ)) : Prop where
  prime (v : FinPlace ℚ) : v.p.val = p → v.toPlace ∈ S
  arch (v) : Place.infinite v ∈ S
  pitch (v : FinPlace ℚ) : v.toPlace ∉ S → 4 < logPrime v.p
  qi (v : FinPlace ℚ) : v.toPlace ∉ S → v.Unram GField.qi

variable {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]

/-- Continuous representation unramified outside S. -/
structure Sound (ρ : AbsGal ℚ → Matrix I I ℤ_[p]) (S : Finset (Place ℚ)) : Prop where
  one : ρ 1 = 1
  mul (g h) : ρ (g * h) = ρ g * ρ h
  cont : Continuous ρ
  unram (v : FinPlace ℚ) (hv : v.toPlace ∉ S) (σ) (hσ : σ ∈ AbsGal.inertia v.Comp) :
    ρ (v.loc.galMap σ) = 1
