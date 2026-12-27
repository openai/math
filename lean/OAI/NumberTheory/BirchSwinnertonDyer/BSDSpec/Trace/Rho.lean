module

public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RepresentationTheory.Character
public import Mathlib.RepresentationTheory.Semisimple
public import Mathlib.Topology.Defs.Basic


set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace

/-- Finite dimensional complex representation. -/
structure Rho (G : Type) [Group G] where
  carrier : Type
  [addCommGroup : AddCommGroup carrier]
  [mod : Module ℂ carrier]
  [finite : FiniteDimensional ℂ carrier]
  ρ : Representation ℂ G carrier

namespace Rho

variable {G : Type} [Group G]

attribute [instance] addCommGroup mod finite

instance : CoeSort (Rho G) Type := ⟨carrier⟩

abbrev of {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (ρ : Representation ℂ G E) : Rho G where
  carrier := E
  ρ := ρ

abbrev zero (G : Type) [Group G] : Rho G := of (.trivial ℂ G (Empty → ℂ))

abbrev triv (G : Type) [Group G] : Rho G := of (.trivial ℂ G ℂ)

variable (V W : Rho G)

def dim : ℕ := Module.finrank ℂ V

def char : G → ℂ := V.ρ.character

/-- Spectrum with algebraic multiplicities. -/
def roots (g : G) : Multiset ℂ := (V.ρ g).charpoly.roots

abbrev pull {H : Type} [Group H] (f : H →* G) : Rho H := of (V.ρ.comp f)

abbrev prod : Rho G := of (V.ρ.prod W.ρ)

abbrev tprod : Rho G := of (V.ρ.tprod W.ρ)

abbrev dual : Rho G := of V.ρ.dual

abbrev twist (χ : G →* ℂ) : Rho G := of (E := V) {
  toFun g := χ g • V.ρ g
  map_one' := by simp
  map_mul' _ _ := by rw [map_mul, map_mul, smul_mul_smul_comm]
}

abbrev line (χ : G →* ℂ) : Rho G := (triv G).twist χ

abbrev Iso : Prop := Nonempty (V.ρ.Equiv W.ρ)

def homDim : ℕ := Module.finrank ℂ (V.ρ.IntertwiningMap W.ρ)

def invDim : ℕ := Module.finrank ℂ V.ρ.invariants

abbrev Irred : Prop := V.ρ.IsIrreducible

abbrev Semisimple : Prop := V.ρ.IsSemisimpleRepresentation

def Artin [TopologicalSpace G] : Prop := IsOpen (V.ρ.ker : Set G)

/-- Semisimplification, characterized by `RhoGoal`. -/
def ss : Rho G := Classical.epsilon (h := ⟨V⟩) (fun W =>
  W.Semisimple ∧ W.char = V.char ∧ V.ρ.ker ≤ W.ρ.ker)

end Rho

def RhoGoal : Prop :=
  ∀ {G : Type} [Group G] (V : Rho G),
    V.ss.Semisimple ∧ V.ss.char = V.char ∧ V.ρ.ker ≤ V.ss.ρ.ker ∧
    ∀ W : Rho G, W.Semisimple → W.char = V.char → W.Iso V.ss

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace
