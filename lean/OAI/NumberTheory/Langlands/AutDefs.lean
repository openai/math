module

public import OAI.NumberTheory.Langlands.MGL.Quot
public import OAI.NumberTheory.Langlands.HilbRepDefs
public import OAI.NumberTheory.Langlands.UnipQ
public import OAI.NumberTheory.Langlands.HilbDual.Loc
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs

/-!
# Unitary cuspidal automorphic representations

We use the spectral convention: occurrence in cuspidal L², with a fixed
unitary character on the split center. The definition uses a single
nonzero diagonal matrix coefficient realized by a continuous square-
integrable cusp function. Indeed irreducibility makes one nonzero vector
cyclic (and Gram matrices of its translates recover its cyclic span);
conversely smoothing in cuspidal L² supplies continuous vectors.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory
open scoped ComplexConjugate

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

local notation "G" => MGL n (Adele F)

namespace MGL

/-- Continuous automorphic L² function on the centered quotient.
Here "automorphic" just means left invariant by rational points. -/
structure IsAutoL2 (f : G → ℂ) : Prop where
  continuous : Continuous f
  rational : ∀ (γ : MGL n F) g, f (rat γ * g) = f g
  split_inv : ∀ t g, f (split n F t * g) = f g
  memLp : MemLp f 2 (autoMeasure n F)

/-- Vanishing constant terms along maximal proper standard parabolics.
Meant for continuous functions invariant under rational points. -/
def IsCuspidal (f : G → ℂ) : Prop :=
  ∀ (a b : ℕ) (h : a + b = n), 0 < a → 0 < b → ∀ g,
    ∫ u : (Blocks.bin a b h).unipotent (Adele F),
      f ((u : G) * g) ∂(Blocks.bin a b h).unipotentDHaar F = 0

/-- Autocorrelation, a matrix coefficient in automorphic L². -/
def l2Corr (f : G → ℂ) (g : G) : ℂ :=
  ∫ x, conj (f x) * f (x * g) ∂autoMeasure n F

/-- Occurrence witnessed by the continuous cusp function `f`. -/
structure Witness (τ : HilbDual G) (f : G → ℂ) : Prop where
  continuous : Continuous f
  rational : ∀ (γ : MGL n F) g, f (rat γ * g) = f g
  phase : ∀ t, ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ g, f (split n F t * g) = z * f g
  memLp : MemLp f 2 (autoMeasure n F)
  cusp : IsCuspidal f
  coeff : l2Corr f ∈ τ.diagonal
  nonzero : l2Corr f 1 ≠ 0

end MGL

/-- Isomorphism class of a unitary cuspidal automorphic representation
of GL(n) over F. Used for positive rank. -/
@[ext]
structure UCusp (F : Type) [Field F] [NumberField F] (n : ℕ) where
  base : HilbDual (MGL n (Adele F))
  occurs : ∃ f, MGL.Witness base f

namespace UCusp

/-- A representative. -/
abbrev rep (π : UCusp F n) : HilbRep G := π.base.rep

lemma unitary (π : UCusp F n) : π.rep.Unitary := π.base.unitary

lemma irred (π : UCusp F n) : π.rep.Irred := π.base.irred

/-- Trivial on the split center. -/
def Centered (π : UCusp F n) : Prop :=
  ∀ t, π.rep.ρ (MGL.split n F t) = 1

/-- Family of local components. -/
abbrev loc (π : UCusp F n) : AutoFamily F n := π.base.loc

end UCusp

end OAI.NumberTheory.Langlands
