module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierBasic
public import Mathlib.Analysis.Matrix.Normed

/-!
# Exact torus quantization

We use spatial and frequency coordinates in `X d`; periods 2π. A raw symbol is a function of
the pair `(x, ξ)`, periodic in x (on the cover). The quantization parameter `τ` is 0 for left,
1/2 for Weyl. Operators act on Fourier coefficients in the convention.

These are total operations. Summability, composition etc. will require symbol bounds.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO

set_option autoImplicit false

@[expose] public section
noncomputable section

open Torus

abbrev Symb (d : ℕ) (E : Type := ℂ) := (X d × X d) → E

variable {d : ℕ}

/-- Partial Fourier coefficients of a symbol in x. -/
def hat (a : Symb d) (ξ : X d) : D d :=
  fc fun x => a (x, ξ)

/-- Frequency transfer matrix; output index first. -/
def kernel (τ : ℝ) (a : Symb d) (k l : Z d) : ℂ :=
  hat a (lat l + τ • lat (k - l)) (k - l)

/-- Torus pseudo-differential operator (on Fourier coefficients). -/
def op (τ : ℝ) (a : Symb d) (u : D d) : D d :=
  fun k => ∑' l, kernel τ a k l * u l

/-- Change quantization convention on symbol classes: `op τ a = op σ (rebase (τ-σ) a)`. -/
def rebase (s : ℝ) (a : Symb d) : Symb d :=
  fun z => ∑' k, wave (lat k) z.1 * hat a (z.2 + s • lat k) k

/-- Exact product: `op τ (comp τ a b) u = op τ a (op τ b u)` on Sobolev inputs.

This product is associative on symbols themselves, not just modulo smoothing.
Evaluating the exact symbols on all translated frequency lattices gives a faithful
representation by families of matrices. -/
def comp (τ : ℝ) (a b : Symb d) : Symb d :=
  fun z => ∑' kl : Z d × Z d, wave (lat (kl.1 + kl.2)) z.1 *
    (hat a (z.2 + (1 - τ) • lat kl.2) kl.1 * hat b (z.2 + (-τ) • lat kl.1) kl.2)

/-! We give these operations for rectangular matrix symbols too, by acting componentwise.
For norms we use `open scoped Matrix.Norms.Elementwise`. -/

variable {ι κ ν : Type}

/-- Entry extraction. -/
def entry (a : Symb d (Matrix ι κ ℂ)) (i : ι) (j : κ) : Symb d :=
  fun z => a z i j

def opM [Fintype κ] (τ : ℝ) (a : Symb d (Matrix ι κ ℂ)) (u : κ → D d) : ι → D d :=
  fun i => ∑ j, op τ (entry a i j) (u j)

def rebaseM (s : ℝ) (a : Symb d (Matrix ι κ ℂ)) : Symb d (Matrix ι κ ℂ) :=
  fun z => Matrix.of fun i j => rebase s (entry a i j) z

def compM [Fintype κ] (τ : ℝ) (a : Symb d (Matrix ι κ ℂ)) (b : Symb d (Matrix κ ν ℂ)) :
    Symb d (Matrix ι ν ℂ) :=
  fun z => Matrix.of fun i k => ∑ j, comp τ (entry a i j) (entry b j k) z

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO
