module

public import OAI.NumberTheory.Langlands.LFuncBasic
public import OAI.NumberTheory.Langlands.MerUnits.Local

/-!
# The L-function and its completion

This file defines meromorphic L-functions from Euler data that admit continuation.

* `L` means the **finite** L-function.
* `completed` includes gamma factors and the conductor power `C^(s/2)`.
* `completedCentered` includes gamma factors and `C^((s-1/2)/2)`.

These are total as terms; use with the hypothesis `HasContinuation`, which includes
polynomial growth of local roots and a uniform bound on the number per place.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EulerData

open _root_.NumberField Filter
open scoped ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
variable (D : EulerData K)

/-- Local L-factor at a finite place. -/
def localFinite (v : FinPlace K) : MerUnits :=
  .ofRoots v.q (D.roots v)

/-- Local L-factor at an infinite place. -/
def localInfinite (v : InfinitePlace K) : MerUnits :=
  .ofShifts (D.arch v)

/-- Product of all the infinite-place factors. -/
def archFactor : MerUnits := .ofShifts D.shifts

/-- Conductor power `C^(s/2)`. -/
def conductorFactor : MerUnits :=
  .expLinear ((Real.log D.conductor : ℂ) / 2)

/-- Product of all the finite-place factors, for `s` far to the right. -/
def eulerProduct (s : ℂ) : ℂ :=
  ∏' v : FinPlace K, D.localFinite v s

/-- Meromorphic continuation, including growth of roots to ensure convergence of
the product in a right half-plane. -/
structure Continues (f : MerUnits) : Prop where
  exists_growth : ∃ σ, D.HasGrowth σ
  eventuallyEq : f =ᶠ[comap Complex.re atTop] D.eulerProduct

/-- The Euler product admits meromorphic continuation. -/
def HasContinuation : Prop := ∃ f, D.Continues f

open Classical in
/-- Finite L-function, meaningful under `HasContinuation`. -/
@[no_expose] def L : MerUnits :=
  if h : D.HasContinuation then Classical.choose h else 1

lemma HasContinuation.continues {D : EulerData K} (h : D.HasContinuation) :
    D.Continues D.L := by
  rw [L, dite_eq_left h]
  exact Classical.choose_spec h

/-- Completion with conductor power `C^(s/2)`. -/
def completed : MerUnits :=
  D.conductorFactor * D.archFactor * D.L

/-- Completion with conductor power `C^((s-1/2)/2)`. -/
def completedCentered : MerUnits :=
  D.conductorFactor.translate (-(1/2)) * D.archFactor * D.L

/-- Equation reflecting in `Re s = 1/2`, with given root number (of modulus one).
Intended for use with `HasContinuation` as separate hypothesis. -/
structure HasFE (ε : ℂˣ) : Prop where
  norm_eq_one : ‖(ε : ℂ)‖ = 1
  eqn (s : ℂ) : D.completed s = ε * conj (D.completed (1 - conj s))

end OAI.NumberTheory.Langlands.EulerData
