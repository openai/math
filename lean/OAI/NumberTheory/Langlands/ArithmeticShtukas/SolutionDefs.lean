module

public import OAI.NumberTheory.Langlands.SatakeEq.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Repetition and simultaneous equations

Shared definitions for `interpolation`, `repetition` and the P5 main results. `IsRepeating`
records comparisons sufficient for finite interpolation (§5). In place of passing through
measurements on all bounded families we use just:

* pointwise approximation along one repetition (compare Lemma repeat:one on constant families),
* an oscillation comparison along two repetitions for close arguments (cf. Prop. repeat:compatible;
  this is used for the diagonal lemma).

See the interpolation proof. No mass bound is needed once we have these comparisons.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open Extensions

open SatakeEq Filter Topology

/-- Repetition comparisons for a family of complex functions, indexed by `X` (sections).
`acc` chooses representatives of passage to a later speed, `u` is the speed ultrafilter.
The auxiliary `ℕ`-index is used to shrink neighborhoods inside a comparison.
`H` will be the motion group in `n` variables. -/
structure IsRepeating {X H I : Type*} [Group H] [TopologicalSpace H] (m : X → H → ℂ)
    (u : Ultrafilter I) (acc : X → I → X) : Prop where
  repeat_const : ∀ x g, Tendsto (fun i => m (acc x i) g) u (𝓝 (m x g))
  jitter (x : X) {C : Set H} (hc : IsCompact C)
      (g h : I → ℕ → I → H)
      (hg : ∀ i j k, g i j k ∈ C) (hh : ∀ i j k, h i j k ∈ C)
      (close : ∀ U ∈ 𝓝 (1 : H), ∀ᶠ j in atTop, ∀ i k, (g i j k)⁻¹ * h i j k ∈ U)
      {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in u, ∀ᶠ j in hyperfilter ℕ, ∀ᶠ k in u,
      dist (m (acc (acc x i) k) (g i j k)) (m (acc (acc x i) k) (h i j k)) < ε

variable {Z V X : Type*} [Group Z] {n : ℕ}

/-- The translate of a charge evaluated on a section (§5). -/
def reading (w : (Fin n → Z) → ℝ) (move : X → (Fin n → Z) → X)
    (y : X → ℂ) (x : X) (g : Fin n → Z) : ℂ :=
  (w g : ℂ) * y (move x g)

/-- The weight in thm:charge. -/
def weight (t : Z → ℝ) (g : Fin n → Z) : ℝ :=
  Real.exp (-((n : ℝ) - 1) / 2 * ∑ i, t (g i))

/-- Satake identities for all integer powers at the lifts satisfying `p`. -/
def Identities (roots : V → Multiset ℂ) (p : V → Z → Prop)
    (m : (Fin n → Z) → ℂ) : Prop :=
  ∀ v f, p v f → SolvesAt Set.univ (roots v) m f

/-- Satake-equation part of the conclusion of thm:charge. -/
def Interpolates [TopologicalSpace Z] (d : PlacementData Z V)
    (roots : V → Multiset ℂ) (m : X → (Fin n → Z) → ℂ) : Prop :=
  ∃ p, HasLifts d p ∧ (∀ x, Identities roots p (m x)) ∧
    ∀ x (T : Set (Fin n → Z)), T.Finite → ∃ f, Continuous f ∧ Identities roots p f ∧ T.EqOn f (m x)

/-- Conclusion of thm:existence. -/
def HasSolution [TopologicalSpace Z] (d : PlacementData Z V)
    (roots : V → Multiset ℂ) (n : ℕ) : Prop :=
  ∃ m : (Fin n → Z) → ℂ, m 1 = 1 ∧ IsSolution d Set.univ roots m

/-- Satake identity as an identity of charges at a lift (§5, eq:charge).
Used with `m = reading ... y`. -/
def ChargeIdentity (y : X → ℂ) (m : X → (Fin n → Z) → ℂ)
    (r : Multiset ℂ) (f : Z) : Prop :=
  ∀ x (a : ℤ),
    ∑ i : Fin n, m x (Pi.mulSingle i (f ^ a)) = r.zpowerSum a * y x

end OAI.NumberTheory.Langlands.ArithmeticShtukas
