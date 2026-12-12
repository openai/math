module

public import OAI.NumberTheory.ABC.Witt.Defs
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Simultaneous vanishing: auxiliary polynomial

We seek a single nonzero polynomial in two Witt vectors, of degree ≤ D, that vanishes in
many prescribed directions at once. For each given linear coordinate change its pullback
must have

* high order in the first vector `X`,
* high divisibility by powers of the base slot of `G` after putting `X = G^e`, for each
  positive exponent.

`AuxBound` states the existence of such an auxiliary polynomial (`f₀` of the proof of
`wit:target`). Its construction is the counting argument of §3.1, `wit:count`, with a
simplification to use only second moments (fixing an exact homogeneous weight).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ABC.Count
open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {p s : ℕ} {R : Type*} [CommRing R]

/-- Weight counting the first variable only. -/
def xWt (p : ℕ) (i : Fin 2 × Fin s) : ℝ :=
  if i.1 = 0 then wt p i else 0

/-- Weight counting the base slot of the first variable only. -/
def xBase [NeZero s] (i : Fin 2 × Fin s) : ℝ :=
  if i = (0, 0) then 1 else 0

variable [Fact p.Prime]

/-- Pull back by a linear change of coordinates. -/
def pull (c : Matrix (Fin 2) (Fin 2) (W p s R)) :
    WP (Fin 2) s R →ₐ[R] WP (Fin 2) s R :=
  waeval <| (c.map (W.map C)).mulVec wx

variable (p)

/-- Substitute an `e`th power for the first variable. -/
def powX (e : ℕ) : WP (Fin 2) s R →ₐ[R] WP (Fin 2) s R :=
  waeval (p := p) ![wx 0 ^ e, wx 1]

/-- Conditions (a) and (b) of `wit:count`. -/
def Strong [NeZero s] (ε D : ℝ) (f : WP (Fin 2) s R) : Prop :=
  Low (xWt p) ((1/2 - ε/4) * D) f ∧ ∀ e : ℕ, 0 < e →
    Low xBase ((((e : ℝ) - 1)/2 - ε * e) * D) (powX p e f)

/-- Existence of auxiliary polynomial before differentiation for nonvanishing. -/
def AuxBound : Prop :=
  ∀ {p s T : ℕ} [Fact p.Prime] [NeZero s] {K : Type} [Field K] [CharP K p]
    {ι : Type} [Fintype ι] {ε D : ℝ}, D = T * (p:ℝ)^(s-1) →
    12 + 8 * (Fintype.card ι : ℝ) ≤ ε * Real.log s → 2 ≤ s → s^6 ≤ T →
    0 < ε → ε ≤ 1/100 →
    ∀ c : ι → Matrix (Fin 2) (Fin 2) (W p s K),
      ∃ f : WP (Fin 2) s K, f ≠ 0 ∧ Homog (wt p) D f ∧ ∀ i, Strong p ε D (pull (c i) f)

end OAI.NumberTheory.ABC.Count
