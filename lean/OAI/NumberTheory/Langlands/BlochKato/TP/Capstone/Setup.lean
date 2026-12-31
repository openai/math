module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Model
public import OAI.NumberTheory.Langlands.BlochKato.TP.Bright
public import OAI.NumberTheory.Langlands.BlochKato.TP.PRep
public import OAI.NumberTheory.Langlands.GeoFrobenius
public import OAI.NumberTheory.Langlands.MotionPoint
public import OAI.NumberTheory.Langlands.PlacesRational

/-!
# Setup station: the two coefficients and their arithmetic meaning

Inputs `V` (the original p-adic representation over the closure) and `ι`.
Read off the exact coefficient match used at the two ends:
* `U` is a complex compact action, with explicit arithmetic trace
  (arithmetic Frobenius, positive-time convention, all powers).
* `Y` its underlying real action (literal real/imaginary convention).
* `PX` is the direct sum of `n` copies of `Y`.
* `P` is the integral representation on matching matrix size,
  rationally the restriction of scalars of one model of `V` over
  a p-adic coefficient field of degree `2*n`.

Here `Y` and `PX` do not include the time factor (weight applied
separately). `ins` and `test` are component inclusions/projections.
Cf. P9 discussion of END and th:Exact.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Capstone

open Filter TimeGroup

set_option autoImplicit false

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    {p : ℕ} [Fact p.Prime] (ι : QpBar p ≃+* ℂ) (V : FRep (QpBar p) (AbsGal ℚ))
    {D J : Type} [Fintype D] [DecidableEq D] [Fintype J] [DecidableEq J]
    (U : K → Matrix D D ℂ)
    (Y : K → Matrix (D × Fin 2) (D × Fin 2) ℝ)
    (PX : K → Matrix (D × J) (D × J) ℝ)
    (P : AbsGal ℚ → Matrix (D × J) (D × J) ℤ_[p])
    {n : ℕ}
    (ins : Fin n → Matrix (D × J) (D × Fin 2) ℝ)
    (test : Fin n → Matrix (D × Fin 2) (D × J) ℝ)

/-- Arithmetic and coordinate checks on the two coefficients. -/
structure Setup : Prop where
  dim : Fintype.card D = V.dim
  positive : 0 < n
  width : Fintype.card J = 2 * n
  lit : Lit U
  trace : ∀ᶠ q : Nat.Primes in cofinite,
    let v := FinPlace.ratEquiv.symm q
    ∀ y : PlacePt K, y.rational = v.toPlace →
      ∀ z ∈ y.D, ∀ j : ℕ, scale z = (q.val : ℝ) ^ j →
        (Real.sqrt (scale z) : ℂ) * (U z.2).trace = ι (V.char (v.aFrob ^ j))
  realify (g : K) (i j : D) :
    Y g (i, 0) (j, 0) = (U g i j).re ∧ Y g (i, 0) (j, 1) = -(U g i j).im ∧
    Y g (i, 1) (j, 0) = (U g i j).im ∧ Y g (i, 1) (j, 1) = (U g i j).re
  Y_continuous : Continuous Y
  Y_one : Y 1 = 1
  Y_mul g h : Y (g*h) = Y g * Y h
  PX_continuous : Continuous PX
  PX_one : PX 1 = 1
  PX_mul g h : PX (g*h) = PX g * PX h
  split i j : test i * ins j = if i = j then 1 else 0
  full : ∑ i, ins i * test i = 1
  ins_eq i g : PX g * ins i = ins i * Y g
  test_eq i g : Y g * test i = test i * PX g
  P_continuous : Continuous P
  P_one : P 1 = 1
  P_mul g h : P (g*h) = P g * P h
  model : Solo.Model V (pRep ⟨⟨P, P_one⟩, P_mul⟩) (2 * n)

end OAI.NumberTheory.Langlands.BlochKato.TP.Capstone
