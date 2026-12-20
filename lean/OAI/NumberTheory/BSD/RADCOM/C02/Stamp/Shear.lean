module
public import OAI.NumberTheory.HeckeWeil.T.Generator

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Stamp.Shear

open OAI.NumberTheory.HeckeWeil.T
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open scoped Classical

variable {K : Type} [Field K] {R X Z : Type}

/-- A tensor has a row leg with moves at the center.
For each matrix unit `E_{j,i}`, its action on the row leg can be
realized by a center leg matrix of controlled cost.

`X` arbitrary spectator columns, `Z` center columns with score `t`.
-/
def Mobile (C : Tariff K) (t : Z → ℝ) (T : R × X × Z → K) (cost : ℝ) : Prop :=
  ∀ i j : R, ∃ M : Matrix Z Z K,
    (∀ y z, C.scalar (M y z) ≤ ↑(cost - t y + t z : ℝ)) ∧
    ∀ r x y, ∑ᶠ z, M y z * T (r,x,z) = if r = j then T (i,x,y) else 0

def q {C : Tariff K} (P : Price Site C) [Finite R] [Finite X] [Finite Z]
    (V : View Site X) (s : X → ℝ) (t : Z → ℝ) (T : R × X × Z → K)
    (e : Site) (J : ℝ) : WithBot ℝ :=
  P.score ((View.atom (J • e) R).prod (V.prod (View.atom 0 Z)))
    (fun p => s p.2.1 + t p.2.2) T + ↑(-(J * Real.log (Nat.card R)) : ℝ)


class Estimate : Prop where
  bound {K : Type} [Field K] [CharZero K] {C : Tariff K} (na : ¬ C.arch)
      (P : Price Site C) {R X Z : Type} [Finite R] [Finite X] [Finite Z] [Nonempty R]
      {V : View Site X} {s : X → ℝ} (hV : V.Separates) (hs : V.Score s)
      {t : Z → ℝ} {T : R × X × Z → K} {B : ℝ} (hB : 0 ≤ B)
      (mob : Mobile C t T (2*B))
      {e : Site} (unit : ‖e‖ = 1) {J H : ℝ} (hJ : 0 < J) (h : J ≤ H) :
      q P V s t T e H ≤ q P V s t T e J ∧
      q P V s t T e J ≤ q P V s t T e H + ↑(8 * B^2 / J : ℝ)

end OAI.NumberTheory.BSD.RADCOM.Stamp.Shear
