module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PrimeMatch
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.System

/-!
# Prime calibration of arithmetic directed prices

Charges ordinary-coordinate wires by the rank of the ordinary space;
price bounds at the chosen prime use the measurement multiplier.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.System

open Arith OC Oscillator
open scoped Ac

variable {N : Type}

set_option backward.isDefEq.respectTransparency.types false in
private lemma id_cost {R : Arith} [SlopeTensor R] {W : Set R.Place}
    [∀ v : W, v.val.Central] {Q : System W N} {r} (h : Q.Law r)
    (v : W) (w : Q.world v) (A : R.Bundle) (net : A.Neutral)
    (t : ℝ) (ht : 0 < t) :
    (Q.loc v w).cost (.leaf A 0) (.leaf A t) (aid _) =
      if A.rank = 0 then ⊥ else ↑(t * Real.log A.rank) := by
  have g := net.boundedSlopes
  split
  · rename_i z
    have ib : IsZeroA (C := R.B) A := by
      change IsZeroA A.obj
      exact R.rk_eq_zero_bundle.mp ((R.rank_iso A.iso).trans z)
    have il : aid (C := v.val.L) A = 0 := v.val.atL.map_isZero ib
    rw [il]
    exact (h.loc v w).zero (fun _ => g) (fun _ => g) (.const 0)
  · rename_i nz
    have pos : 0 < A.rank := lt_of_le_of_ne (R.rank_nonneg _) (Ne.symm nz)
    exact (h.wire v w g pos ht.le 0 0).trans (by rw [sub_zero])

variable {s : Scale} {B : Base} [SlopeTensor B.R] {W : Set B.R.Place}
  [cent : ∀ v : W, v.val.Central] {Q : System W N}

/-- Prime calibration on system samples. With `[WireAPI]` use
`(d.good ⊥).neutral_wire` and `(d.good ⊥).rank_wire`. -/
theorem Law.primeCalibration {f : Frame s} (h : Q.Law f.m)
    (d : Realization s B)
    (net : ∀ A, (d.toData.obj A).Neutral)
    (ranks : ∀ A, (d.toData.obj A).rank = A.space.rank)
    (p : Nat.Primes) (hp : B.prime p ∈ W)
    (w : Q.world ⟨_, hp⟩) :
    let v : W := ⟨_, hp⟩
    letI : (B.prime p).Central := cent v
    PrimeCalibration (p := p) d
      ⟨Q.loc v w, (h.loc v w).toLaw⟩
      ((Q.world v).eval w) f := by
  intro v
  let : (B.prime p).Central := cent v
  exact {
    good_atom X := (net (.leaf X)).boundedSlopes
    seeks := by
      rintro a ⟨m, eqn, pos⟩
      exact h.seeks v w a m eqn.symm pos
    bound A C u t ht :=
      h.size_le v w (net A).boundedSlopes (net C).boundedSlopes ht 0 0
    wire X t ht := by
      have hr : (d.atom X).rank = X.rank := ranks (.leaf X)
      rw [← hr]
      exact id_cost h v w _ (net (.leaf X)) t ht
  }

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.System
