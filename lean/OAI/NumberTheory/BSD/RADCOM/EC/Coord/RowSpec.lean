module

public import OAI.NumberTheory.BSD.RADCOM.EC.Metric.Band
public import OAI.NumberTheory.BSD.RADCOM.EC.Metric.Gauge
public import OAI.NumberTheory.BSD.RADCOM.EC.Local.Green
public import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Basic
public import OAI.NumberTheory.BSD.RADCOM.EC.Coord.Error
public import OAI.NumberTheory.BSD.RADCOM.EC.Coord.RowCut

public section
set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Curve

variable (E : Curve)

open OAI.NumberTheory.RankCircuits.EC (Pt)
open scoped Matrix

/-- Arithmetic part. -/
structure JetRowsInt (F : NF) (S : Finset Nat.Primes) {n : ℕ}
    (J : Matrix (Fin n) (Fin n) KB) : Prop where
  unit : IsUnit J
  integral (i j) : IsIntegral ℤ (J i j)
  field (i j) : J i j ∈ F
  det_abs {p} (hp : E.Good p) (hS : p ∈ S) (v : Abs (some p)) : v.abs J.det = 1

theorem JetRowsInt.one (F : NF) (S : Finset Nat.Primes) (n : ℕ) :
    E.JetRowsInt F S (1 : Matrix (Fin n) (Fin n) KB) where
  unit := isUnit_one
  integral i j := by
    rw [Matrix.one_apply]
    split
    · exact isIntegral_one
    · exact isIntegral_zero
  field i j := by rw [Matrix.one_apply]; split <;> simp
  det_abs _ _ _ := by simp

/-- Proper prefixes encode jet vanishing; final row to complete a basis. -/
structure JetRowsFlag (P : E.Point KB) {n : ℕ}
    (J : Matrix (Fin n) (Fin n) KB) : Prop where
  unit : IsUnit J
  van {k : ℕ} (hk : k < n) (x) :
    cutRows k J *ᵥ x = 0 ↔ E.Van P.toProj k (E.bandSec KB n x)

/-- Estimates. Second cost includes the peak improvement. -/
structure JetRowsArch (P : E.Point KB) (C D : ℝ) {n : ℕ}
    (J : Matrix (Fin n) (Fin n) KB) : Prop where
  bound (v : Abs none) (i j) :
    v.abs (J i j) ≤ Real.exp (n * E.height P + C * jetErr n i.val + D * √n)
  peak {σ : Emb KB none} {a : Pt} {B c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) {x : Fin n → KB}
      (h : ∀ Q : E.Point KB,
        (n • E.theta KB).size σ.av (E.bandSec KB n x) Q.toProj ≤
          B * Real.exp (-c * n * dist (E.arch σ Q) a ^ 2))
      (i : Fin n) :
    σ.av.abs ((J *ᵥ x) i) ≤ B * Real.exp
      (-c * n * dist (E.arch σ P) a ^ 2 +
        n * E.height P + C * jetErr n i.val + D * √n)

@[expose] def JetDOK (C D : ℝ) (F : NF) (S : Finset Nat.Primes) : Prop :=
  ∀ P ∈ E.rational F, ∀ n, ∃ J : Matrix (Fin n) (Fin n) KB,
    E.JetRowsInt F S J ∧ E.JetRowsFlag P J ∧ E.JetRowsArch P C D J

@[expose] def JetCOK (C : ℝ) : Prop :=
  ∀ (F : NF) (S : Finset Nat.Primes), ∃ D : ℝ, 0 ≤ D ∧ E.JetDOK C D F S

end OAI.NumberTheory.BSD.RADCOM.Curve

namespace OAI.NumberTheory.BSD.RADCOM

class JetRowThm : Prop where
  exists_jetRows (E : Curve) : ∃ C : ℝ, 0 ≤ C ∧ E.JetCOK C

end OAI.NumberTheory.BSD.RADCOM
