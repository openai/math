module

public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.FieldTheory.Perfect
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.RingTheory.Valuation.ValuationSubring


noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece

open Filter Topology

scoped instance prime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩

abbrev Gamma (p : Nat.Primes) := Gal(PadicAlgCl p/ℚ_[p])

/-- Valuation in base p. -/
def val (p : Nat.Primes) {K : Type} [NormedField K] (x : K) : WithTop ℝ :=
  if ‖x‖ = 0 then ⊤ else ↑(-Real.log ‖x‖ / Real.log (p : ℕ))

/-- Ring of integers. -/
def integers (F : Type) [NormedField F] [IsUltrametricDist F] : ValuationSubring F where
  carrier := {x | ‖x‖ ≤ 1}
  zero_mem' := norm_zero.trans_le zero_le_one
  one_mem' := norm_one.le
  mul_mem' hx hy := (norm_mul _ _).trans_le <| _root_.le_trans (_root_.mul_le_of_le_one_left (norm_nonneg _) hx) hy
  neg_mem' hx := (norm_neg _).trans_le hx
  add_mem' hx hy := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)
  mem_or_inv_mem' x := by
    change ‖x‖ ≤ 1 ∨ ‖x⁻¹‖ ≤ 1
    exact (le_total ‖x‖ 1).imp id fun h =>
      (norm_inv x).trans_le (inv_le_one_of_one_le₀ h)

/-- C_p and its tilt. Characterized directly by the standard inverse limit description,
including addition, norm and Galois action. -/
structure Caliber (p : Nat.Primes) where
  C : Type
  [normedC : NontriviallyNormedField C]
  [ultraC : IsUltrametricDist C]
  [completeC : CompleteSpace C]
  [closedC : IsAlgClosed C]
  emb : PadicAlgCl p →+* C
  isometry_emb : Isometry emb
  dense_emb : DenseRange emb
  [actionC : MulSemiringAction (Gamma p) C]
  [isometricC : IsIsometricSMul (Gamma p) C]
  smul_emb (g : Gamma p) (x) : g • emb x = emb (g x)
  T : Type
  [normedT : NontriviallyNormedField T]
  [ultraT : IsUltrametricDist T]
  [completeT : CompleteSpace T]
  [charT : CharP T p]
  [closedT : IsAlgClosed T]
  [actionT : MulSemiringAction (Gamma p) T]
  [isometricT : IsIsometricSMul (Gamma p) T]
  coord (n : ℕ) : T →*₀ C
  compat (x n) : coord (n+1) x ^ (p : ℕ) = coord n x
  classify (x : ℕ → C) (hx : ∀ n, x (n+1) ^ (p : ℕ) = x n) :
    ∃! y : T, ∀ n, coord n y = x n
  norm_coord (x) : ‖coord 0 x‖ = ‖x‖
  coord_add (x y n) :
    Tendsto (fun m : ℕ => (coord (n+m) x + coord (n+m) y) ^ ((p : ℕ)^m))
      atTop (𝓝 (coord n (x+y)))
  coord_smul (g : Gamma p) (x n) : coord n (g • x) = g • coord n x
  -- Convenient for the Witt rings
  [charInt : CharP (integers T) p]
  [perfectInt : PerfectRing (integers T) p]

namespace Caliber

attribute [instance] normedC ultraC completeC closedC actionC isometricC
  normedT ultraT completeT charT closedT actionT isometricT charInt perfectInt

abbrev v {p : Nat.Primes} (D : Caliber p) : D.T → WithTop ℝ := val p

end Caliber
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece
