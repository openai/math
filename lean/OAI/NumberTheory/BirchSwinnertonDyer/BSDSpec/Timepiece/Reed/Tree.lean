module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.DiscTree
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.LensAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Grove.Readings

/-!
# Readings of the disc tree
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed

open BSD BSD.Common.Hodge BSD.P3

variable {p : Nat.Primes} {M : Type}

open CategoryTheory SharedCat in
/-- Disc tree (recovery and intersection formula). -/
theorem Gauss.tree {C : Type 1} [SmallCategory C] [Abelian C] [Length C]
    {L : Levels} {W : Windows p (len : C → ℝ) L} {S : Stack (Cp p) M W}
    (h : Gauss S) (μ : M) {i : L.Index} (hi : 0 < i.m) : DiscTree S μ i := by
  exact Grove.readings h μ hi

/-! ## Unary prices -/

open Filter Topology
open scoped NNReal Classical

variable (τ : Tuning) {w : M → ℝ} {μ : M} (hw : 0 < w μ)
include hw

theorem bill_pair (a b : Ball (Cp p)) (d e : ℝ)
    (h : ↑(min a.depth b.depth) ≤ chord p a.center b.center) :
    bill τ w {oneTest μ a d, oneTest μ b e} =
      (∫ x in 0..w μ, max 0 (max (d - x * a.depth) (e - x * b.depth))) / w μ := by
  exact Grove.bill_pair τ hw a b d e h

theorem bill_one (a : Ball (Cp p)) (d : ℝ) :
    bill τ w {oneTest μ a d} = (∫ x in 0..w μ, max 0 (d - x * a.depth)) / w μ := by
  exact Grove.bill_one τ hw a d

theorem mul_bill_one (a : Ball (Cp p)) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ w μ) :
    w μ * bill τ w {oneTest μ a (a.depth*s)} = a.depth * s ^ 2 / 2 := by
  exact Grove.mul_bill_one τ hw a hs hs'

theorem tendsto_bill_steep (a : Center (Cp p)) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ w μ)
    {D : ℝ} (hD : 0 ≤ D) :
    Tendsto (fun r : ℝ≥0 =>
      let T := oneTest μ ⟨a, r, r.2⟩ (r*s)
      bill τ w {.tail D, T} - bill τ w {T}) atTop (𝓝 (D * (1 - s / w μ))) := by
  exact Grove.tendsto_bill_steep τ hw a hs hs' hD

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed
