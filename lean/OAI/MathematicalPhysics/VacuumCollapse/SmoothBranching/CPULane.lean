module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalParam
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Option

/-!
# Lanes (Cg)

Ordinary and dark emission lanes, grouped along two receive axes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

namespace CPU

/-- Ordinary lane `(a, none)`, or dark lane `(a, some (c,n))` at offset `c`. -/
abbrev Lane := Fin 2 × Option (ℕ × ℕ)

/-- Receive axis. -/
def Lane.a (l : Lane) : Fin 2 := l.1

/-- Offset, in stacks back from write stack to sensing stack. -/
def Lane.offset (l : Lane) : ℕ := l.2.elim 0 Prod.fst

/-- Write position in atoms relative to sensing stack boundary. -/
def Lane.delay (r : ℕ) (l : Lane) : ℕ := l.offset * (6 * r) + 2 * r

/-- Lanes through offset `N` inclusive and array size `R`. -/
def lanes (N R : ℕ) : Finset Lane :=
  Finset.univ ×ˢ Finset.insertNone (Finset.range (N+1) ×ˢ Finset.range R)

lemma card_lanes (N R : ℕ) : (lanes N R).card = 2*((N+1)*R+1) := by
  simp [lanes]

lemma mem_lanes_ordinary (N R : ℕ) (a : Fin 2) : (a, none) ∈ lanes N R := by
  simp [lanes]

lemma mem_lanes_dark {N R : ℕ} {a : Fin 2} {c n : ℕ} :
    (a, some (c,n)) ∈ lanes N R ↔ c ≤ N ∧ n < R := by
  simp [lanes, Nat.lt_succ_iff]

end CPU

noncomputable section
namespace Param
open Ultra

/-!
The lanes in the CPU use `lanes laneN laneR`.
This sizing depends on the required amplitude horizon in cycles
and the required box of operators to be sensed (Cf, Cg).
-/

/-- Depth bound on left-composition coefficients of the write/read equations. -/
@[upar_def] def colDepth : Hy ℕ := giant 1259

/-- Cost weight per unit depth of the row unknown. -/
@[upar_def] def rowWt : Hy ℝ := (giant 1260 : ℝ)⁻¹

/-- Depth cutoff of the row unknown (large compared even to inverse weight). -/
@[upar_def] def rowDepth : Hy ℕ := giant 1265

/-- Shift order separating the two sides of a tape overlap. -/
@[upar_def] def shiftOrder : Hy ℕ := giant 1266

/-- Depth to sense both sides. -/
@[upar_def] def senseDepth : Hy ℕ := rowDepth + shiftOrder

/-- Lanes per array, larger than dimension of operators sensed. -/
@[upar_def] def laneR : Hy ℕ := giant 1270

/-- Slow rate to discount remote inputs at the sensors. -/
@[upar_def] def tailRate : Hy ℝ := (giant 1320 : ℝ)⁻¹

/-- Maximum offset, to cover the discounted horizon. -/
@[upar_def] def laneN : Hy ℕ := giant 1330

end Param

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
