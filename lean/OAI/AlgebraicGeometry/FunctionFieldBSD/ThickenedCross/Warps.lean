module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.Warp
public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusGraphDetection.Test

/-! The diagonal pair and full Frobenius graph on jets. -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Surf.Warp

open Detection

variable {q : ℕ}

/-- Pair diagonal; convention: positive first (`false`). -/
def pair (hq : 0 < q) : Warp Bool q where
  twist _ := false
  pos := hq
  pivot := ⟨false, rfl⟩

/-- Selector of positions for a pair. -/
def pairSel (i : Pos q) : Bool → Pos q
  | false => 0
  | true => i

/-- Full Frobenius graph. -/
def full (hq : 0 < q) : Warp (Pos q) q where
  twist i := decide (i = 0)
  pos := hq
  pivot := ⟨⟨1, by omega⟩, by simp⟩

@[simp] lemma pair_twist (hq : 0 < q) (b) : (pair hq).twist b = false := rfl

@[simp] lemma full_twist (hq : 0 < q) (i) :
    (full hq).twist i = decide (i = 0) := rfl

lemma pair_weight (hq : 0 < q) : (pair hq).weight = 2 := by
  simp [weight, scale]

lemma full_weight (hq : 0 < q) : (full hq).weight = 2 * q := by
  unfold weight
  rw [Fin.sum_univ_succ]
  simp [scale, two_mul]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Surf.Warp
