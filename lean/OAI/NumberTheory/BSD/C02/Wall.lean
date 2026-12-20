module
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
Horizontal and transverse axes in the plane used for pricing.
In particular `wall j` is the baseline of the **left** row, while the right
row is based at 0.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02

/-- Site plane (defeq `Plane` as used in `Courier.Cart`). -/
abbrev Arena2 := WithLp 2 (ℝ × ℝ)

def wall : ℝ →ₗᵢ[ℝ] Arena2 where
  toFun j := WithLp.toLp 2 (0, -j)
  map_add' _ _ := by apply WithLp.ofLp_injective; ext <;> simp [add_comm]
  map_smul' _ _ := by apply WithLp.ofLp_injective; ext <;> simp
  norm_map' _ := by simp

def vert : ℝ →ₗᵢ[ℝ] Arena2 where
  toFun h := WithLp.toLp 2 (h, 0)
  map_add' _ _ := by apply WithLp.ofLp_injective; ext <;> simp
  map_smul' _ _ := by apply WithLp.ofLp_injective; ext <;> simp
  norm_map' _ := by simp

theorem of_wall (j : ℝ) : (wall j).ofLp = (0, -j) := rfl
theorem of_vert (h : ℝ) : (vert h).ofLp = (h, 0) := rfl

@[simp] theorem snd_wall (j : ℝ) : (wall j).snd = -j := rfl
@[simp] theorem fst_wall (j : ℝ) : (wall j).fst = 0 := rfl
@[simp] theorem snd_vert (h : ℝ) : (vert h).snd = 0 := rfl
@[simp] theorem fst_vert (h : ℝ) : (vert h).fst = h := rfl

theorem dist_wall_vert (j h : ℝ) : dist (wall j) (vert h) = √(j ^ 2 + h ^ 2) := by
  rw [dist_eq_norm, WithLp.prod_norm_eq_of_L2]
  simp [add_comm]

end OAI.NumberTheory.BSD.C02
