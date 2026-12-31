module

public import OAI.CategoryTheory.Langlands.Slicing.Cut

/-!
# Defect limit
-/

@[expose] public noncomputable section
namespace OAI.CategoryTheory.Langlands.Slicing

open MeasureTheory Set Filter Topology
open scoped symmDiff

def defect (r z x y : ℝ) : ℝ := min (x/r) z - y/r

/-- Loose universal bound sufficient for passing to profiles. -/
def OnTape (r : ℝ) (g : Grid) (s : Set g.Cell) (x y : ℝ) : Prop :=
  defect r (g.fraction s) x y ∈ Icc 0 (Real.sqrt g.width)

lemma to_limit {r : ℝ} (hr : 0 < r)
    {I : Type*} {l : Filter I} [l.NeBot] {g : I → Grid}
    {s : ∀ i, Set (g i).Cell} {x y : I → ℝ} {a b z : ℝ}
    (hg : Tendsto (fun i => (g i).width) l (𝓝 0))
    (hs : Tendsto (fun i => (g i).fraction (s i)) l (𝓝 z))
    (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b))
    (h : ∀ i, OnTape r (g i) (s i) (x i) (y i)) :
    b = min a (z * r) := by
  have u : Tendsto (fun i => defect r ((g i).fraction (s i)) (x i) (y i)) l (𝓝 0) :=
    squeeze_zero (fun i => (h i).1) (fun i => (h i).2) (by simpa using hg.sqrt)
  have e : min (a/r) z = b/r :=
    sub_eq_zero.mp (tendsto_nhds_unique (((hx.div_const r).min hs).sub (hy.div_const r)) u)
  have m : Monotone (fun z => z*r) :=
    fun _ _ le => mul_le_mul_of_nonneg_right le hr.le
  have eu : min (a/r) z * r = min (a/r*r) (z*r) := m.map_min
  rw [← div_mul_cancel₀ a hr.ne', ← eu, e,
    div_mul_cancel₀ _ hr.ne']

end OAI.CategoryTheory.Langlands.Slicing
