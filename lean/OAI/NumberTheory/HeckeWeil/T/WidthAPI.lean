module
public import OAI.NumberTheory.HeckeWeil.T.Compare

/-!
# API: widths
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open Filter Topology
open scoped Classical

/-- Geometry of Gaussian width. -/
class WidthRules : Prop where
  width_nonneg {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E]
      (s : Finset E) : 0 ≤ width s
  width_mono {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E]
      {s t : Finset E} (h : s ⊆ t) : width s ≤ width t
  width_singleton {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E]
      (x : E) : width {x} = 0
  width_pair {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E]
      [DecidableEq E] (x y : E) : width {x, y} = dist x y
  width_smul {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E]
      [DecidableEq E] (r : ℝ) (s : Finset E) :
    width (s.image (r • ·)) = |r| * width s
  width_isometry {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E]
      {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [FiniteDimensional ℝ F] [DecidableEq F] {f : E → F} (hf : Isometry f)
      (s : Finset E) :
    width (s.image f) = width s
  width_le_sum {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E]
      (s : Finset E) : width s ≤ ∑ x ∈ s, ‖x‖

export WidthRules (width_nonneg width_mono width_singleton width_pair
  width_smul width_isometry width_le_sum)

/-- More width rules (including hub asymptotic). -/
class WidthAPI : Prop where
  widthRules : WidthRules
  width_cloud [DecidableEq Site] (r : ℝ) (s : Finset Plane) :
    width (s.image (cloud r)) = |r| * width s
  width_hub [DecidableEq Site] (r : ℝ) {s : Finset Plane} (hs : s.Nonempty) :
    Tendsto (fun J => width (insert (hub J) (s.image (cloud r))) - J)
      atTop (𝓝 (|r| * width s / 2))
  width_triangle {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [DecidableEq E] (x y z : E) :
    width {x, y, z} = (dist x y + dist y z + dist z x) / 2
  width_ball {s : Finset Site} {R : ℝ} (h : 0 ≤ R) (hs : ∀ x ∈ s, ‖x‖ ≤ R) :
    width s ≤ 10 * R
  width_insert_ball [DecidableEq Site] {s : Finset Site} {R : ℝ} (h : 0 ≤ R)
      (hs : ∀ x ∈ s, ‖x‖ ≤ R) (y : Site) :
    width (insert y s) ≤ ‖y‖ + 10 * R

attribute [instance] WidthAPI.widthRules

export WidthAPI (width_cloud width_hub width_triangle width_ball width_insert_ball)

end OAI.NumberTheory.HeckeWeil.T
