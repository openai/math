module

public import OAI.Analysis.AsymptoticField.Vector
public import OAI.Analysis.AsymptoticField.Point
public import OAI.Analysis.AsymptoticField.NearlyInternalFunctions
import OAI.Analysis.AsymptoticField.Representatives

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.Geo

open Analysis.AsymptoticField Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

section
variable [Scale]

/-- Choice of representative, a rod of prescribed length `d>0`. -/
def rod (d : ℝ) : 𝓡 := cpowN (Real.log d)

def scale (d : ℝ) : AsymptoticMatrix3 :=
  Matrix.diagonal ![rod d, rod d, ((rod d) ^ 2)⁻¹]

/-- Depth-normalized frame, `F diag(d,d,d⁻²)`. -/
def bar (d : ℝ) (F : AsymptoticMatrix3) : AsymptoticMatrix3 := F * scale d

@[simp]
lemma norm_rod {d : ℝ} (hd : 0 < d) : ‖rod d‖ = d := by
  rw [rod, norm_cpowN, Real.exp_log hd]

@[simp]
lemma rod_one : rod 1 = 1 := by simp [rod]

@[simp]
lemma scale_one : scale 1 = 1 := by
  simp [scale]
  funext i
  fin_cases i <;> rfl

@[simp]
lemma bar_one (F : AsymptoticMatrix3) : bar 1 F = F := by simp [bar]

/-- Conditioned horizontal pair at scale `1/d`. `P` is a price for overhead. -/
structure Tang (F : AsymptoticMatrix3) (d P : ℝ) : Prop where
  pos : 0 < d
  col : ∀ i : Fin 3, i ≠ 2 → ‖F *ᵥ asymptoticUnitVec i‖ ≤ P / d
  cross : (P * d ^ 2)⁻¹ ≤ ‖crossProduct (F *ᵥ asymptoticUnitVec 0) (F *ᵥ asymptoticUnitVec 1)‖

/-- Conditions for submotion estimate. Depth `d` may be external.
`U` can be any open neighborhood of the interval furnishing regularity. -/
structure Span (F : 𝓡 → AsymptoticMatrix3) (d : 𝓡 → ℝ) (P : ℝ)
    (U : Set 𝓡) (s t : 𝓡) : Prop where
  one : 1 ≤ P
  openU : IsOpen U
  reg : RegularOn F U
  sub : uIcc s t ⊆ U
  length : ‖t - s‖ ≤ 1
  depth : ∀ u ∈ uIcc s t, d u ≤ P * d s
  det : ∀ u ∈ uIcc s t, (F u).det = 1
  tangent : ∀ u ∈ uIcc s t, Tang (F u) (d u) P
  strain : ∀ u ∈ uIcc s t, ‖dirDerivWithin univ 1 F u * (F u)⁻¹‖ ≤ P

end

class SpanTheory : Prop where
  /-- Propagation across the interval, with a linear rather than quadratic
  loss in depth ratio. -/
  forward : ∀ [Scale] {F d P U s t}, Span F d P U s t →
    ‖F t * (F s)⁻¹‖ ≤ P ^ 20 * (d s / d t)
  /-- Propagation estimate for the inverse (thus also for its transpose). -/
  backward : ∀ [Scale] {F d P U s t}, Span F d P U s t →
    ‖F s * (F t)⁻¹‖ ≤ P ^ 40 * (d s / d t) ^ 2

end PressureFeedback.Geo

end

end OAI.MathematicalPhysics.NavierStokes
