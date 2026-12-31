module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Holds
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.NeutralSat

/-!
# Integral interpretation of the increments
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

variable {R : Arith} {i : Ix}

namespace Node.Link

variable {x y : Node R} {f : Mor x.X.obj y.X.obj} {r w : ℝ}

theorem ker_sat (h : x.Link y i f) : f.ker = x.X.sat (x.L i) := by
  rw [← h.ker, Arith.Bundle.sat_ker]

theorem sat_increment (h : x.Link y i f) (hx : x.Valid r w) (hy : y.X.Neutral)
    (hi : 0 ≤ i) {j} (hj : 0 ≤ j) :
    f.push (x.X.sat (x.L (i + j))) = y.X.sat (y.L j) := by
  rw [← h.push hj]
  exact ((hx.clear (add_nonneg hi hj)).sat_push_clear hx.neutral hy _).symm

end Node.Link

theorem Hub.Steps.pushes {x y : Hub R} {K : Set GField} {f : Mor x.X.obj y.X.obj}
    (h : x.Steps y K i f) {F} (hF : F ∈ K) {g}
    (hx : x.X.Rational (x.slot F g)) (hy : y.X.Rational (y.slot F g)) :
    f.push (x.X.sat (x.slot F g)) ≤ y.X.sat (y.slot F g) := by
  rw [hy.le_sat_iff, x.X.fiber_push, hx.fiber_sat, h.push hF]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
