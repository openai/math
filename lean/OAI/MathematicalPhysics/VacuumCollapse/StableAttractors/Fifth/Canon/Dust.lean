module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymbol

/-!
# Closed formula for leading dust column

This uses `Raw.symMul`, symmetric average.
`n,m` are the incoming null **covectors** in the normalization of the
respective carrier phase. Under the response conventions in Canon, unit
incoming helicity product yields intensity 1/2 with that direction.
`a,b` are the spacetime low-modulation covectors on the two beams.
`u` is the inverse metric.

The column for **acceleration forcing** (positive on RHS, acceleration
normalization) has both factors 1/2 already included.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon

open ER ER.Raw

def columnDust (u : Ten ℝ) (n m a b : X 4) : Ten ℝ :=
  let U := bil u a a
  let V := bil u b b
  let c := bil u n m
  let d := bil u a m
  let e := bil u b n
  let j := bil u a b
  let A := d^2 + U/e * (d*c - c^2*(V+j)/(2*e))
  let B := e^2 + V/d * (e*c - c^2*(U+j)/(2*d))
  let M₁ := 2*e*c + V*c^2/d
  let N := 2*d*c + U*c^2/e
  let T₁ := -2*(d*e - c*j)
  (-1 / (unpack u 0 0 * U * V)) •
    (A • symMul n n + B • symMul m m + M₁ • symMul a m + N • symMul b n +
     T₁ • symMul n m - (c^2) • symMul a b)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon
