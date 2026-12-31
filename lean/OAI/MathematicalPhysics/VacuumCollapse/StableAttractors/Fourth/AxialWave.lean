module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.AxialShape
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.OptBox
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeff

/-!
# Local systems in regular coordinates
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth

set_option autoImplicit false

noncomputable section

open ER

@[expose] public section

/-- The actual single system in regular coordinates. -/
def Shape.wave (k : Shape) (s : Frozen) (g : TenF) : Wave.LinearEq k.Idx :=
  match k with
  | .c => s.cWave g
  | .x => s.xWave g
  | .red => s.eWave g

namespace Box
variable (B : Box)

def frozen : Frozen where
  a := B.a
  lam := 0
  f := 0

abbrev wave (k : Shape) : Wave.LinearEq k.Idx :=
  k.wave B.frozen B.g

/-- The two defect fields in regular coordinates. -/
def error : X 4 → (Fin 4 ⊕ IdS) → ℝ :=
  fun x => Sum.elim (B.frozen.C B.g x) (B.frozen.F B.g x)

end Box
end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth
