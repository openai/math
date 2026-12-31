module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Geometry

/-!
# Constraint wave and focusing
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon

set_option autoImplicit false

@[expose] public noncomputable section

open ER

/-- Ambient constraint wave, in acceleration normalization. -/
def Ambient.Q (B : Ambient) (g : TenF) (v : VecF) (x : X 4) : X 4 :=
  let j := Inp.mk (g x) (grad4 g x) (hes4 g x) (Data.mk (B.a x) (grad4 B.a x) 0 0)
  j.cF (invTen (g x)) (B.normFactor g x)⁻¹ (v x) (grad4 v x) (hes4 v x)

/-- Axis focusing contribution to the paraxial coefficient `D`. Numerator:
d times (physical scalar wave of u), with the conformal factor taken out. -/
def Tube.focus (g : Tube) (s : Span) (z : ℝ × ℝ) : ℝ :=
  let x := axisPt z
  let y := g.emb x
  let tr := Raw.trConn (g.inv x) (g.base.a y) (g.base.frozen.C g.base.G y)
  (g.wb s x 0 - dotProduct (g.dj s x 0) tr) / (2 * g.A s x 3 0)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon
