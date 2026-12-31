module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APITieRay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIAlgebraSymmetry

/-!
# Current identities

Basic exact properties for the ray current. In particular,
under wall reflection the testing for the current changes sign;
this will go together with a sign change in the tile formula.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null

set_option autoImplicit false

@[expose] public section
noncomputable section

open Micro RM Action Matrix

class RayCurrentAPI [RawKit] [TieSym] : Prop where
  finite [Period] {k : ℝ} (hk : 1 ≤ k) (y e n) :
    FinSupp (rayCurrent k y e n)
  range [Period] {k : ℝ} (hk : 1 ≤ k) (y e n) :
    ∃ x, cut k x = rayCurrent k y e n
  test [Period] {k : ℝ} (hk : 1 ≤ k) (y e n) (x : StateField) :
    cbra x (rayCurrent k y e n) =
      jLow e n ⬝ᵥ toFn (projectConn (cut k x)) y
  bar [Period] {k : ℝ} (hk : 1 ≤ k) (y e n) :
    cbar (rayCurrent k y e n) = rayCurrent k y e n
  wall_test [Period] (y : ESU) (e : Mat 4 4) (n : V 4)
      {x : StateField} (hx : FinSupp x) :
    let y' := Reflection.wall.map y
    jLow (turnSolder y.2 e) (turnLeg y.2 n) ⬝ᵥ toFn (projectConn x) y =
      -(jLow e n ⬝ᵥ toFn (projectConn (reflectState .wall x)) y')
  wall [Period] {k : ℝ} (hk : 1 ≤ k) (y : ESU) (e : Mat 4 4) (n : V 4) :
    let y' := Reflection.wall.map y
    rayCurrent k y (turnSolder y.2 e) (turnLeg y.2 n) =
      -reflectState .wall (rayCurrent k y' e n)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null
