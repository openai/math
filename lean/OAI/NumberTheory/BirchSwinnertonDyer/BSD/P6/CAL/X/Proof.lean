module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.L.Form
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.L.Air
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.X.Relay.Relay

/-! # Level 32 chain: analytic API -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.X

open Lift Filter UpperHalfPlane
open scoped MatrixGroups Topology

def visit (z : ℍ) := L.air (L.F z)

theorem visit_eq_iff {z z' : ℍ} : visit z = visit z' ↔ Lands z z' := by
  exact Relay.iff_lands

theorem visit_ne (z) : visit z ≠ 0 := by
  exact Relay.ne z

theorem visit_y_ne (z) : Star.y (visit z) ≠ 0 := by
  simpa only [visit,Relay.y_coord] using yy_ne z

theorem visit_x_ne (z) : Star.x (visit z) ^ 2 ≠ 4 := by
  simpa only [visit,Relay.x_coord] using xx_ne z

theorem visit_cm :
    let x := Star.x (visit cm)
    x^2 + x + 2 = 0 ∧ Star.y (visit cm) = x^2 := by
  simpa only [visit,Relay.x_coord,Relay.y_coord] using xy_cm

theorem cap_ne {γ : SL(2,ℤ)} (hγ : γ ∉ CongruenceSubgroup.Gamma0 32) {C : ℂ}
    (h : Tendsto (fun z : ℍ => L.F (γ • z)) atImInfty (𝓝 C)) :
    L.air C ≠ 0 := by
  exact Relay.cap hγ h

theorem f_ne (z) : L.f z ≠ 0 := by
  exact Relay.nonvanishing z

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.X
