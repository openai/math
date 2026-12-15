module

public import OAI.NumberTheory.Beal.Klein.Theory
import OAI.NumberTheory.Beal.Klein.PhysicalPackTactic

/-!
# Frame formulas for the physical model

Polynomial identities by Kronecker packing.

-/

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Beal.Klein.Phys

open Pack

public theorem syzygy (v : Vec ℝ) :
    (j v)^2 = InvData.rhs (q v) (h v) (t v) := by
  quartic_pack (vec v) (ternary 42 80)

public theorem hom (s : ℝ) (v : Vec ℝ) :
    invs (v.scale s) = ⟨s^4 * q v, s^6 * h v, s^14 * t v, s^21 * j v⟩ := by
  quartic_pack (vec v ++ [s]) ⟨[deg 21, deg 21, skip [1,1], skip []], 2^48⟩

/- In each main-basis identity, separately,
* we are homogeneous in r,s;
* we are weighted homogeneous in r and the physical coordinates, r having
  weight 3 (so r*w scales like l).
-/
private def mainPlan (d : ℕ) : Plan :=
  ⟨[deg d, skip [1], deg 44, deg 44, skip [3,0,1,1]], 2^80⟩

public theorem mainVol (v : Vec ℝ) (r s : ℝ) :
    (mainBasis v r s).vol = r * (invs v).m + s * j v := by
  quartic_pack (r :: s :: vec v) (mainPlan 1)

public theorem sideVol (v : Vec ℝ) :
    (sideBasis v).vol = (invs v).n := by
  quartic_pack (vec v) (ternary 20 64)

public theorem mainModel (v : Vec ℝ) (r s : ℝ) :
    Model (mainBasis v r s) 1 ((invs v).mainForm r s) := by
  quartic_pack (r :: s :: vec v) (mainPlan 4)

public theorem sideModel (v : Vec ℝ) :
    Model (sideBasis v) 1 (invs v).sideForm := by
  quartic_pack (vec v) (ternary 44 80)

end OAI.NumberTheory.Beal.Klein.Phys
