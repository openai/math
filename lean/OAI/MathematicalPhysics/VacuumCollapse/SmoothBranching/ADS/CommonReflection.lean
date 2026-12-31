module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyBase

/-! # Two cylinder reflections -/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency.types false in
inductive Reflection
| wall
| inversion
deriving Fintype, DecidableEq

namespace Reflection

def space : Reflection → S3 → S3
  | .wall => S3.mirror
  | .inversion => fun q => q⁻¹

def map (r : Reflection) (p : ESU) : ESU := (p.1, r.space p.2)

open Matrix

/-- Frame matrix of the spatial derivative, the same for both reflections.
Minus the rotation by `q⁻¹`. -/
def rot (q : S3) : Mat 3 3 :=
  let v := q⁻¹;
  -(Matrix.of fun i j =>
    imQ (mulQ (mulQ v.1 (packQ (Pi.single j 1) 0)) (v⁻¹).1) i)

def rotT (q : S3) : Mat 3 3 := (rot q)ᵀ

def rot4 (q : S3) : Mat 4 4 := ESU.spatialBlock (rot q)

end Reflection

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
