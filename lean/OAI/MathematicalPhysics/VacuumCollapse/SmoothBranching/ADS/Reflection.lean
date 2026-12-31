module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CoreAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonReflection

/-!
# Reflection actions on tractors and forms

`turn` denotes the ordinary tensor transformation at a point
(from reflected point to original point); `pull` denotes pullback
of a field by reflection.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Reflection

set_option autoImplicit false

@[expose] public section
noncomputable section

open CEFE Matrix
open scoped FastInstances FastInstances.Normed

variable (q : S3)

def turnLor (x : LorAlg) : LorAlg :=
  (rotT q *ᵥ x.1, -(rotT q *ᵥ x.2))

def turnTcr (x : Tcr) : Tcr :=
  (x.Ω, (rot4 q)ᵀ *ᵥ x.n, x.s)

def turnAlg (x : TAlg) : TAlg :=
  (x.lam, (rot4 q)ᵀ *ᵥ x.e, (rot4 q)ᵀ *ᵥ x.p, turnLor q x.γ)

variable {E : Type} [AddCommGroup E] [Module ℝ E]

def turnOne (T : S3 → E → E) (q : S3) (x : Frm E) : Frm E :=
  pull₁ (rot4 q) (fun i => T q (x i))

def turnTwo (T : S3 → E → E) (q : S3) (x : Two E) : Two E :=
  pull₂ (rot4 q) (map₂ (T q) x)

def turnTri (T : S3 → E → E) (q : S3) (x : Tri E) : Tri E :=
  pull₃ (rot4 q) (fun i => T q (x i))

def pull {F : Type} (r : Reflection) (T : S3 → F → F) (f : ESU → F) (p : ESU) : F :=
  T p.2 (f (r.map p))

/-- Doubling by reflection (wall value taken from physical side). -/
def doubled {F : Type} (T : S3 → F → F) (f : ESU → F) (p : ESU) : F :=
  if 0 ≤ ESU.z p then f p else pull .wall T f p

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Reflection
