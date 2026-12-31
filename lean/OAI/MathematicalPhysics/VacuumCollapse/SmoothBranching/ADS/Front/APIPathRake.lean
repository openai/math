module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Matrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BaseFrequencies
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonSense

/-!
# Moving packet analyzers

Data for ADS Xflat, Xray. We use finite frames on the global
sphere. Parameters are frequency, interval radius parameter,
and central time.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front

set_option autoImplicit false

@[expose] public section

noncomputable section

open Micro RM Ultra

/-- Data over one interval. Within each sign the coefficient labels are
constant in time; their spatial phase-space coordinates track rays. -/
structure Rake where
  n : ℕ
  read : ℝ → Sense → MatOp S3.Freq (Fin n)
  pos : ℝ → Sense → Fin n → S3
  freq : ℝ → Sense → Fin n → V 3

namespace Rake

/-- Assembly including fiber components. -/
def readFiber (r : Rake) (t : ℝ) {I : Type} (sg : I → Sense) :
    MatOp (S3.Freq × I) (Fin r.n × I) :=
  open Classical in
  ⟨fun ⟨j, a⟩ ⟨k, b⟩ => if a = b then (r.read t (sg a)).get j k else 0⟩

open Classical in
theorem readFiber_get (r : Rake) (t : ℝ) {I : Type} (sg : I → Sense)
    (j : Fin r.n) (a : I) (k : S3.Freq) (b : I) :
    (r.readFiber t sg).get (j,a) (k,b) =
      if a = b then (r.read t (sg a)).get j k else 0 := rfl

attribute [irreducible] readFiber

end Rake

/-- Family. -/
class RakePt where
  rake (p R tc : ℝ) : Rake

export RakePt (rake)

class RakeData where
  atPt [UIdx] : RakePt

attribute [instance_reducible, instance] RakeData.atPt

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front
