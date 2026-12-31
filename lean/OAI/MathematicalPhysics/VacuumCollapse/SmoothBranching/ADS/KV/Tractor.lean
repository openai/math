module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KV.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyCartanBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Reflection

/-!
# Empty AdS symmetries as parallel adjoint tractor fields

For interpreting boundary charges. In the ESU Cartan frame.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KV

set_option autoImplicit false
@[expose] public section
noncomputable section

open CEFE
open scoped Matrix ContDiff FastInstances FastInstances.Normed

def boundary (q : cyl) : ESU := (q.1, S3.equator q.2)

/-- Tangential projection of spatial ambient vector (last component zero),
frame components. -/
def tan (q : S3) (v : V 3) : V 3 :=
  imQ (mulQ (packQ v 0) (conjQ q.1))

def compactField (a : ℝ) (b : V 3) (p : ESU) : V 4 :=
  vecT a (tan p.2 (cross3 b (S3.xyz p.2)))

/-- Adjoint tractor for an infinitesimal isometry of AdS. -/
def genAt (x : ChargeVec) (p : ESU) : TAlg :=
  let a := x.1
  let b := x.2.1
  let v := x.coeff p.1
  let w := x.coeff' p.1
  let q := p.2
  let n := S3.xyz q
  let r := tan q (cross3 b n)
  (-(v ⬝ᵥ n), vecT (a + w ⬝ᵥ n) (r + tan q v),
   (1/2:ℝ) • vecT (-a + w ⬝ᵥ n) (r - tan q v),
   tan q w, b - r)

def rotSlot (b : V 3) : TAlg := (0, 0, 0, 0, b)

class TractorAPI : Prop where
  smooth (x p) : CmAt ESU ∞ (genAt x) p
  linear (p) : IsLinearMap ℝ (fun x => genAt x p)
  parallel (x p i) :
    Ederiv i (genAt x) p + (ESU.A₀ i).br (genAt x p) = 0
  stab (x p) : (genAt x p).act (ESU.I₀ p) = 0
  wall (x q) :
    jac cyl ESU boundary q *ᵥ ckv x q =
      ESU.frame (boundary q) *ᵥ (genAt x (boundary q)).e
  compact_e (a b p) : (genAt (a, b, 0, 0) p).e = compactField a b p
  compact (a b p) :
    genAt (a, b, 0, 0) p =
      (∑ i, compactField a b p i • ESU.A₀ i) + rotSlot b
  inversion (x p) :
    Reflection.turnAlg p.2 (genAt x (ESU.inversion p)) = genAt (theta x) p
  mirror (x p) : Reflection.turnAlg p.2 (genAt x (ESU.mirror p)) = genAt x p

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KV
