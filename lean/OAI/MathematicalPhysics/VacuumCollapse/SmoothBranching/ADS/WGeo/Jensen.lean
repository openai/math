module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.WaveCircle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary

/-!
# Circular logarithms

Fourier coefficients of regularized logarithms on the circle, in K.
Part of the reflecting proof. Used in particular to evaluate classical and
quantum delays (ADS hmem) and to understand the geometry of the resulting
cusps (hgeo).

`Jensen` below provides the calculation:

* `logRing` is the kernel with regularization h (strictly positive).
* `ringCoef` the Fourier coefficient. Formally entering h = 0 here
  gives the would-be Fourier coefficient without regularization, which has
  a kink from maximum of the radii. We control the error between the two;
  we don't need to interpret a K-integral with the singular kernel,
  which might not lift.
* To express `ringCoef` we use `discMode`, a power of a point
  in the closed disk. All Fourier indices can be arbitrary K integers.

Circle measure throughout is probability.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped ComplexConjugate

section
variable [Zoom]

def logRing (a b : KC) (h θ : K) : K :=
  K.log (h^2 + (a + KC.phase θ * b).normSq) / 2

open Classical in
/-- Power on the closed disk. For negative k we use the conjugate
raised to |k|. -/
def discMode (z : KC) (k : K) : KC :=
  let θ := Classical.epsilon fun θ => z = z.abs • KC.phase θ
  if k = 0 then 1
  else if z = 0 then 0
  else K.exp (|k| * K.log z.abs) • KC.phase (k * θ)

/-- A regularized maximum. -/
def ringRadius (a b : KC) (h : K) : K :=
  (K.sqrt ((a.abs + b.abs)^2 + h^2) + K.sqrt ((a.abs - b.abs)^2 + h^2)) / 2

/-- Point of the disk entering the nonconstant modes. -/
def ringPoint (a b : KC) (h : K) : KC :=
  -(conj a * b) / KC.ofK (ringRadius a b h ^ 2)

def ringCoef (a b : KC) (h k : K) : KC :=
  if k = 0 then KC.ofK (K.log (ringRadius a b h))
  else (-(2 * |k|)⁻¹ : K) • discMode (ringPoint a b h) k

end

class Jensen : Prop where
  discMode_phase [Zoom] {r k : K} (hr : 0 < r) (hr' : r ≤ 1) (hk : IntK k) (θ : K) :
    discMode (r • KC.phase θ) k = K.exp (|k| * K.log r) • KC.phase (k * θ)
  discMode_one [Zoom] {z : KC} (hz : z.abs ≤ 1) : discMode z 1 = z
  discMode_neg [Zoom] (z : KC) (k : K) :
    discMode z (-k) = conj (discMode z k)
  discMode_lip [Zoom] {k : K} (hk : IntK k) {z w : KC} (hz : z.abs ≤ 1) (hw : w.abs ≤ 1) :
    (discMode z k - discMode w k).abs ≤ |k| * (z - w).abs
  liftsOn_discMode [Zoom] :
    LiftsOn (Function.uncurry discMode) ({z | z.abs ≤ 1} ×ˢ {k | IntK k})
  ringRadius_zero [Zoom] (a b : KC) :
    ringRadius a b 0 = max a.abs b.abs
  ringPoint_le [Zoom] (a b : KC) (h) :
    (ringPoint a b h).abs ≤ 1
  modeZ_logRing [Zoom] (a b : KC) {h k : K} (hh : 0 < h) (hk : IntK k) :
    modeZ (fun θ => KC.ofK (logRing a b h θ)) k = ringCoef a b h k
  ringCoef_error [Zoom] (a b : KC) (h) {k : K} (hk : IntK k) :
    max a.abs b.abs * (ringCoef a b h k - ringCoef a b 0 k).abs ≤ |h|

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo
