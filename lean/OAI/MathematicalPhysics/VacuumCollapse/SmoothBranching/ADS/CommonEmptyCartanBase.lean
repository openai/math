module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyFields

/-!
# Form derivatives and the background Cartan connection in ESU

Components in the canonical frame; time first, spatial vector fields
the right-invariant frame of the 3-sphere.
Covariant and exterior derivatives here do **not** involve the
bundle-valued coefficient indices.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section
noncomputable section

open CEFE
open scoped FastInstances FastInstances.Normed

namespace ESU

/-- Constant basis vectors in frame components. -/
def leg (i : Fin 4) : V 4 := Pi.single i 1

/-- Levi-Civita matrix in the orthonormal frame, boost/rotation representation. -/
def lc (i : Fin 4) : LorAlg :=
  (0, -space (leg i))

/-- `gamma i j k` is the kth component of the covariant derivative of frame vector
j along frame vector i. Same for round-cylinder Riemannian or Lorentzian metric. -/
def gamma (i j : Fin 4) : V 4 := (lc i).act (leg j)

/-- Background Cartan in frame components; `p` slot is mixed-index Schouten. -/
def A₀ : Frm TAlg := fun i =>
  (0, leg i,
    ((1 : ℝ)/2) • vecT (-(leg i 0)) (space (leg i)),
    lc i)

/-- Parallel infinity tractor for AdS development (Ω=z); unit spacelike. -/
def I₀ (p : ESU) : Tcr :=
  (z p, vecT 0 (-S3.xyz p.2), z p/2)

end ESU

/-! ## Form derivatives -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Ed (f : ESU → E) (p : ESU) : Frm E :=
  fun i => Ederiv i f p

/-- Levi-Civita covariant derivative (on form index only). -/
def ED₁ (f : ESU → Frm E) (p : ESU) : Frm (Frm E) :=
  fun i j => Ederiv i f p j - sum4 fun k => ESU.gamma i j k • f p k

def ED₂ (f : ESU → Two E) (p : ESU) : Frm (Two E) :=
  fun i => Ederiv i f p - two fun j k => sum4 fun l =>
    ESU.gamma i j l • (f p).get l k + ESU.gamma i k l • (f p).get j l

def Ed₁ (f : ESU → Frm E) (p : ESU) : Two E :=
  d₁ (ED₁ f p)

def Ed₂ (f : ESU → Two E) (p : ESU) : Tri E :=
  d₂ (ED₂ f p)

def Ed₃ (f : ESU → Tri E) (p : ESU) : E :=
  d₃ (Ed f p)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
