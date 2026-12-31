module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Opt.QOptics
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorWeyl

/-!
# Optical bands

Coordinate predicates on the double-null metric underlying [V], Q4.
Domains specified in (u,y) coordinates; the metric `h` refers to the
conformal metric even when the domain stays away from Scri.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Opt

set_option autoImplicit false

open Set

/-- Regular double null vacuum metric, pointwise conditions.
Intended on regions contained in `u < 0 ≤ y` with dense interior. -/
structure DNAt (k : ℕ) (h : X 4 → Mat 4) (x : X 4) : Prop where
  metric : MetricAt k h x
  form : Form x (h x)
  vac : 0 < uncY x → ric (phys h) x = 0
  weyl_zero : uncY x = 0 → weyl h x = 0

def DNOn (k : ℕ) (h : X 4 → Mat 4) (s : Set (ℝ × ℝ)) : Prop :=
  ∀ x ∈ Q.base s, DNAt k h x

/-- Angular vectors giving an orthonormal pair for the section metric. -/
structure IsPair (x : X 4) (g : Mat 4) (v w : X 3) : Prop where
  tan₁ : dir x ⬝ᵥ v = 0
  tan₂ : dir x ⬝ᵥ w = 0
  norm₁ : sect x g v v = 1
  norm₂ : sect x g w w = 1
  orth : sect x g v w = 0

/-- `L` derivative of the section metric. Only `h` is differentiated since both
`u` and the angular variables are held fixed. -/
def dSect (h : X 4 → Mat 4) (x : X 4) : X 3 → X 3 → ℝ :=
  sect x (fderiv ℝ h x (L x))

/-- Trace of χ, using an orthonormal pair as above. -/
def chiTrace (h : X 4 → Mat 4) (x : X 4) (v w : X 3) : ℝ :=
  (dSect h x v v + dSect h x w w)/2

/-- Positive physical expansion (`y > 0`): account for the area factor `y⁻²`. -/
def Expands (h : X 4 → Mat 4) (x : X 4) : Prop :=
  ∀ v w, IsPair x (h x) v w → 0 < chiTrace h x v w + 2 / uncY x

def Round (x : X 4) (g : Mat 4) : Prop :=
  ∀ v w, dir x ⬝ᵥ v = 0 → dir x ⬝ᵥ w = 0 → sect x g v w = v ⬝ᵥ w

/-- Gauge condition on Scri ([V], Q4.2), with horizon at `u = -1`. -/
structure Normal (h : X 4 → Mat 4) (x : X 4) : Prop where
  round : Round x (h x)
  speed : N x (h x) = U x
  horizon : ret x = -1 → ∀ v w, IsPair x (h x) v w → chiTrace h x v w = -1

/-- Small box around the starting cut. -/
def entry (r : ℝ) : Set (ℝ × ℝ) :=
  Icc (-1-r) (-1+r) ×ˢ Icc (1-r) (1+r)

/-- Thin collar along `u = -1`, from the entry to Scri. -/
def band (r : ℝ) : Set (ℝ × ℝ) :=
  Icc (-1-r) (-1+r) ×ˢ Icc 0 (1+r)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Opt
