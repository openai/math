module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pilot.ExteriorEllPilotGood
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DeT
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanDefs

/-!
# Operators for stationary screen inversion

Inner stationary problems in the zoom field; see ADS qscreen, stationary inverse lemma.
Our AF normalization is the spherical mass gauge (see `Pilot`). Symmetry (evenness)
is under spatial inversion.

* `A` linearized bulk operator (covariant, no factor 2)
* `D` divergence
* `L` Lie derivative by vector field
* `App` gauge-penalized operator
* `rough` associated vector equation (**covector** in, covector out)
* `Y` relative motions
* `mark` obstruction test based on those motions

All the second order problems use decay exponent .8.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section

noncomputable section
section
namespace Screen
open ZoomCalc AxK Ext
open scoped Matrix

variable [Zoom]

def schwarzPilot : Pilot := ⟨schwarz 1, 1, 0, 0⟩

namespace SS

abbrev Ten := KV 4 → KMat 4 4
abbrev Vec := KV 4 → KV 4

variable (p : Pilot)

def A (h : Ten) : Ten := EE.Spot.linEinstein 0 p.g h

def D (f : Ten) : Vec := EE.Spot.divCov p.g f

def L (X : Vec) : Ten := EE.Spot.lieCov X p.g

def reverse (h : Ten) (x : KV 4) : KMat 4 4 :=
  EE.rev (p.g x) (p.g x)⁻¹ (h x)

def B (h : Ten) : Vec := D p (reverse p h)

/-- Formal adjoint of B in these pairings. -/
def Bstar (u : Vec) : Ten := -reverse p (DeT.symD p.g u)

def App (h : Ten) : Ten := A p h + Bstar p (B p h)

/-- Rough Laplacian (when Ricci flat). -/
def rough (u : Vec) : Vec := (-2 : K) • D p (Bstar p u)

/-- Background symmetries. Slots: time shift and rotation generator (right handed). -/
def kill (v x : KV 4) : KV 4 := ktx (v 0) (cross3 (ksp v) (ksp x))

def yCut (x : KV 4) : K := K.smoothTransition (srad x - 7)

/-- Relative motion vector field. -/
def Y (v x : KV 4) : KV 4 := yCut x • kill v x

def ring (r : K) (n : KS2) : KV 4 := ktx 0 (r • n.val)

def charge (f h : Ten) (x : KV 4) : K :=
  EE.Spot.vol p.g x * EE.pair (EE.raise (p.g x)⁻¹ (f x)) (h x)

def toll (f : Ten) (v : KV 4) (R : K) : K :=
  ∫ᶻ r in 3..R, r^2 * (∫ᶻ n, charge p f (L p (Y v)) (ring r n) ∂kArea2)

/-- Pairing a load with a relative motion (in a convergence regime). -/
def mark (f : Ten) (v : KV 4) : K :=
  Classical.epsilon (LimZ Filter.atTop (toll p f v))

/-! ### Inversion-even stationary fields -/

structure Okay (p : Pilot) (w : ℝ) : Prop where
  good : p.Good
  width : p.width ≤ w

structure TenOK (w : ℝ) (f : Ten) : Prop extends RegAF w f where
  sta : ∀ x ∈ extAF w, StationaryAt f x
  symm : ∀ x ∈ extAF w, (f x).IsSymm
  even : ∀ x ∈ extAF w, EvenAt f x

structure VecOK (w : ℝ) (u : Vec) : Prop extends RegAF w u where
  sta : ∀ x ∈ extAF w, StationaryAt u x
  even : ∀ x ∈ extAF w, u (parity x) = parity (u x)

/-! ### The sphere -/

/-- Bounds through k derivatives at unit radius. -/
def BoundS {E : Type} [Sub E] [SMul K E] [Prices E] (k : ℕ) (q : ℝ)
    (f : KS2 → E) : Prop :=
  ∀ x : KS2, ∀ n ≤ k, ∀ v : Fin n → KV 3, Price 0 v →
    Price q (iterZ n (fun y => f (KSph.toSph y)) x.val v)

/-- Four gauge columns, using background metric. -/
def post (v : KV 4) (n : KS2) : KV 4 :=
  schwarz 1 (ring 3 n) *ᵥ kill v (ring 3 n)

/-- Gauge test rows (to normalize solutions). -/
def dial (h : Ten) (i : Fin 4) : K :=
  ∫ᶻ n, ktx 0 n.val ⬝ᵥ (h (ring 3 n) *ᵥ kill (Pi.single i 1) (ring 3 n)) ∂kArea2

/-! ### Pullback by axial rotation -/

def turnTen (z : K) (f : Ten) (x : KV 4) : KMat 4 4 :=
  (rotM z)ᵀ * f (rot z x) * rotM z

def turnVec (z : K) (u : Vec) (x : KV 4) : KV 4 :=
  (rotM z)ᵀ *ᵥ u (rot z x)

end SS
end Screen
end

namespace AxK
open ZoomCalc
variable [Zoom]

lemma rot_dot3 (z : K) (x y : KV 4) :
    ksp (rot z x) ⬝ᵥ ksp (rot z y) = ksp x ⬝ᵥ ksp y := by
  let c := z.cos
  let s := z.sin
  simp only [dotProduct, Fin.sum_univ_three]
  change (c * x 1 - s * x 2) * (c * y 1 - s * y 2)
    + (s * x 1 + c * x 2) * (s * y 1 + c * y 2)
    + x 3 * y 3 = x 1 * y 1 + x 2 * y 2 + x 3 * y 3
  have h : s^2 + c^2 = 1 := z.sin_sq_add_cos_sq
  linear_combination (x 1 * y 1 + x 2 * y 2) * h

def turn (z : K) (n : KS2) : KS2 :=
  ⟨ksp (rot z (ktx 0 n.val)), by rw [rot_dot3, ksp_ktx]; exact n.property⟩

end AxK

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
