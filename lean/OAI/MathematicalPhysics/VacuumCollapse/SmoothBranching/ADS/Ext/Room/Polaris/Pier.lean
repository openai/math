module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones.Terrain
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Polaris.Chart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDefs

/-!
# At the polar pier

Stationary slot charged for the weather of the moving coincidence
sheet. Two potential coincidences (P with either wall W), encoded
by heading sine and cosine (`z`, `dot`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Polaris

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Cal
open scoped Matrix

variable [Zoom]

structure Lines where
  frame : Zones.Frame
  region : Set (KV 4)
  active : Set (KV 4)
  dot : Bool → KV 4 → K
  z : Bool → KV 4 → K

def Lines.near (L : Lines) (x y : Pin) : Prop :=
  L.frame.pace x y ∧ (x.2 ∈ L.active → ∀ i, 0 ≤ L.dot i x.2 →
    High 0 ((L.z i y.2 - L.z i x.2) / (L.frame.σ + |L.z i x.2|)))

def Lines.probes (L : Lines) : Roger :=
  Zones.travels {x | x.2 ∈ L.region} L.near

def Lines.weather (L : Lines) : Zones.Weather := ⟨fun _ => L.probes⟩

/-!
## A radial slice of the pier

* Thin radial coordinate `R`, angle `u` = sine of colatitude.
* Work near an intersection (the waist) where propagated constraints
  will need to be matched from both arms.
* The geometry records that the needed angular extent is a *disk* to
  sufficient precision: one may shrink or enlarge the public region
  in exchange for using infinitesimally different disk boundaries.
-/

/-- Radial junction and gauges on a polar work region.
`meter` controls the required angular extent past the wall openings;
`beta` the aperture depth across which the polar metric correction is
allowed to become nonzero. -/
structure Pier where
  lines : Lines
  p : K
  ep : K
  δ : K
  j : K
  meter : KV 4 → K
  beta : KV 4 → K

/-- Order up to infinitesimal. -/
def LEstd (x y : K) : Prop := ¬ ∃ c : ℝ, 0 < c ∧ K.real c ≤ x - y

def rp : K := 0.116

def u (x : KV 4) : K := AxK.cylrad x / AxK.srad x

namespace Pier

local infix:50 " ≤ₛ " => LEstd
variable (P : Pier)

def s : K := P.lines.frame.σ
def T : ℝ := P.lines.frame.T

def R (x : KV 4) : K := (AxK.srad x - 3) / P.s

def band : Set K := {r | |r - rp| ≤ₛ 0.605 * P.ep}

def slab : Set (KV 4) := {x | P.R x ∈ P.band ∧ u x ≤ₛ 0.4 * P.p}

def hall (a : ℝ) : Set (KV 4) := {x ∈ P.slab | P.meter x ≤ₛ K.real a}

def behind (c : ℝ) : Set (KV 4) := {x ∈ P.slab | K.real c ≤ₛ P.beta x}

def cold (c : ℝ) : Set (KV 4) := {x ∈ P.slab | P.beta x ≤ₛ K.real c}

def here (b : Bool) (t : K) (x : KV 2) (r : K) : KV 4 :=
  embed b (pt t x (3 + P.s * r))

def Outer (j r r' : K) : Prop := j ≤ r ∧ r ≤ r' ∨ r ≤ j ∧ r' ≤ r

/-- Mild variation connecting the public score to the angular and
radial problems. -/
structure Haze (A : ℝ) (f : KV 4 → K) : Prop where
  lifts : Lifts f
  shift {x} : x ∈ P.slab → ∀ t, f (AxK.shiftT t x) ≤ₛ f x
  fade {x y} : x ∈ P.slab → y ∈ P.slab →
    High A (y - x) → High A (P.R y - P.R x) → f y ≤ₛ f x

structure HallOK (A : ℝ) : Prop where
  waist : |P.j - rp| ≤ 0.05 * P.ep
  meter : P.Haze A P.meter
  extent {x} : x ∈ P.hall 17 → u x ≤ 0.33 * P.p
  radial {a a'} : 16 ≤ a → a < a' → a' ≤ 17 →
    ∀ {b t x r r'}, r ∈ P.band → r' ∈ P.band → Outer P.j r r' →
    P.here b t x r ∈ P.hall a → P.here b t x r' ∈ P.hall a'
  disk {a a'} : 16 ≤ a → a < a' → a' ≤ 17 →
    ∃ ρ ∈ Set.Icc (0.23 * P.p) (0.265 * P.p),
      ∀ b t x, ∀ r ∈ P.band,
      (x ⬝ᵥ x ≤ ρ^2 → P.here b t x r ∈ P.hall a') ∧
      (|r - P.j| ≤ P.δ → P.here b t x r ∈ P.hall a → x ⬝ᵥ x ≤ ρ^2)

structure DepthOK (A : ℝ) : Prop where
  beta : P.Haze A P.beta
  extent {x} : x ∈ P.behind 0.32 → |P.R x - rp| ≤ 0.604 * P.ep
  waist {x} : x ∈ P.slab → |P.R x - P.j| ≤ P.δ → 0.4 ≤ P.beta x
  radial {c c'} : 0.32 ≤ c → c < c' → c' ≤ 0.39 →
    ∀ {b t x r r'}, r ∈ P.band → r' ∈ P.band → Outer P.j r r' →
    P.here b t x r ∈ P.cold c → P.here b t x r' ∈ P.cold c'

/-! ## Alignment sheet -/

def outer : Set (KV 4) := P.slab ∩ P.lines.active

def box (A : ℝ) (x : KV 4) : Set (KV 4) :=
  {y | High A (y - x) ∧ High A (P.R y - P.R x)}

structure Wide (A : ℝ) (f : KV 4 → K) : Prop where
  lifts : LiftsOn f P.outer
  hol {x} : x ∈ P.outer → Hol f (P.box A x)

def Hot (i : Bool) (x : KV 4) : Prop :=
  0 ≤ P.lines.dot i x ∧ High 0 (P.lines.z i x)

/-- Alignment sheet simplicity, including disjointness. -/
structure LineOK (A : ℝ) : Prop where
  region : P.slab ⊆ P.lines.region
  active {x} : x ∈ P.slab → (x ∈ P.lines.active ↔ 0.225 * P.p ≤ₛ u x)
  z (i) : P.Wide A (P.lines.z i)
  dot (i) : P.Wide A (P.lines.dot i)
  pair (i) {x} : x ∈ P.outer → (P.lines.z i x)^2 + (P.lines.dot i x)^2 = 1
  slope (i) {x} : x ∈ P.outer →
    ∀ {v}, Price 0 v → Price 0 ((AxK.dr x ⬝ᵥ v) / P.s) →
      Price 0 (difZ (P.lines.z i) x v)
  radial {x i} : x ∈ P.outer → P.Hot i x →
    Low 0 (difZ (P.lines.z i) x (P.s • AxK.dr x))
  disjoint {x i j} : x ∈ P.outer → P.Hot i x → P.Hot j x → i = j

/-! ## Stress moment convention -/

def tang (F : KMat 4 4) : KMat 3 3 :=
  F.submatrix Fin.castSucc Fin.castSucc

/-- Pull a Cartesian contravariant density to the spherical chart. -/
def density (b : Bool) (F : KV 4 → KMat 4 4) (y : KV 4) : KMat 4 4 :=
  let J := Jac (embed b) y
  |J.det| • (J⁻¹ * F (embed b y) * (J⁻¹)ᵀ)

def lowEdge : K := rp - 0.605 * P.ep

def highEdge : K := rp + 0.605 * P.ep

def moment (b : Bool) (F : KV 4 → KMat 4 4) (k : ℕ) (x : KV 2) : KMat 3 3 :=
  tang (∫ᶻ v in P.lowEdge..P.highEdge, v ^ k • density b F (pt 0 x (3 + P.s * v)))

end Pier

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Polaris
