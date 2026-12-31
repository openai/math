module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Collar.CommonEmptyGeoCollar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.HearDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Tip.Mechanics
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kin.Zoom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Optic

/-!
# Matching picture

ADS qscreen. A state has the actual metric, the boundary knob,
and a transverse tilt. `Picture` describes how it looks:
it resembles the regular solution in an outer band,
and an instantaneously tilted pilot in an inner band.
We have bands of different sizes; we accept larger losses
on bigger bands. We separately control the tilt itself
and its rate in a rotating frame.

`Cast` includes also a first approximation to the effect
that can be seen in the outer band; here we only store
its size and approximate static and spherical symmetry.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc AxK Ext Wave Wave.Lab Echo
open scoped Matrix

variable [Request] [Design] [Block]

/-- Band budget. -/
structure Budget (k D : ℝ) : Prop where
  low : 10 * (k + (c 132 : ℝ) * haze) ≤ D
  high : D ≤ (s 500 : ℝ)

abbrev margin (D : ℝ) : ℝ := (c 145 : ℝ) * D

/-- Axes, constant angular connection and reference lapse. -/
structure Baton where
  Q : KMat 3 3
  omega : K
  lapse : K → K

variable [Loom]

structure Act where
  sound : Kin.Burden
  alpha : K → KV 2

/-- Baseline knob in the inner chart. -/
def Baton.setting (b : Baton) (T : K) : Knob :=
  (0, b.lapse (ftn * T), ftn * b.omega)

def Baton.coframe (b : Baton) (x : KV 4) : KMat 4 4 :=
  1 + Matrix.vecMulVec
    ((b.lapse (ftn * x 0) - 1) • dt + (ftn * b.omega) • axis x) dt

/-- Instantaneous model. -/
def twist (q : Pilot) (b : Baton) (x : KV 4) (a : KV 2) : KMat 4 4 :=
  (b.coframe x)ᵀ * Tip.sigma q a x * b.coframe x

def model (q : Pilot) (b : Baton) (α : K → KV 2) : Inn :=
  fun x => twist q b x (α (ftn * x 0))

/-- Tilt rate in lab time. -/
def leadRate (b : Baton) (α : K → KV 2) (t : K) : KV 2 :=
  difZ α t 1 + b.omega • ![-α t 1, α t 0]

def innerBand (D : ℝ) : Set (KV 4) :=
  {x | 3 ≤ srad x ∧ Price (-D) (srad x)}

def outerBand (D : ℝ) : Set (KV 4) :=
  {x | x ∈ kTube ∧ 0 < rhoDisk x ∧ Price (-D) (rhoDisk x)⁻¹}

structure Bands (q : Pilot) (D : ℝ) (g₀ : LabTen) (b : Baton) (a : Act) : Prop where
  lap (t) : Price (life - margin D) (b.lapse t - lapse g₀)
  tilt (t) : Price (life - lumen - margin D) (a.alpha t)
  rate (t) : Price (life - margin D) (leadRate b a.alpha t)
  knob (T n) : Price (2 * life - margin D)
    (Knob.point n (a.sound.2 T - b.setting T))
  inner : ∀ x ∈ innerBand D, Price (2 * life - margin D)
    (Kin.inner ftn b.Q a.sound.1 x - model q b a.alpha x)
  outer (θ) : ∀ x ∈ outerBand D, Price (life - margin D)
    (a.sound.1 θ x - g₀ θ x)

structure Picture (q : Pilot) (R : Range) (j : ℝ) (g₀ : LabTen)
    (b : Baton) (a : Act) : Prop where
  valid : R.Valid j
  axes : R.Q = b.Q
  width : R.w = q.width
  lap : Bell R.P 0 b.lapse
  tilt : Bell R.P 0 a.alpha
  rate : Bell R.P 0 (leadRate b a.alpha)
  full : R.Full j 0 a.sound.1
  symm (θ x) : x ∈ shell gate 1 → (a.sound.1 θ x).IsSymm
  knows : R.Knows 0 a.sound.2
  bands (D) : Budget R.k D → Bands q D g₀ b a

/-- Outer effect at mass scale. -/
def bass (g₀ g : LabTen) : LabTen :=
  fun θ x => (rhoDisk x / ftn) • (g θ x - g₀ θ x)

structure BassLine (D : ℝ) (u : LabTen) : Prop where
  cost (θ) : ∀ x ∈ outerBand D, Price 0 (u θ x)
  steady (θ θ') (t : K) (M : KMat 3 3) (hM : Mᵀ * M = 1) :
    ∀ x ∈ outerBand D, Price (lumen / 2 - margin D)
      (u θ x - (SmoothBranching.ADS.Collar.border M)ᵀ * u θ' (ktx t (M *ᵥ space x)) * SmoothBranching.ADS.Collar.border M)

def spanRange (q : Pilot) (k : ℝ) (P : Plan) (Q : KMat 3 3) : Range :=
  { k := k, P := P, Q := Q, w := q.width, T := 1 }

structure Cast (q : Pilot) (k : ℝ) (P : Plan) (g₀ : LabTen)
    (b : Baton) (a : Act) : Prop where
  picture : Picture q (spanRange q k P b.Q) 13 g₀ b a
  axes : b.Q = getQ (centerConn g₀)
  conn : centerConn g₀ = b.omega • (fun i => b.Q i 2)
  scale : ExactPrice (lumen - (Bb + Jj)) b.omega
  bassLine (D) : Budget k D → BassLine D (bass g₀ a.sound.1)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen
