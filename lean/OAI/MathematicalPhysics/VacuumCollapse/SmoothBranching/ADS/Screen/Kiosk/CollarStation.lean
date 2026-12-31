module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.CollarBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Portal

/-!
# Gaussian readings

ADS qscreen: tomographic measurements in a disposable collar.
The metric is always in inner units, the collar thickness priced
at the angular width. We use **two radial moments** of the tangential
metric in Gaussian coordinates. This averages the Cauchy data in such
a way that

* on low spatial frequencies both Cauchy data are recovered with good
  accuracy;
* even with no frequency restriction the measurements (as used in
  control potentials) lead to smooth loads on the *same* price scales,
  all the way to the boundary.

The decoding formula uses finitely many smooth angular tests
(and an axial average) and two orders of clock derivatives in addition
to the values. For tomography this suffices since we only need time
polynomials to degree two.

This file gives definitions through the uncalibrated `auspice`.
To express evaluation in a locally normalized frame we start from the
radial moments `os` on a metric field alone.

No periodicity assumption is needed here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kiosk

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc AxK Ext Kin
open scoped Matrix

section

variable [Zoom]

/-! ## Sampling -/

/-- Inward-pointing (increasing-r) normal at length √3.
Defined also off the screen. -/
def bore (g : Inn) (x : KV 4) : KV 4 :=
  let n := (g x)⁻¹ *ᵥ dr x
  (K.sqrt 3 / K.sqrt (dr x ⬝ᵥ n)) • n

def gravity (g : Inn) (x v : KV 4) : KV 4 :=
  -fun i => ∑ j, ∑ k, EE.Spot.christ g x i j k * v j * v k

/-- Normal geodesic from u up to parameter d, using a fixed unit interval.
Only used for d of collar size or less. The velocity condition spells
out which root is needed. -/
structure Boring (g : Inn) (u : KV 4) (d : K) (x v : K → KV 4) : Prop where
  smooth : SmoothZ (fun t => (x t, v t)) (Set.Icc 0 1)
  start : x 0 = u
  launch : v 0 = bore g u
  step (t) (h : t ∈ Set.Icc 0 1) : difZ x t 1 = d • v t
  step_vel (t) (h : t ∈ Set.Icc 0 1) : difZ v t 1 = d • gravity g (x t) (v t)
  vel (t) (h : t ∈ Set.Icc 0 1) : High 0 (v t - dr u)

def foot (x : KV 4) : KV 4 :=
  ktx (x 0) ((3 : K) • sdir x)

def target (g : Inn) (x : KV 4) : KV 4 :=
  Classical.epsilon fun y =>
    ∃ z v, Boring g (foot x) (srad x - 3) z v ∧ z 1 = y

/-- Gaussian chart from the screen, blended back to the identity shortly
after the sampling region. -/
def chute (w : ℝ) (g : Inn) (x : KV 4) : KV 4 :=
  x + K.smoothTransition (12 - (srad x - 3) / mon w) • (target g x - x)

def gpull (φ : KV 4 → KV 4) (g : Inn) : Inn :=
  fun x => (Cal.Jac φ x)ᵀ * g (φ x) * Cal.Jac φ x

def gauze (w : ℝ) (g : Inn) : Inn :=
  gpull (chute w g) g

/-- Radial identification for the parallel surfaces: the sphere
is always parametrized at reference radius 3. -/
def spanM (r : K) : KMat 4 4 :=
  Matrix.diagonal (Fin.cons 1 (fun _ => r / 3))

def lining (g : Inn) (T r : K) (n : KS2) : KMat 4 4 :=
  cut n ((spanM r)ᵀ * g (ktx T (r • n.1)) * spanM r)

def bead0 (w : ℝ) (r : K) : K :=
  difZ (fun s => K.smoothTransition (10*(s-3)/mon w - 1)) r 1

def bead (w : ℝ) (i : Fin 2) (r : K) : K :=
  if i = 0 then bead0 w r else -difZ (bead0 w) r 1

/-- Observations before taking angular or clock data: value-like
and derivative-like. -/
def os (w : ℝ) (g : Inn) (T : K) (i : Fin 2) (n : KS2) : KMat 4 4 :=
  ∫ᶻ r in 3..4, bead w i r • lining (gauze w g) T r n

/-- Boundary observations that the radial moments approximate when
there are two derivatives of control. -/
def wallObs (g : Inn) (T : K) (i : Fin 2) (n : KS2) : KMat 4 4 :=
  cut n ((if i = 0 then g else EE.Spot.lieCov (bore g) g) (face T n))

/-- A bounded window in time suffices to understand the readings. -/
def tray (T : K) : Set (KV 4) :=
  { x ∈ cabin | Price 0 (x 0 - T) }

structure Booth (w : ℝ) (g : Inn) (T : K) : Prop where
  reg : RegularZ w g (tray T)
  symm : ∀ x ∈ tray T, (g x).IsSymm
  close : ∃ v > 0, ∀ x ∈ tray T, Price v (g x - schwarz 1 x)

/-! ## Angular tests and clock jets -/

/-- Measurement design: the same tests may be applied to the two moments
and the decoding input allows up to two clock derivatives. -/
structure Reader where
  n : ℕ
  test : Fin n → KS2 → KMat 4 4
  decode : (Fin 3 → Fin 2 → KV n) → Spectrum

abbrev Reader.Sample (r : Reader) := Fin 3 → Fin 2 → KV r.n

structure GoodTest (t : KS2 → KMat 4 4) : Prop where
  reg : RegularZ 0 t Set.univ
  price (n) : Price 0 (t n)
  symm (n) : (t n).IsSymm
  parity (n) : t (-n) = parityM * t n * parityM

/-- Measurement in a normalized frame (unit clock, zero axial rate). -/
def traceJets (w : ℝ) (r : Reader) (g : Inn) (T : K) : r.Sample :=
  fun j i k =>
    iterZ j.val (fun t => ∫ᶻ n, EE.pair (r.test k n) (os w g t i n) ∂kArea2)
      T (fun _ => 1)

/-- Reading in the frame with angle φ at current time. Performing
the change of angular variables here will help in computing adjoints. -/
def tap (w : ℝ) (c : Pair) (t : KS2 → KMat 4 4) (i : Fin 2) (T φ : K) : K :=
  let L := (c.2 T).2.1
  let V := (c.2 T).2.2
  let R := rotM φ
  ∫ᶻ n,
    let n' := KSph.toSph (ksp (rot (-φ) (ktx 0 n.1)))
    let A := frame (0, L⁻¹, -V / L) n * R
    EE.pair (A * t n' * Aᵀ) (os w c.1 T i n) ∂kArea2

/-- Clock derivative on the angle-indexed readings. -/
def sift (a : Dials) (f : K → K → K) (T φ : K) : K :=
  (difZ (fun u => f u φ) T 1 - (a T).2.2 * difZ (f T) φ 1) / (a T).2.1

/-- Measurement from any frame, with local whitening. -/
def rawJets (w : ℝ) (r : Reader) (c : Pair) (T φ : K) : r.Sample :=
  fun j i k => (sift c.2)^[j.val] (tap w c (r.test k) i) T φ

/-- Uncalibrated reading, using axial averaging for equivariance. -/
def auspice (w : ℝ) (r : Reader) (c : Pair) (T : K) : Spectrum :=
  (2 * K.pi)⁻¹ •
    ∫ᶻ φ in 0..(2*K.pi),
      Spectrum.observe (turntable (-φ)) (r.decode (rawJets w r c T φ))

end

variable [Request] [Design] [Block]

/-- Cost requirements on the design.
(The accuracy requirement, by contrast, will be pilot-dependent.) -/
structure Reader.Ok (r : Reader) : Prop where
  test (i) : GoodTest (r.test i)
  decode : RegularZ (-(s 600 : ℝ)) r.decode (disc (-(s 600 : ℝ)) 0)
  price : ∀ x ∈ disc (-(s 600 : ℝ)) 0, Price (-9 * (s 800 : ℝ)) (r.decode x)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kiosk
