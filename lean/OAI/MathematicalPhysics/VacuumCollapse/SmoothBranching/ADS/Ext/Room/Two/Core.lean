module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonKVec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorEllAxialK
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDefs

/-!
# Two moments

Contract corresponding to ADS: two controls from total weight
and transfer between two radii. Output signed weights as functions of
oriented lines, parametrized by direction angle and signed impact.

The targets are a pair of stationary tensor densities on the unit photon
cylinder over a polar disk. The first, approximately trace- and divergence-
free, is recovered by superposing transported null squares. The second,
arbitrary, is recovered by their first moment in the scaled radial variable
`R`, modulo Lie derivative and trace.

Metrics, coordinates and formulas here use **unscaled gnomonic** coordinates
on the sphere, and time units in which the time coefficient is -1.
Stress densities are contravariant and in coordinate density units.

`Theory` is the beam supplying a radius of validity and a right inverse with
explicit prices, uniformly in zoom and width. The caller uses
launch powers with total variation `u₀` and variation `u₁` of the launch
moment measured from pitch `c`; then the first moment contribution follows with `b = 0`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Two

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix

section
variable [Zoom]

/-- Closed disk in gnomonic coordinates (intended for nonnegative radii). -/
def disk (r : K) : Set (KV 2) := {q | q ⬝ᵥ q ≤ r ^ 2}

def den (q : KV 2) : K := 1 + q ⬝ᵥ q

/-- Metric `γ`. -/
def gamma (q : KV 2) : KMat 3 3 :=
  Matrix.of fun a => Fin.cases
    (ktx (-1) 0)
    (fun i => ktx 0 fun j =>
      ((if i = j then 1 else 0) - q i * q j / den q) / den q)
    a

def vol (q : KV 2) : K := (K.sqrt (den q))⁻¹ ^ 3

def lower (q : KV 2) (M : KMat 3 3) : KMat 3 3 :=
  (vol q)⁻¹ • (gamma q * M * gamma q)

/-- Trace of a stress density. -/
def tr (q : KV 2) (M : KMat 3 3) : K := (gamma q * M).trace

/-- Divergence, with spatial components multiplied by `1 / den`, in
the form of flat derivatives of weighted densities. -/
def dive (M : KV 2 → KMat 3 3) (q : KV 2) : KV 3 :=
  ktx (∑ i : Fin 2, difZ M q (Pi.single i 1) i.succ 0) fun j =>
    ∑ i : Fin 2, difZ (fun x => (den x)⁻¹ • M x) q (Pi.single i 1) i.succ j.succ

/-- Christoffel correction factor, 0 in time direction. -/
def beta (q : KV 2) : KV 3 := ktx 0 (-(den q)⁻¹ • q)

/-- Lie derivative of `γ`, taking `X` in covariant components.
The Christoffel correction involves only spatial components. -/
def lieCov (X : KV 2 → KV 3) (q : KV 2) : KMat 3 3 :=
  let half : KMat 3 3 := Matrix.of fun a b =>
    difZ X q (ksp (Pi.single a 1)) b - 2 * beta q a * ktx 0 (ksp (X q)) b
  half + halfᵀ

def omega (θ : K) : KV 2 := ![K.cos θ, K.sin θ]
def normal (θ : K) : KV 2 := ![-K.sin θ, K.cos θ]
def impact (q : KV 2) (θ : K) : K := q ⬝ᵥ normal θ
def factor (b : K) : K := K.sqrt (1 + b ^ 2)

/-- Angular distance from closest approach, signed. -/
def length (q : KV 2) (θ : K) : K :=
  K.arctan ((q ⬝ᵥ omega θ) / factor (impact q θ))

def cosh (t : K) : K := (K.exp t + K.exp (-t)) / 2

def sigma (q : KV 2) (θ : K) : K := den q / factor (impact q θ)
def velocity (q : KV 2) (θ : K) : KV 3 := ktx 1 (sigma q θ • omega θ)

/-- Null square times the Jacobian from line coordinates. -/
def photon (q : KV 2) (θ : K) : KMat 3 3 :=
  (sigma q θ)⁻¹ • Matrix.vecMulVec (velocity q θ) (velocity q θ)

/-- Weight on oriented lines: direction angle (period `2π`) and signed
impact. -/
abbrev Weight := K × K → K

def zeroMoment (u : Weight) (q : KV 2) : KMat 3 3 :=
  ∫ᶻ θ in 0..2 * K.pi, u (θ, impact q θ) • photon q θ

/-- Contribution of the launch radius moment relative to pitch. -/
def firstMoment (u : Weight) (q : KV 2) : KMat 3 3 :=
  ∫ᶻ θ in 0..2 * K.pi, (u (θ, impact q θ) * cosh (length q θ)) • photon q θ

/-- Uniform width and price. -/
structure Regular {A E A' E' : Type} [Sub A] [Prices A] [Prices E] [Arcs A] [Arcs E]
    [Reps A A'] [Reps E E'] (T k : ℝ) (f : A → E) : Prop where
  hol (x) : Hol f (disc T x)
  lifts : Lifts f
  price (x) : Price k (f x)

structure Profile (T k : ℝ) (u : Weight) : Prop extends Regular T k u where
  periodic (θ b z : K) : IntK z → u (θ + 2 * K.pi * z, b) = u (θ, b)

structure Stress (T k : ℝ) (M : KV 2 → KMat 3 3) : Prop extends Regular T k M where
  symm (q) : (M q).IsSymm

structure ApproxTT (r : K) (k' : ℝ) (M : KV 2 → KMat 3 3) : Prop where
  trace (q) : q ∈ disk r → Price k' (tr q (M q))
  divergence (q) : q ∈ disk r → Price k' (dive M q)

end

/-- Uniform adequacy of radius `r₀`. There is no need to erode the disk,
since input extensions are given. `k'` is the price through which we have
trace and divergence constraints. -/
def Adequate (r₀ : ℝ) : Prop :=
  ∀ [Zoom] {r : K}, 0 ≤ r → r ≤ K.real r₀ →
  ∀ {T k k' : ℝ}, 0 ≤ T →
  ∀ {M₀ M₁ : KV 2 → KMat 3 3}, Stress T k M₀ → Stress T k M₁ →
  ApproxTT r k' M₀ →
  ∀ {c : Weight}, Regular T 0 c →
  ∃ (u₀ u₁ : Weight) (X : KV 2 → KV 3) (f : KV 2 → K),
    Profile T (k - 100 * T) u₀ ∧ Profile T (k - 100 * T) u₁ ∧
    Regular T (k - 100 * T) X ∧ Regular T (k - 100 * T) f ∧
    (∀ q ∈ disk r, Price k' (M₀ q - zeroMoment u₀ q)) ∧
    (∀ q ∈ disk r,
      lower q (M₁ q - firstMoment u₁ q - zeroMoment (c * u₀) q)
        = lieCov X q + f q • gamma q)

class Theory : Prop where
  exists_radius : ∃ r₀ : ℝ, 0 < r₀ ∧ Adequate r₀

open scoped Classical in
/-- A positive radius. Its specification uses `Theory`. -/
def radius : ℝ :=
  if h : ∃ s, 0 < s ∧ Adequate s then h.choose else 1

theorem radius_pos : 0 < radius := by
  unfold radius
  split
  · rename_i h
    exact h.choose_spec.1
  · exact zero_lt_one

theorem solve [Theory] : Adequate radius := by
  unfold radius
  rw [dite_eq_left Theory.exists_radius]
  exact Theory.exists_radius.choose_spec.2

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Two
