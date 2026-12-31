module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Minor.Schur
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.TestVoltage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseComplex

/-!
# The pocket-minor interface

A polynomial parametrix for the finite plane symbol with
variable-coefficient perturbation, and associated tests for
a denominator of controlled vanishing order.

See F §§D5–6 (including the determinant addendum) and ADS
chapter D. The method is to build a polynomial denominator
that works **simultaneously** across many problems. Its
vanishing order can be tested against a reference. Here:

* simultaneous problems via the `Schur` interface;
* algebraic coefficient knobs selected to allow the reference
  and plane calculations;
* denominator accompanied by a `Touch.Test` on the germ and
  a manufacturable `Voltage.Tempest` test on placements.
  When chosen placements and dilation meet the requirements
  there, we have a quantitative guarantee for this denominator.

This file culminates in `Theory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Minor

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Place Place.Voltage ZoomCalc MvPolynomial

/-! ## Coefficient knobs -/

set_option genInjectivity true in
/-- Variables for universal polynomial formulas. A convention:

* shear knobs include the phase factor `τ^13`, unlike bare
  `Dial` data;
* likewise zeta knob `ζ=τ^13 ξ`, for axial frequency `ξ`
  in TC coordinates.

See `setting`.
-/
inductive Knob (d : Dim) (k : Kind)
  | dial (a : d.Dial k)
  | germ (v : Touch.GermVar)
  | zeta
  | reciprocal

abbrev Coeff (d : Dim) (k : Kind) := MvPolynomial (Knob d k) ℂ

variable {d : Dim} {k : Kind}

def Knob.slot : Option (d.Coord k) → Knob d k
  | none => .reciprocal
  | some c => .dial (.velocity c)

/-- Injection of plane parameters. -/
def slotMap (d : Dim) (k : Kind) :
    MvPolynomial (Option (d.Coord k)) ℂ →+* Coeff d k :=
  (MvPolynomial.rename Knob.slot).toRingHom

abbrev Fuel (d : Dim) (k : Kind) := MvPolynomial (d.Coord k) ℝ

section

variable [Request] [Design] [Zoom]

/-- Plane input data. -/
def sample (s : Strike k) (c : dims.Coord k) : K :=
  ![s.x c.1, s.z c.1, s.weight c.1] c.2

/-- Values of coefficient knobs, by strike and germ.
`fuel` is a polynomial in plane parameters whose value will
be reciprocated. -/
def setting (fuel : Fuel dims k) (g : Touch.GermVar → K)
    (τ ξ : K) (s : Strike k) : Knob dims k → K
  | .dial (.shearA i) => τ^13 * s.shearA i
  | .dial (.shearX i) => τ^13 * s.shearX i
  | .dial v => s.coords τ v
  | .germ v => g v
  | .zeta => τ^13 * ξ
  | .reciprocal => (aeval (sample s) fuel)⁻¹

end

/-- Plane input at a reference. -/
def refSample (v : d.Voice k ℝ) (c : d.Coord k) : ℝ :=
  ![v.x c.1, v.z c.1, v.w .head c.1] c.2

def refSlot (fuel : Fuel d k) (v : d.Voice k ℝ) :
    Option (d.Coord k) → ℝ
  | none => (eval (refSample v) fuel)⁻¹
  | some i => refSample v i

def refMap (fuel : Fuel d k) (v : d.Voice k ℝ) :
    MvPolynomial (Option (d.Coord k)) ℂ →ₐ[ℂ] ℂ :=
  aeval (fun i => (refSlot fuel v i : ℂ))

/-! ## Rotation from plane order -/

/-- Data built from a plane problem and family. -/
structure Rotor (d : Dim) (k : Kind) where
  /-- Denominator for recovery via the Schur interface. -/
  delta : Coeff d k
  /-- Controls denominator loss. Set before (and independently of)
  target precision. -/
  ordinal : ℕ
  test : Touch.Test
  /-- Template for a Tempest test. -/
  probe : MvPolynomial (d.Dial k) (Polynomial Glass.Recipe)
  /-- Companion reference polynomial in dilation. -/
  ref : Polynomial (Polynomial Glass.Recipe)
  /-- Static budget enabling the guarantees. -/
  budget : ℕ
  degree : probe.totalDegree ≤ budget
  ref_degree : ref.natDegree ≤ budget

namespace Rotor

variable {n : ℕ}

def inst [Zoom] (g : Touch.GermVar → K) (ξ : K) :
    Polynomial Glass.Recipe →+* K :=
  Polynomial.eval₂RingHom (aeval g).toRingHom ξ

section

variable [Request] [Design] [Zoom]

/-- Template substitution: given germ and axial payment unit
in TC coordinates, produce a Tempest. -/
def tempest (rs : Fin n → Rotor dims k) (g : Touch.GermVar → K)
    (cash : K) : Tempest k n where
  delta i z := MvPolynomial.map (inst g (cash*z)) (rs i).probe
  ref i z := Polynomial.map (inst g (cash*z)) (rs i).ref

end

/-- Loss budget. -/
def loss (r : Rotor d k) (D : ℝ) : ℝ :=
  (65*r.ordinal + 1) * D

def order : Touch.GermVar → ℕ
  | none => 0
  | some a => a.1.1

section

variable [Request] [Design] [Forecast] [Zoom]

/-- Guarantee for a rotor appearing in a given list (the other
entries irrelevant). -/
structure Guarantee (pattern : Glass.Pattern) (fuel : Fuel dims k)
    (rs : Fin n → Rotor dims k) (i : Fin n) : Prop where
  /-- The denominator agrees with the test value if the plane
  parameters admit reciprocation. -/
  eval (g : Touch.GermVar → K) (cash τ z : K) (s : Strike k) :
    aeval (sample s) fuel ≠ 0 →
    MvPolynomial.eval₂ KC.complex
        (fun v => (setting fuel g τ (cash*z) s v : KC)) (rs i).delta =
      ((tempest rs g cash).eval τ i z s : KC)
  /-- The test value on the actual placement is not too small. -/
  low (b : Book) (g : Touch.GermVar → K) (cash τ : K)
      (date : Date b.page) (L : Leg k → Line b.page) (x : Chit b.page K) :
    (rs i).budget ≤ c 17 →
    0 < b.f →
    (∀ v, Price (-((order v : ℝ)+1) * b.i 4) (g v)) →
    Price (-b.i 4) cash →
    Tempest.RequestOK b date x →
    Low (0.01*b.d) ((rs i).test.value g (cash * x (date, .cash))) →
    (tempest rs g cash).Lit b τ →
    (tempest rs g cash).Stable b τ date L
        (fun r => Matrix.of (pattern.specialize g r)) cash →
      Low ((rs i).loss b.d) ((tempest rs g cash).test b τ date L i x)
end

/-- Readiness of a rotor. Can be certified before choosing
fine parameters; gives guarantees under future design. -/
def Ready (pattern : Glass.Pattern) (fuel : Fuel d k)
    (r : Rotor d k) : Prop :=
  ∀ [Request] [Design] [Forecast] [Zoom] (h : d = dims)
    {n} (rs : Fin n → Rotor dims k) (i : Fin n), rs i = h ▸ r →
      Guarantee pattern (h ▸ fuel) rs i

theorem Ready.guarantee [Request] [Design] [Forecast] [Zoom]
    {pattern : Glass.Pattern} {fuel : Fuel dims k}
    (rs : Fin n → Rotor dims k) (i : Fin n)
    (h : (rs i).Ready pattern fuel) :
    Guarantee pattern fuel rs i :=
  h rfl rs i rfl

end Rotor

/-! ## Pocket-minor theorem -/

/-- Parametrix templates for a Schur system with a well-behaved
plane symbol. -/
class Theory [Chirp] : Prop where
  /-- If the reference has regular voice and the symbol meets
  the plane condition, we may choose a **fixed** exponent;
  then for any family of Schur problems (with this plane part)
  and target precision, we can construct a ready rotor whose
  denominator serves as key, with fixed charge constant. -/
  make {d : Dim} {k : Kind} (pattern : Glass.Pattern) (fuel : Fuel d k)
      {Row Col : Type} [Fintype Row] [Fintype Col]
      (A : Matrix Row Col (MvPolynomial (Option (Fin 3))
        (MvPolynomial (Option (d.Coord k)) ℂ)))
      (v : d.Voice k ℝ)
      (hum : v.Hum)
      (hf : eval (refSample v) fuel ≠ 0)
      (plane : Plane (refMap fuel v) A) :
    ∃ ordinal : ℕ,
      ∀ {I : Type 1} (M : I → Model Row Col (Fin 3) (Coeff d k)) (Hi : _)
        (_ : Schur M A (slotMap d k) (X (.dial .tau)) (X .zeta) Hi)
        (H : ℕ),
        ∃ r : Rotor d k, r.Ready pattern fuel ∧ r.ordinal = ordinal ∧
          ∃ c : ℝ, Key M r.delta H c

  valid [Request] [Design] [Zoom]
      {k : Kind} {n : ℕ} (rs : Fin n → Rotor dims k)
      (g : Touch.GermVar → K) (cash : K) :
    (∀ i, (rs i).budget ≤ c 17) →
      (Rotor.tempest rs g cash).Valid

  readable [Request] [Design] [Zoom]
      {k : Kind} {n : ℕ} (rs : Fin n → Rotor dims k)
      {α β : Type} [Reps α β] (g : α → Touch.GermVar → K)
      (cash : α → K) :
    (∀ v, Lifts (fun a => g a v)) →
    Lifts cash →
      Tempest.Readable (fun a => Rotor.tempest rs (g a) (cash a))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Minor
