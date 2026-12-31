module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldModeTheory

/-!
# Recurrence for polynomial approximation

In approximating isolated frequency data by polynomials in the
reed parameters (ADS jfabric), we use an iteration which produces
two approximants read off as the key and response. It works on
plane fields: the only inversion step is one with a *plane dual* at
zero. The recurrence is made up of operations that play well with
the oscillator ladder.

Here is the interface between

* validity and price estimates for the recurrence,
* its polynomial structure.

This lets one do degree counting without tracking approximation errors.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc
open scoped ComplexConjugate

variable [Zoom]

/-- Jet after carrier modulation, with carrier removed again. -/
def boosted (ζ : K4) (u : Invoice.Jet KC) : Invoice.Jet KC
  | .v i j => u (.v i j)
  | .d k i j => u (.d k i j) + KC.I * ζ k * u (.v i j)
  | .dd k l i j => u (.dd k l i j) +
      KC.I * ζ k * u (.d l i j) + KC.I * ζ l * u (.d k i j) -
      (ζ k : KC) * ζ l * u (.v i j)

namespace Pattern

/-! ## Data and regularity -/

open Invoice (Spot)

/-- A periodic scalar of angular width. -/
structure Angular (w : ℝ) (f : K → KC) : Prop where
  regular : UniformZ w f
  periodic (s k : K) (h : IntK k) : f (s + k * (2 * K.pi)) = f s

/-- Radial polynomial multiplier. -/
def Multiplier (w : ℝ) (d : ℕ) (f : K4 → KC) : Prop :=
  ∃ g : ℕ → K → KC, (∀ i, Angular w (g i)) ∧
    ∀ X, f X = ∑ i ∈ Finset.range (d+1), X 2 ^ i • g i (X 3)

/-- Data for the recurrence.

`skew` converts key to transverse offset. `load` are coefficients
for the density on fields, and `probe` for the direct action response.
Here they are polynomial approximants in the radial direction.
-/
structure Data where
  skew : K
  load : Spot → MF
  probe : Spot → Spot → K4 → KC

/-- Trial unknowns. `offset` is in temporal frequency. `field`
is a raw column, demodulated to the plane label with the plane key.
`mass` is an approximation to the squared normalization factor. -/
structure Trial where
  offset : K
  field : MF
  mass : K

variable [Request] [Design] [Forecast]

structure Order (s : Stage) (d : Data) : Prop where
  load (a : Spot) (i j : Fin 4) :
    Multiplier (s.fy s.b') (s.m.v 230.073) (fun X => d.load a X i j)
  probe (a b : Spot) :
    ∃ w, Multiplier w (s.m.v 230.073) (d.probe a b)

/-- The plane-zero trial. -/
def start (s : Stage) (r : Reed) : Trial :=
  ⟨0, s.wave (s.baseNote r), (2 * r.q * s.τ)⁻¹⟩

/-- Key readout. -/
def key (s : Stage) (r : Reed) (t : Trial) : K :=
  s.baseKey r + s.τ * t.offset

namespace Data

variable (d : Data) (s : Stage)

/-- Carrier covector of a trial offset. -/
def carrier (r : Reed) (δ : K) : K4 :=
  ![d.skew * (s.baseKey r + s.τ * δ), 0, 0, s.τ * δ]

/-- Perturbation of the density operator. -/
def drive (r : Reed) (δ : K) (u : MF) : MF :=
  (fun X => ∑ a, boosted (d.carrier s r δ) (jet4 u X) a • d.load a X)
    - s.rest.L u

/-- Slope proxy: differentiate the perturbed density (quadratic in
offset) and test back against the field. -/
def speed (r : Reed) (t : Trial) : K :=
  (listen t.field
    (d.drive s r (t.offset + 1) t.field - d.drive s r (t.offset - 1) t.field)).re / 2

/-- Response readout. -/
def response (r : Reed) (t : Trial) : KC :=
  t.mass • pave (fun X =>
    let j := boosted (d.carrier s r t.offset) (jet4 t.field X)
    ∑ a, ∑ b, d.probe a b X * j a * conj (j b))

/-- Step: one plane solve; Newton-like update of offset and mass. -/
def step (r : Reed) (t : Trial) : Trial :=
  let y := s.rest.answer (s.dual (s.baseNote r)) (d.drive s r t.offset t.field) 1
  ⟨t.offset - y.2.re / (2 * r.q * s.τ),
    y.1,
    t.mass + (1 - t.mass * d.speed s r t) / (2 * r.q * s.τ)⟩

end Data

/-! ## Soundness -/

/-- Spectral background at a test reed of positive charge. -/
structure Base (s : Stage) (r : Reed) : Prop where
  dual : s.dual (s.baseNote r) ≠ 0
  pass :
    s.rest.Pass (s.baseNote r).lab (s.dual (s.baseNote r))
      (Wide s.bandR (s.baseNote r).lab) s.pinLoss
  gap : GapOff s.toPlane s.bandR (s.baseNote r).lab (s.baseNote r).2 s.pinLoss

/-- A sound recurrence. Its invariant is parameterized by an accuracy
`e`. Output errors have price `e`; one step improves accuracy. -/
structure Sound (s : Stage) (keyboard : Keyboard) (H : MF) (p : ℝ)
    (d : Data) (r : Reed) (ready : ℝ → Trial → Prop) : Prop where
  start : ready 0 (start s r)
  field {e t} (h : ready e t) :
    Wide s.bandR (s.baseNote r).lab t.field ∧ SymF t.field
  source {e t} (h : ready e t) (δ : K) :
    Wide s.bandR (s.baseNote r).lab (d.drive s r δ t.field) ∧
    SymF (d.drive s r δ t.field)
  step {e t} (h : ready e t) (he : e ≤ s.fy (s.v 230.072)) :
    ready (e + s.fy 0.05) (d.step s r t)
  key {e t} (h : ready e t) :
    Price e (keyboard.root r - key s r t)
  response {e t} (h : ready e t) :
    Price (p + e) (keyboard.P H r - d.response s r t)

/-- Existence of recurrences for radially analytic tests. -/
structure Recurrences (s : Stage) (keyboard : Keyboard) : Prop where
  base {r : Reed} (hr : s.TestReed r) (hq : 0 < r.q) : Base s r
  test {H} (reg : Reg H) (still : Still H) {p} (radial : RadialData s p H) :
    ∃ d, Order s d ∧ ∀ r, s.TestReed r → 0 < r.q →
      ∃ ready, Sound s keyboard H p d r ready

end Pattern

/-- Polynomial approximation from recurrence structure. -/
class PolyTheory : Prop where
  polynomial [Zoom] [Request] [Design] [Forecast] {s : Stage} (hs : s.Valid)
    {t : Keyboard} (h : Pattern.Recurrences s t) :
    Polynomial s t

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Mode
