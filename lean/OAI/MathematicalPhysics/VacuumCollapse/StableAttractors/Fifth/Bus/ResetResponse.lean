module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthResetControl
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthResetContour
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Gate.ScatterWeight

/-!
# Nominal response and normalization of a detector head

Given center, frequency multiplier `ω` (so in sill coordinates the
desired probe carrier has covector `ω • Soft.pole`) and detector head (reset
plus three smooth beats and detector beat), define its initial payload
and reading on absolute metric profiles, `observe`.

We define the response by a specific coefficient: vary only LF at the first
detector beat, with the supplied token profiles held fixed, and take the linear
variation. The metric perturbation is cut down to a very small neighborhood of
the event; and we allow arbitrary magnitude, using a deterministic normalization.
Thus this can be evaluated wherever the input is in-band in this neighborhood.
`ratio` specifies the complex normalization by leading profile factors from
the head. Everything depends on just this head and not program tuning.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Bus

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ep (K H qbar)

variable [Epoch] [Cur]

def Beat.factor (g : Beat) : ℂ :=
  g.gate.color g.key 0

namespace Reset

variable (r : Reset)

/-- Passing through the smoother (beats `n` through `n+2`) at LF zero
with broad tokens, nominal epoch. -/
def brush (n : ℕ) (v : Profile) : Profile :=
  let f (g : Beat) := g.single 0 0 g.unitPay
  f (r.beat (n+2)) (f (r.beat (n+1)) (f (r.beat n) v))

def brushFactor (n : ℕ) : ℂ :=
  Contour.chain (r.beat n).factor (r.beat (n+1)).factor (r.beat (n+2)).factor

/-- Net factor multiplying the soft row conjugate in matched response
(apart from the gate's own color). -/
def legFactor (ω : ℝ) := ((-K.val / (4*ω) : ℝ) : ℂ)

/-- Complex gain in leading response. -/
def ratio (ω : ℝ) : ℂ :=
  r.read (seed (r.slot 4)) *
    (r.brushFactor 1 * star ((r.beat 0).factor * legFactor ω))

def carrier (ω : ℝ) : X 4 :=
  (ω / H.val) • Soft.pole

/-- Detector beat payload for this computation. See `Ep.detPay` for
payload assignment combining the two detector rows. -/
def initial (ω : ℝ) : Payload :=
  let b := r.beat 0
  let u := Imprint.detector b.collision b.tx (r.triple 1) (carrier ω)
  fun a => if a = b.leaf 0 then u 0 else if a = b.leaf 1 then u 1 else u 2

/-- Bare response of the first beat to LF, holding nominal token
profiles. -/
def scan (i : ℤ) (ω : ℝ) (f : LF) : Profile :=
  (r.beat 0).bare f i ((r.beat 0).inputs 0 i (r.initial ω))

def coef (i : ℤ) (ω : ℝ) (f : LF) : Profile :=
  K.pcoeff .arc (fun t => r.scan i ω (t • f)) 1

def reply (i : ℤ) (ω : ℝ) (f : LF) : ℂ :=
  r.read (r.brush 1 (r.coef i ω f))

/-- Localize perturbation to a neighborhood of the detector event. -/
def listen (x : X 4) (h : ER.TenF) : LF :=
  fun y => (K.window (0.88*qbar) (y-x) • h y, 0)

def vol (f : LF) : ℝ :=
  K.val ^ (2 : ℝ) * (1 + ⨆ y, ‖f y‖)

def amplifier (ω : ℝ) : ℂ :=
  (K.val ^ (qbar*Ep.s) : ℝ) / r.ratio ω

/-- Detector reading normalized to bus units (sensor). Localize metric,
rescale to fit LF budgets, take its `reply`, undo scaling; then amplify. -/
def observe (i : ℤ) (x : X 4) (ω : ℝ) (h : ER.TenF) : ℂ :=
  let f := listen x h
  r.amplifier ω * (vol f • r.reply i ω ((vol f)⁻¹ • f))

end Reset

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Bus
