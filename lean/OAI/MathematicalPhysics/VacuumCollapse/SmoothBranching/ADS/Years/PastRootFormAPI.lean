module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRootForm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.CapsWidth
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Estimates and identities for the nonlinear action

Compare ADS X flat and Y setup. Here we record exact identities
(cost-free) and some basic estimates; the key estimates at critical
regularity use much more structure.

The lifted pairing identity `FormAPI.weak` is how the equation
is used. Expanded forms are supplied for the nonlinearity and its
derivative (for use with polarized estimates). Also, at an actual
solution we have an alternative way to write the Hessian, with
a simple dependence on the phase-space variables (`deriv_core`).

We take conormal fields as domain. In particular we must allow
fields without any good estimates for the normal derivative,
even elliptical components of the pair variable. A favorable
feature in bounding the raw cubic and quartic forms is a full
derivative gain on some slots (connection fields).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years

set_option autoImplicit false

@[expose] public section
noncomputable section

open RM Action Null Ultra Micro MeasureTheory
open scoped ENNReal Matrix.Norms.Elementwise

/-! ### Remainder terms for the expansion -/

section
variable [Request] [Design] [Scene] [Null.Tie] [UIdx] [Horizon] [RawKit] [StagePt]

def gRest (u t : RawField) : ℂ :=
  let v := tied u
  let t' := tieDeriv u t
  3 * cubic (tie u u) (tie u u) t' +
    12 * cubic (tie u u) u (tie u t) +
    4 * quartic v v v t'

def dRest (u h t : RawField) : ℂ :=
  let v := tied u
  let h' := tieDeriv u h
  let t' := tieDeriv u t
  12 * cubic (tie u h) (tie u u) t' +
    6 * cubic (tie u u) (tie u u) (tie h t) +
    24 * cubic (tie u h) u (tie u t) +
    12 * cubic (tie u u) h (tie u t) +
    12 * cubic (tie u u) u (tie h t) +
    12 * quartic h' v v t' +
    8 * quartic v v v (tie h t)

attribute [irreducible] gRest dRest
end

/-! ### Raw forms -/

variable [Request] [Design] [Scene] [RawKit] [Stage]

/-- Crude estimates and symmetries for the raw multilinear terms.

`_crude` needs a few conormal derivatives, but only L² for one slot.
With a near-galaxy test slot there are negligible errors if other
slots are negligible there. Finally, we can take the L²-gradient
on bandwidth-class inputs without losing the bandwidth.
-/
class RawFormAPI : Prop where
  tri_integrable {x y z : Hy RawField}
    (hx : Conorm x) (hy : Conorm y) (hz : Conorm z) :
    Ev (Integrable (fun p =>
      triAt p (realizePhase x p) (realizePhase y p) (realizePhase z p)) cylVol)
  quart_integrable {x y z t : Hy RawField}
    (hx : Conorm x) (hy : Conorm y) (hz : Conorm z) (ht : Conorm t) :
    Ev (Integrable (fun p =>
      quartAt p (realizePhase x p) (realizePhase y p)
        (realizePhase z p) (realizePhase t p)) cylVol)

  rawTri_swap : Ev (∀ x y z, rawTri x y z = rawTri x z y)
  rawQuart_swap_left : Ev (∀ x y z t, rawQuart x y z t = rawQuart y x z t)
  rawQuart_swap_right : Ev (∀ x y z t, rawQuart x y z t = rawQuart x y t z)
  cubic_swap01 : Ev (∀ x y z, cubic x y z = cubic y x z)
  cubic_swap12 : Ev (∀ x y z, cubic x y z = cubic x z y)
  quartic_swap01 : Ev (∀ x y z t, quartic x y z t = quartic y x z t)
  quartic_swap12 : Ev (∀ x y z t, quartic x y z t = quartic x z y t)
  quartic_swap23 : Ev (∀ x y z t, quartic x y z t = quartic x y t z)
  rawB_swap : Ev (∀ v h t, rawB v h t = rawB v t h)

  rawTri_wall {x y z : Hy RawField} (hx : Conorm x) (hy : Conorm y) (hz : Conorm z) :
    Ev (let M := reflectState .wall; rawTri (M x) (M y) (M z) = rawTri x y z)
  rawQuart_wall {x y z t : Hy RawField}
    (hx : Conorm x) (hy : Conorm y) (hz : Conorm z) (ht : Conorm t) :
    Ev (let M := reflectState .wall
        rawQuart (M x) (M y) (M z) (M t) = rawQuart x y z t)

  cubic_crude {x y t : Hy RawField} {A B C : Hy ℝ}
    (hx : MotifOver 4 faint A x) (hy : MotifOver 4 faint B y)
    (ht : Conorm t) (hc : OBall faint 1 t C) :
    ‖cubic x y t‖ ≲[faint] A * B * C
  quartic_crude {x y z t : Hy RawField} {A B C T : Hy ℝ}
    (hx : MotifOver 4 faint A x) (hy : MotifOver 4 faint B y)
    (hz : MotifOver 4 faint C z)
    (ht : Conorm t) (hc : OBall faint 1 t T) :
    ‖quartic x y z t‖ ≲[faint] A * B * C * T

  cubic_near_zero {x y t : Hy RawField} {i : HPane}
    (hx : Motif 4 x) (hy : Motif 4 y) (ht : Motif 4 t)
    (hx0 : Agree x 0 i) (ht' : Near t i) :
    ‖cubic x y t‖ ≺[coarse] 1
  quartic_near_zero {x y z t : Hy RawField} {i : HPane}
    (hx : Motif 4 x) (hy : Motif 4 y) (hz : Motif 4 z) (ht : Motif 4 t)
    (hx0 : Agree x 0 i) (ht' : Near t i) :
    ‖quartic x y z t‖ ≺[coarse] 1

  cubic_bw {l p : Hy ℝ} {x y : Hy RawField}
    (hx : Leak.Bw l p x) (hy : Leak.Bw l p y) :
    ∃ v : Hy RawField, Leak.Bw l p v ∧ ∀ t : Hy RawField,
      Conorm t → Ev (cubic x y t = cbra t v)

  quartic_bw {l p : Hy ℝ} {x y z : Hy RawField}
    (hx : Leak.Bw l p x) (hy : Leak.Bw l p y) (hz : Leak.Bw l p z) :
    ∃ v : Hy RawField, Leak.Bw l p v ∧ ∀ t : Hy RawField,
      Conorm t → Ev (quartic x y z t = cbra t v)

  /-- Re-expressing the Hessian via one matrix multiplier. -/
  rawB_pow {v h t : Hy RawField}
    (hv : Conorm v) (hh : Conorm h) (ht : Conorm t)
    (hpow : Ev (MemLp (fun p => powMatrix p (realizePhase v p)) ∞ cylVol)) :
    Ev (rawB v h t =
      cbra (projectPhase t)
        (matrixOp (fun p => powMatrix p (realizePhase v p)) (projectPhase h)))

/-- Coarse control of the forcing from control of the state. -/
class RawMotifAPI [Kit] : Prop where
  force {v F : Hy RawField} (hv : Motif D v) (hF : Ev (Fits 1 F))
    (he : Ev (∀ w, Fits 1 w → rawVar F v w = 0)) : Motif 8 F

/-! ### Expansion of the corrected action -/

variable [Kit] [Pace] [Null.Tie]

/-- Facts on the derivative of the corrected action at `u`. -/
class FormAPI : Prop where
  weak [Span] [GoodSpan] {F u : Hy RawField} {x : Hy RunField}
    (hF : Conorm F) (hu : Conorm u)
    (he : ∀ t : Hy RawField, Conorm t → Ev (rawVar F (tied u) t = 0))
    (hx : Ev (x = extractPair u))
    {t : Hy RunField} (ht : Conorm t) :
    Ev (cbra (wavePart t) (opPi (wavePart x)) +
      cbra (ellPart t) (ellFlip (ellPart x)) +
      gForce F x t = 0)

  expansion [Span] [GoodSpan] {F u t : Hy RawField}
    (hF : Conorm F) (hu : Conorm u) (ht : Conorm t) :
    Ev (gGrad F u t =
      -cbra t F - 2 * cbra (tie u t) F +
      gThree u u t + gFour u u u t + gRest u t)
  deriv_expansion [Span] [GoodSpan] {F u h t : Hy RawField}
    (hF : Conorm F) (hu : Conorm u) (hh : Conorm h) (ht : Conorm t) :
    Ev (deriv (fun z : ℂ => gGrad F (u + z • h) t) 0 =
      -(2 * cbra (tie h t) F) +
      2 * gThree h u t +
      2 * gFour h u u t + gFour u u h t + dRest u h t)
  deriv_core [Span] [GoodSpan] {F u h t : Hy RawField}
    (hF : Conorm F) (hu : Conorm u)
    (he : ∀ s : Hy RawField, Conorm s → Ev (rawVar F (tied u) s = 0))
    (hh : Conorm h) (ht : Conorm t) :
    Ev (deriv (fun z : ℂ => gGrad F (u + z • h) t) 0 = hessCore u h t)

  wall [Span] [GoodSpan] {F : Hy RawField} {x t : Hy RunField}
    (hF : Conorm F) (hx : Conorm x) (ht : Conorm t) :
    Ev (gForce (reflectState .wall F) (reflectRun .wall x) (reflectRun .wall t) = gForce F x t)

  gGrad_agree [Span] [GoodSpan] {i : HPane} {F G u v t : Hy RawField}
    (hF : Motif 4 F) (hG : Motif 4 G)
    (hu : Motif 4 u) (hv : Motif 4 v)
    (ht : Motif 4 t)
    (hnt : Near t i)
    (hFG : Agree F G i) (huv : Agree u v i) :
    ‖gGrad F u t - gGrad G v t‖ ≺[coarse] 1
  gGrad_crude [Span] [GoodSpan] {i : HPane} {F u t : Hy RawField} {A B : Hy ℝ}
    (hF : Motif 4 F) (hu : Motif 4 u) (ht : Motif 4 t) (hnt : Near t i)
    (hlF : MotifOver 4 faint A (Wide i F))
    (hlu : MotifOver 4 faint A (Wide i u))
    (hlt : OBall faint 1 t B)
    (ha : 1 ≲[faint] A) (hb : 1 ≲[coarse] B) :
    ‖gGrad F u t‖ ≲[faint] A^7 * B * P (mark i) ^ 200

  gForce_bw [Span] [GoodSpan] {l p : Hy ℝ} {F : Hy RawField} {x : Hy RunField}
    (hF : Leak.Bw l p F) (hx : Leak.Bw l p x) :
    ∃ y : Hy RunField, Leak.Bw l p y ∧ ∀ t : Hy RunField,
      Conorm t → Ev (gForce F x t = cbra t y)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years
