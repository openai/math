module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTunePrismAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTunePrint
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneRequest
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWork
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdLensGateClock
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitSeat
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.GaugeGood
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.SenseSpots
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBusDetAddr

/-!
# Emission and probe geometry

Metric caps, probe ray estimates including frequency patch conditions
and absence of caustics for the horizontal data from the detector.
And preservation of the test prism by the short Hamilton flow as
in Sense.2. Work levels: through 51.
See `Print`, `Prism`, `Request` for setup/input; `ProbeAPI` for the
proofs (and some additional conclusions).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ray

variable [Epoch]

/-- Jacobian of centered aligned to Eulerian (integer shift i immaterial). -/
def printJacobian [Cur] (late : Bool) (x : X 4) :=
  jac chart (x + vertex late)

/-- Full covector in Eulerian from phase coordinates in print chart. -/
def printEu [Cur] (late : Bool) (x : X 4) (ξ : X 3) : X 4 :=
  (printJacobian late x).inv.tp.mv (cov (print0 late x) 0 ξ)

/-- Regularity near emission, also valid near probe paths. -/
structure ClearPixel (G : ℋ (X 4 → Mat 4)) (x : ℋ (X 4)) : Prop where
  temporal : Ev (TemporalAt 16 G x)
  size : ordinary.Dom (temporalSize (G x)) 1
  low : ordinary.Dom (tape 16 G x) 1
  cap : K.Sym z 0 G x
  jets (w : List (Fin 4)) : w.length ≤ 16 → K.Sym z 0 (pds w G) x

/-- Local flow on the larger near-print neighborhood
(see `PhotoExtra.route`). -/
structure PrintRoute (G : ℋ (X 4 → Mat 4)) (s t : ℋ ℝ) (Z : ℋ (Phase 3)) : Prop where
  flows : Ev (Flows G 0 s t Z)
  disp : K.g.Dom (flow G 0 s t Z - Z) ‖s - t‖
  remains : K.Bd (-0.8*l) (Ray.event t (flow G 0 s t Z))
  drift : K.g.Drift ⊤
    (fun a : ℝ × ℝ × Phase 3 => flow G 0 a.1 a.2.1 a.2.2) (s, t, Z)
    (fun _ => K.val ^ z) (K.val ^ (-z))

/-- Local flow in the test box. The length in the time coordinate can be either sign. -/
structure ClearStep (G : ℋ (X 4 → Mat 4)) (s t : ℋ ℝ) (Z : ℋ (Phase 3)) : Prop where
  flows : Ev (Flows G 0 s t Z)
  stays : TestBox (flow G 0 s t Z)
  sym : K.Sym z 0
    (fun a : ℝ × ℝ × Phase 3 => flow G 0 a.1 a.2.1 a.2.2) (s, t, Z)
  drift : K.g.Drift ⊤
    (fun a : ℝ × ℝ × Phase 3 => flow G 0 a.1 a.2.1 a.2.2) (s, t, Z)
    (fun _ => K.val ^ z) (K.val ^ (-z))

/-- Print coordinates agree with epoch and chart conventions. -/
structure PrintExact [Cur] : Prop where
  periodic (late) : Cyl.Periodic (print0 late) Δ
  from_time (late i x) : fromPrint late i x 0 = x 0 + (printTime late + mark i)
  to_time (late i x) : toPrint late i x 0 = x 0 - (printTime late + mark i)
  from_shift (late i j x) :
    fromPrint late (i+j) x = fromPrint late i x + X.cons (mark j) 0
  to_shift (late i j x) :
    toPrint late (i+j) (x + X.cons (mark j) 0) = toPrint late i x
  from_to (late i x) : fromPrint late i (toPrint late i x) = x
  to_from (late i x) : toPrint late i (fromPrint late i x) = x
  jac_from (late i x) : jac (fromPrint late i) x = printJacobian late x
  jac_to (late i x) :
    jac (toPrint late i) (fromPrint late i x) = (printJacobian late x).inv
  pull (late i) :
    pullMetric (fromPrint late i) (ER.tensor g0) = print0 late

/-- Launch zone properties. Broader spatial ball good at any time (in print0). -/
class Photo : Prop extends PrismWindow where
  data : Ev PrintExact
  jac_reg (late : ℋ Bool) (x : ℋ (X 4)) :
    K.Sym z 0 (printJacobian late) x ∧
    ordinary.Dom (printJacobian late x) 1 ∧
    ordinary.Dom (printJacobian late x).inv 1
  from_reg (late : ℋ Bool) (i : ℋ ℤ) (x : ℋ (X 4)) :
    K.g.Drift ⊤ (fromPrint late i) x (fun _ => K.val ^ z) (K.val ^ (-z))
  to_reg (late : ℋ Bool) (i : ℋ ℤ) (x : ℋ (X 4)) :
    K.g.Drift ⊤ (toPrint late i) x (fun _ => K.val ^ z) (K.val ^ (-z))
  axis (late : ℋ Bool) (x : ℋ (X 4)) :
    H.Bd (-0.2) (X.tail x) →
    ClearPixel (print0 late) x ∧
    Ev (∀ i, fromPrint late i x ∈ work 1)
  world (late : ℋ Bool) (x : ℋ (X 4)) :
    K.Bd (-0.8*l) x →
    ClearPixel (print0 late) x ∧ ClearPixel (phys0 late) x ∧
    Ev (∀ i, fromPrint late i x ∈ work 1) ∧
    Fifth.GaugeGood K z (phys0 late) x
  short (late : ℋ Bool) (s t : ℋ ℝ) (Z : ℋ (Phase 3)) :
    K.Bd (-l) s → K.Bd (-l) t → TestBox Z →
    ClearStep (print0 late) s t Z ∧ ClearStep (phys0 late) s t Z ∧
    Ev (flow (print0 late) 0 s t Z = flow (phys0 late) 0 s t Z)

/-- Probe rescaled to order one at launch. -/
def probeDim [Cur] (P : Fifth.Probe) (t : ℝ) : Phase 3 :=
  dil (K.val ^ (-q)) (probeRay P t)

/-- Estimates in centered aligned coordinates for a probe from
an early print (i.e. `late = false`). In particular we read off
the engineered grid at emission (`sample`), the patch/frequency
bounds (`patch`) and the horizontal noncaustic bound (`spatial`).

`t=0` emission; `t=probeEnd` detection, then continuation
to `probeStop P`. In `hit`, period `i` of printing corresponds
to period `i + probeLag` of detection. -/
structure ProbeFlight (P : ℋ Fifth.Probe) : Prop where
  -- Times
  stop : Ev (probeEnd < probeStop P)
  span : ordinary.Dom (probeStop P - probeEnd) 1
  room : ordinary.Dom (1 : ℋ ℝ) (probeStop P - probeEnd)
  late (c : ℝ) : Ev (c < probeEnd)
  -- Emission
  freq : Ev (- (probeRay P 0).2 0 = K.val ^ q * P.freq K.val)
  sample : Cv ((cluster ^ 2)⁻¹ • (testInv (probeRay P 0) - probeCenter) - P.grid) 0
  prism (t : ℋ ℝ) : Ev (t ∈ probeWindow P) → ordinary.Dom t 1 →
    TestBox (probeDim P t)
  -- Flight (actual trajectory in both normalizations)
  sol : Ev (Sol (print0 false) 0 (probeRay P) (probeWindow P))
  sol_dim : Ev (Sol (print0 false) 0 (probeDim P) (probeWindow P))
  pixel (t : ℋ ℝ) (x : ℋ (X 4)) : Ev (t ∈ probeWindow P) →
    K.Bd (-2*j) (x - Ray.event t (probeRay P t)) →
    ClearPixel (print0 false) x ∧
    Ev (∀ i, fromPrint false i x ∈ work 51)
  patch (t : ℋ ℝ) : Ev (t ∈ probeWindow P) →
    Ev ((probeRay P t).2 0 < 0 ∧
      printEu false (Ray.event t (probeRay P t)) (probeRay P t).2 1 < 0) ∧
    ordinary.Dom (probeDim P t).1 1 ∧
    ordinary.Dom (probeDim P t).2 (Real.exp (-κ*t)) ∧
    ordinary.Dom (Real.exp (-κ*t)) ((probeDim P t).2 0) ∧
    ordinary.Dom ((probeRay P t).2 0)
      (printEu false (Ray.event t (probeRay P t)) (probeRay P t).2 1)
  jac_bound (s t : ℋ ℝ) : Ev (s ∈ probeWindow P) → Ev (t ∈ probeWindow P) →
    K.Bd (4*j) (fderiv ℝ (flow (print0 false) 0 s t) (probeDim P s))
  spatial (t : ℋ ℝ) : Ev (t ∈ probeWindow P) →
    K.Lo (-4*j) (Mat.det (jac
      (fun x => (flow (print0 false) 0 probeEnd t (x, (probeDim P probeEnd).2)).1)
      (probeDim P probeEnd).1))
  -- Detection
  hit : Ev (∀ i,
    fromPrint false i (Ray.event probeEnd (probeRay P probeEnd)) =
      (sillAt (detAddr P) (i+probeLag)).x)
  incident :
    ∃ k : ℋ ℝ, K.Mag (q-j) k ∧
      Ev (0 < k ∧ ∀ i,
        printEu false (Ray.event probeEnd (probeRay P probeEnd)) (probeRay P probeEnd).2 =
          k • (sillAt (detAddr P) i).cov Kit.ghost)
  exit : Ev (∀ i,
    fromPrint false i (Ray.event (probeStop P) (probeRay P (probeStop P))) ∉ work 49)

class ProbeGeometry : Prop extends Photo where
  flight (P : ℋ Fifth.Probe) : ProbeFlight P
  center : ordinary.Dom probeCenter 1
  bias : ordinary.Dom (probeEnd - (s-1/2)*j*Real.log K.val) 1
  time {P : ℋ Fifth.Probe} {t : ℋ ℝ} : Ev (t ∈ probeWindow P) → K.Bd 0 t

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
