module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kiosk.CollarConsole

/-!
# Readings, controls and repair

This file specifies the cabin part of the controls theory (`RelayTheory`).
It's used with the inner-region kinematics (`Kin.Cabin`), and fits into
`CollarTheory` for the full residual. Main features:

* actual calibration and accuracy of a forecast reading;
* control load (gradient of the reading), its Hessian symmetry,
  compatibility;
* support in a disposable collar (thinner than the forcing offsets);
* width, price bounds, and stability in a whole neighborhood;
* compatibility repair: a load to neutralize a given gauge defect;
* on packets, exact temporal annihilation.

The hypothesis on a calibrated cabin state is `Ready`, without
assuming boundary conditions or equations of motion. In
`predict` we can initialize this using an accurate forecast and
a transversality check at forecast values.

See ADS qscreen, qpre and iprice.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Kin Kiosk
open scoped Matrix

variable [Request] [Design] [Block]

namespace Kiosk

abbrev postage : ℝ := 10^10 * life

structure Ready (N : Panel) (c : Pair) : Prop where
  worthy : N.q.Worthy
  wide : Wide cycle N.q.width c
  cal : Cal N c

/-- Input condition for compatibility repair. -/
structure Wanted (N : Panel) (D : Defect) : Prop where
  present : N.marks ≠ none
  wide : WideF cycle N.q.width D
  short : ShortF (3 + 5.8 * mon N.q.width) D

/-! ## Initializing calibration -/

section
open Wave Wave.Lab
variable [Loom]

/-- Basic requirements on the forecast data of the regular metric. -/
structure Lamp (u : ℝ) (g : LabTen) : Prop where
  low : 0 ≤ u
  high : u ≤ lumen
  lifts : Lifts (lamp g)
  cost : SigCost (-u) (lamp g)
  axes : Price 0 (getQ (centerConn g))

structure NormPred (M : Marks) (g : LabTen) : Prop where
  zero : Price 1 (M.pred g 0)
  jac (x y) : Price 0 x → Price 0 y → Price 1 (difZ (M.pred g) x y - y)

/-- Forecast facts for a cabin state. -/
structure Accurate (N : Panel) (c : Pair) (g : LabTen) : Prop where
  electric (T) : Price (life - 10^100*lumen)
    (auspice N.q.width N.reader c T - Spectrum.observe (getQ (centerConn g)) (lamp g (ftn*T)))
  lapse (T) : Price (life - lumen) (dialL c.2 T - dialL c.2 0)
  rate (T) : Price (2*life - lumen) (dialV c.2 T - dialV c.2 0)

end

variable [Feedback]

/-! ## Operations -/

structure Impulse (N : Panel) (c : Pair) (κ : Signal) : Prop where
  wide : Wide cycle N.q.width (impulse N c κ)
  even : EvenPair c → EvenPair (impulse N c κ)
  yaw {p} : 0 ≤ p → Yaw p c → Yaw p (impulse N c κ)
  scan {T q} : -life ≤ q → q ≤ 0 → SigScan N κ T q →
    Scan T q c → Scan T q (impulse N c κ)
  short : ShortF (3 + mon N.q.width) (impulse N c κ).1
  cost {v} : SigCost v κ → Cost (v - postage) (impulse N c κ)
  gradient {h} : Wide cycle N.q.width h → work cycle (impulse N c κ) h = dRecord N c κ h
  compat : Compat c (impulse N c κ)

structure Differential (N : Panel) (c : Pair) (κ : Signal) (h : Pair) : Prop where
  wide : Wide cycle N.q.width (dImpulse N c κ h)
  even : EvenPair c → EvenPair h → EvenPair (dImpulse N c κ h)
  yaw {p} : 0 ≤ p → Yaw p c → Yaw p h → Yaw p (dImpulse N c κ h)
  scan {T q} : -life ≤ q → q ≤ 0 → SigScan N κ T q →
    Scan T q c → Scan T q h → Scan T q (dImpulse N c κ h)
  short : ShortF (3 + mon N.q.width) (dImpulse N c κ h).1
  cost {u v} : SigCost v κ → Cost u h → Cost (v + u - postage) (dImpulse N c κ h)
  hollow {q : K → ℝ} : (∀ T, -life ≤ q T ∧ q T ≤ 0 ∧ SigScan N κ T (q T) ∧ Scan T (q T) c) →
    HollowPair cycle q h → HollowPair cycle q (dImpulse N c κ h)
  sym {j} : Wide cycle N.q.width j →
    work cycle (dImpulse N c κ h) j = work cycle (dImpulse N c κ j) h

structure Repair (N : Panel) (c : Pair) (D : Defect) : Prop where
  wide : Wide cycle N.q.width (patch N c D)
  even : EvenPair c → EvenV D → EvenPair (patch N c D)
  yaw {p} : 0 ≤ p → Yaw p c → YawF p D → Yaw p (patch N c D)
  scan {T q} : -life ≤ q → q ≤ 0 → SigScan N 0 T q →
    Scan T q c → ScanF T q D → Scan T q (patch N c D)
  short : ShortF (3 + 6 * mon N.q.width) (patch N c D).1
  cost {u} : CostF u D → Cost (u - postage) (patch N c D)
  hollow {q : K → ℝ} : (∀ T, -life ≤ q T ∧ q T ≤ 0 ∧ SigScan N 0 T (q T) ∧ Scan T (q T) c) →
    HollowF cycle q D → HollowPair cycle q (patch N c D)
  div (x) (hx : x ∈ cabin) :
    (2 : K) • (c.1 x *ᵥ Ext.EE.Spot.divDen c.1 (patch N c D).1 x) = -D x
  time (T) : timeCharge c (patch N c D) T = 0
  axis (T) : axisCharge c (patch N c D) T = 0

structure Console (N : Panel) (c : Pair) : Prop where
  output {κ} : Tone N κ → Impulse N c κ
  differential {κ h} : Tone N κ → Wide cycle N.q.width h → Differential N c κ h
  repair {D} : Wanted N D → Repair N c D
  impulse_zero : Same (impulse N c 0) 0
  impulse_add {κ χ} : Tone N κ → Tone N χ →
    Same (impulse N c (κ + χ)) (impulse N c κ + impulse N c χ)
  impulse_smul {κ} : Tone N κ → ∀ a : K,
    Same (impulse N c (a • κ)) (a • impulse N c κ)
  dImpulse_zero {κ} : Tone N κ → Same (dImpulse N c κ 0) 0
  dImpulse_add {κ h j} : Tone N κ → Wide cycle N.q.width h → Wide cycle N.q.width j →
    Same (dImpulse N c κ (h+j)) (dImpulse N c κ h + dImpulse N c κ j)
  dImpulse_smul {κ h} : Tone N κ → Wide cycle N.q.width h → ∀ a : K,
    Same (dImpulse N c κ (a • h)) (a • dImpulse N c κ h)
  dImpulse_tone_zero {h} : Wide cycle N.q.width h → Same (dImpulse N c 0 h) 0
  dImpulse_tone_add {κ χ h} : Tone N κ → Tone N χ → Wide cycle N.q.width h →
    Same (dImpulse N c (κ + χ) h) (dImpulse N c κ h + dImpulse N c χ h)
  dImpulse_tone_smul {κ h} : Tone N κ → Wide cycle N.q.width h → ∀ a : K,
    Same (dImpulse N c (a • κ) h) (a • dImpulse N c κ h)
  patch_zero : N.marks ≠ none → Same (patch N c 0) 0
  patch_add {D D'} : Wanted N D → Wanted N D' →
    Same (patch N c (D + D')) (patch N c D + patch N c D')
  patch_smul {D} : Wanted N D → ∀ a : K,
    Same (patch N c (a • D)) (a • patch N c D)
  stable {d} : Wide cycle N.q.width d → Cost postage (d-c) → Ready N d
  stability {κ u v d} : Tone N κ → SigCost v κ → Wide cycle N.q.width d →
    postage ≤ u → Cost u (d-c) →
      Price (v+u-postage) (record N d κ - record N c κ) ∧
      Cost (v+u-postage) (impulse N d κ - impulse N c κ)
  record_congr {d} : Ready N d → Same c d → record N c = record N d
  impulse_congr {κ d} : Tone N κ → Ready N d → Same c d → Same (impulse N c κ) (impulse N d κ)
  dImpulse_congr {κ d h j} : Tone N κ → Ready N d → Same c d →
    Wide cycle N.q.width h → Wide cycle N.q.width j → Same h j →
      Same (dImpulse N c κ h) (dImpulse N d κ j)
  patch_congr {d D D'} : Ready N d → Same c d →
    Wanted N D → Wanted N D' → Set.EqOn D D' cabin → Same (patch N c D) (patch N d D')

/-! ## Paths -/

structure PathReady (N : Panel) (f : K → Pair) : Prop where
  ready : ∀ z ∈ delta, Ready N (f z)
  path : PathPair f

structure PathTone (N : Panel) (χ : K → Signal) : Prop where
  tone : ∀ z ∈ delta, Tone N (χ z)
  cost : ∃ v, ∀ z ∈ delta, SigCost v (χ z)
  arc : ∀ t, Arc (fun z => χ z t)

def variation (χ : K → Signal) : Signal :=
  fun t => difZ (fun z => χ z t) 0 1

end Kiosk

open Wave Wave.Lab

variable [Loom] [Feedback]

class RelayTheory : Prop where
  record_linear (N c) : IsLinearMap K (record N c)
  console {N c} : Ready N c → Console N c

  arc_record {N f χ} : PathReady N f → PathTone N χ →
    Arc (fun z => record N (f z) (χ z))
  var_record {N f χ} : PathReady N f → PathTone N χ →
    difZ (fun z => record N (f z) (χ z)) 0 1 =
      dRecord N (f 0) (χ 0) (vary f) + record N (f 0) (variation χ)
  path_impulse {N f χ} : PathReady N f → PathTone N χ →
    PathPair (fun z => impulse N (f z) (χ z))
  var_impulse {N f χ} : PathReady N f → PathTone N χ →
    Same (vary (fun z => impulse N (f z) (χ z)))
      (dImpulse N (f 0) (χ 0) (vary f) + impulse N (f 0) (variation χ))
  path_patch {N f D u} : PathReady N f →
    (∀ z ∈ delta, Wanted N (D z) ∧ CostF u (D z)) → PathF D →
      PathPair (fun z => patch N (f z) (D z))

  joint_record {X R : Type} [Reps X R] {s : Set X} {N f χ v} :
    (∀ x ∈ s, Ready N (f x)) → Joint s f →
    (∀ x ∈ s, Tone N (χ x) ∧ SigCost v (χ x)) →
    LiftsOn (Function.uncurry χ) (s ×ˢ Set.univ) →
      LiftsOn (fun x => record N (f x) (χ x)) s
  joint_impulse {X R : Type} [Reps X R] {s : Set X} {N f χ v} :
    (∀ x ∈ s, Ready N (f x)) → Joint s f →
    (∀ x ∈ s, Tone N (χ x) ∧ SigCost v (χ x)) →
    LiftsOn (Function.uncurry χ) (s ×ˢ Set.univ) →
      Joint s (fun x => impulse N (f x) (χ x))
  joint_patch {X R : Type} [Reps X R] {s : Set X} {N f D u} :
    (∀ x ∈ s, Ready N (f x)) → Joint s f →
    (∀ x ∈ s, Wanted N (D x) ∧ CostF u (D x)) → JointF s D →
      Joint s (fun x => patch N (f x) (D x))

  tone_zero (N) : Tone N 0
  tone_add {N κ χ} : Tone N κ → Tone N χ → Tone N (κ + χ)
  tone_sub {N κ χ} : Tone N κ → Tone N χ → Tone N (κ - χ)
  tone_smul {N κ} : Tone N κ → ∀ a : K, Tone N (a • κ)
  tone_cost {N κ} : Tone N κ → ∃ v, SigCost v κ
  tone_variation {N χ} : PathTone N χ → Tone N (variation χ)

  frame_lifts {p : Pilot} {c T} {r : Reader} :
    p.Worthy → r.Ok → Wide cycle p.width c → NearPilot p c →
      Lifts (fun φ => r.decode (rawJets p.width r c T φ))

  predict {N : Panel} {c u g M} :
    N.q.Worthy → Wide cycle N.q.width c → NearPilot N.q c →
    N.marks = some M → Tested N M →
    Lamp u g → NormPred M g → Accurate N c g →
      Cal N c ∧
        ∃ x, Price 0 x ∧ M.pred g x = 0 ∧ ∀ κ, Tone N κ → ∀ v, SigCost v κ →
          Price (v - u) (record N c κ) ∧
          Price (v + life - Design.c 129 * lumen) (record N c κ - fore g (M.step x) κ)
  pred_stable {N : Panel} {u v g h M} :
    N.marks = some M → Tested N M → Lamp u g → Lamp v h →
    SigCost (life/8) (lamp h - lamp g) →
    Price (life/8) (getQ (centerConn h) - getQ (centerConn g)) →
    NormPred M g → NormPred M h

namespace Kiosk
export RelayTheory (console predict)
end Kiosk

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen
