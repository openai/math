module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthResetControl
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Bus.ResetResponse -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthResetSensor

/-!
# Reset module contract for Bus

`ResetOK` and `DetectorOK` are the laws for transporting profiles through
resets and detector heads on selected beat paths. See `Fifth.Reset.Theorem`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

public section
noncomputable section

open Fifth Fifth.Bus

variable [Epoch]

/-- Beat-0 detector payload (all rows). -/
def detPay : ℋ (Probe → Payload) := /-impl-/
  fun P a =>
    let side := a.tail == Soft.key true
    (detReset P side).initial (detFreq P) a

/-- Normalization associated with the detector through its reset.
See `DetectorLaw.tiny`. -/
def detRatio : ℋ (Probe → Bool → ℂ) := /-impl-/
  fun P b => (detReset P b).ratio (detFreq P)

@[expose] def detSource [Cur] (f : LF) (i : ℤ) (P : Probe) (b : Bool) : Profile :=
  (detReset P b).source f i (detPay P)

@[expose] section

local notation "top" => (0.051 - a)

/-- Complex-linear (in powers) transport with very accurate rank-one
approximation. Sends a profile to a multiple of the outgoing template
up to a very expensive error; multiplier is the complex-linear reading.
And doesn't attenuate tips, i.e. nice profiles with central value of unit magnitude in powers. -/
structure ResetLaw (r : ℋ Reset) : Prop where
  pay (n : ℕ) (_ : 4 ≤ n ∧ n < last) :
    Beat.Allowed (r.beat n) (some 2) (r.pay n)
  rough {v : ℋ Profile} {c : ℝ} (hv : K.Rapid top c v) (n : ℕ) (hn : n ≤ last) :
    K.Rapid top (c - 500) (r.via v n)
  sends {v : ℋ Profile} {c : ℝ} (hv : K.Rapid top c v) :
    Tight (r.slot last) 0 (c-500) (r.send v)
  tight {v : ℋ Profile} {c : ℝ} (hv : Tight (r.slot 4) 0 c v) :
    Tight (r.slot last) 0 c (r.send v)
  tip {v : ℋ Profile} (hv : Tip (r.slot 4) v) :
    Tip (r.slot last) (r.send v)

  tpl : Tip (r.slot last) r.tpl
  rank {v : ℋ Profile} {c : ℝ} (hv : K.Rapid top c v) :
    Tight (r.slot last) 0 (c + 1000000000) (r.send v - r.read v • r.tpl)
  add {v w : ℋ Profile} {c d : ℝ}
      (hv : K.Rapid top c v) (hw : K.Rapid top d w) :
    K.Similar (r.send (v + w)) (r.send v + r.send w)
  smul {z : ℋ ℂ} (hz : K.Modt z) {v : ℋ Profile} {c : ℝ}
      (hv : K.Rapid top c v) :
    K.Similar (r.send (z • v)) (z • r.send v)
  plots {k : PlotKind} {v : ℋ (ℝ → Profile)} {c : ℝ}
      (hv : ∀ t : ℋ ℝ, K.PlotDom k t → K.Rapid top c (v t))
      (hp : K.Plots k v) :
    K.Plots k (fun t => r.send (v t))

/-- Reset law on good paths. Also single screened beats transporting a
signal with unit token payloads (signal at any one of the three slots). -/
class ResetOK : Prop where
  reset {r : ℋ Reset} : Reset.Good r → ResetLaw r
  tip {g : ℋ Beat} (j : Fin 3) (hg : Beat.Good g (some j) true)
      {v : ℋ Profile} (hv : Tip (g.input j) v) :
    Tip g.output (g.run 0 0 g.unitPay j v)
  tight {g : ℋ Beat} (j : Fin 3) (hg : Beat.Good g (some j) true)
      {v : ℋ Profile} {c : ℝ} (hv : Tight (g.input j) 0 c v) :
    Tight g.output 0 c (g.run 0 0 g.unitPay j v)

/-- Detector source: zero in powers under subcritical LF;
on tiny LF its readout matches the sensor with high accuracy. -/
structure DetectorLaw (P : ℋ Probe) (side : ℋ Bool) : Prop where
  payload : Beat.Allowed ((detReset P side).beat 0) none (detPay P)
  pay (n : ℕ) (_ : 1 ≤ n ∧ n < 4) :
    Beat.Allowed ((detReset P side).beat n) (some 2) ((detReset P side).pay n)
  ratio : K.Mag (1-qbar) (detRatio P side)
  activation {f : ℋ LF} {y : ℝ} (hy : y < qbar) (hf : LFGood y 1.008 f)
      (i : ℋ ℤ) :
    K.Vanish (detSource f i P side)
  tiny {f : ℋ LF} {t : ℝ} (ht : b ≤ t) (hf : LFGood (4*q) t f)
      (h : Ev (∀ x, (f x).2 = 0)) (i : ℋ ℤ) :
    K.Rapid top (t - 500) (detSource f i P side) ∧
    K.Bd (-t - 0.3*b)
      ((detReset P side).read (detSource f i P side) -
       K.val ^ (-(qbar*s)) • (detRatio P side * sensor i P side (fun x => (f x).1)))

class DetectorOK : Prop where
  law (P : ℋ Probe) (b : ℋ Bool) : DetectorLaw P b

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
