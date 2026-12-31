module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Schedule
public import OAI.Analysis.AsymptoticField.Integer


open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Harmonic.SolidHarmonic
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.TwoRegionControl

open Analysis.AsymptoticField
open scoped FastCol

variable [Scale] [p : Params]

/-! ## Two-site commands -/

section

open Program
open scoped FastVJet

abbrev mainRadius := cpowN (0.75 * Ex.Rc)

abbrev Coef (d : ℕ) := Col (VJet d)

open VJet (ccut cscale ceval)

/-- Velocity given by a slot command, in side coordinates. -/
def sideVel {d : ℕ} (v : Coef d) (x : AsymptoticVector3) : AsymptoticVector3 :=
  rSide⁻¹ • VJet.ceval v (Rc⁻¹ • ofSide x)

variable [Capacity]

/-- Interpolate from main (slot coords) and side (side coords) low-degree
jets to a high-degree jet normalized on radius `Rc`. -/
structure Interp where
  blend : (Coef 2 × Coef 2) →L[𝓡] Coef degree
  cost : ‖blend‖ ≤ Real.exp (p.S 179)
  /-- Residual on the main pulse, as a coefficient estimate on the smaller radius. -/
  main (pulses) :
    ‖VJet.cscale (mainRadius / Rc) (blend pulses) -
      VJet.ccut degree (VJet.cscale mainRadius pulses.1)‖ ≤
      Real.exp (-p.B 1035) * ‖pulses‖
  /-- Residual on the side pulse. -/
  leak (r : 𝓡) : (Coef 2 × Coef 2) →L[𝓡] Coef degree
  leak_cost {r : 𝓡} (hr : ‖r‖ ≤ wi 0.005) : ‖leak r‖ ≤ Real.exp (-p.S 181)
  side (r pulses x) :
    sideVel (blend pulses) (r • x) =
      VJet.ceval pulses.2 (r • x) + VJet.ceval (leak r pulses) x

namespace Interp

def pulse (i : Interp) (m c : Wave 2) : Wave degree := fun t => i.blend (m t, c t)

def velocity (i : Interp) (m c : Wave 2) (b : 𝓡 → AsymptoticVector3 → AsymptoticVector3)
    (t : 𝓡) (x : AsymptoticVector3) : AsymptoticVector3 :=
  sideVel (i.pulse m c t) x + b t x

end Interp

end

/-! ## Sweep geometry -/

namespace Shear

open Set
open scoped Matrix Matrix.Norms.Elementwise

/-- Labels at the start, to include the aperture. -/
def tube : Set AsymptoticVector3 := {x | ‖x‖ ≤ wi 0.25 ∧ ‖ω * x 2‖ ≤ wi 0.25}

abbrev window := Icc tTurn tDepart
abbrev scan := Icc (tTurn + ω⁻¹) (tReset - ω⁻¹)

lemma scan_lo {t} (ht : t ∈ scan) : tTurn ≤ t :=
  (le_add_of_nonneg_right (inv_pos.mpr (cpowN_pos _)).le).trans ht.1

lemma scan_hi {t} (ht : t ∈ scan) : t ≤ tReset :=
  ht.2.trans (sub_le_self _ (inv_pos.mpr (cpowN_pos _)).le)

lemma scan_sub : scan ⊆ window :=
  fun _ ht => ⟨scan_lo ht, (scan_hi ht).trans reset_lt_depart.le⟩

/-- Optional detuning (affects angle too). -/
structure Pilot (g : 𝓡 → 𝓡) : Prop where
  reg : Regular g
  jet (t) : JetBound {v | ‖v‖ ≤ 1} g t 1

def base (t : 𝓡) : 𝓡 := ω * (t - tTurn)

/-- Shear parameter on `scan`. -/
def sweep (g : 𝓡 → 𝓡) (t : 𝓡) : 𝓡 :=
  base t + ω⁻¹ ^ 5 * g t

def skew (s : 𝓡) : AsymptoticMatrix3 := !![1, 0, s; 0, 1, 0; 0, 0, 1]

def rot (θ : 𝓡) : AsymptoticMatrix3 :=
  !![ccos θ, 0, -csin θ; 0, 1, 0; csin θ, 0, ccos θ]

/-- Designed motion on `scan`. -/
def basis (g : 𝓡 → 𝓡) (t : 𝓡) : AsymptoticMatrix3 :=
  rot (sweep g t / 2) * skew (sweep g t)

/-- Designed velocity on `scan`. -/
def drive (g : 𝓡 → 𝓡) (t : 𝓡) : AsymptoticMatrix3 :=
  let r := rot (sweep g t / 2)
  r * ((dirDerivWithin univ (1 : 𝓡) (sweep g) t / 2) • !![0, 0, 1; 0, 0, 0; 1, 0, 0]) * rᵀ

/-- Gap needed between two test times. -/
def gap (u t : 𝓡) : Prop := Real.exp (-0.9 * p.S 195) ≤ ‖t - u‖

/-- Aperture motion. -/
structure Shape (g : 𝓡 → 𝓡) (F : 𝓡 → AsymptoticVector3 → AsymptoticVector3) : Prop where
  ni : NearlyInternalOn (Function.uncurry F) (window ×ˢ tube)
  reg (t) (ht : t ∈ window) : RegularOn (F t) tube
  start : EqOn (F tTurn) id tube
  finish : EqOn (F tDepart) id tube
  vol (t) (ht : t ∈ window) (x) (hx : x ∈ tube) : (jacobianWithin univ (F t) x).det = 1
  jet (t) (ht : t ∈ window) (x) (hx : x ∈ tube) :
    JetBound {v | ‖v‖ ≤ (e 195)⁻¹ ^ 2} (F t) x (wi 0.2)
  bilip (t) (ht : t ∈ window) {x y} (hx : x ∈ tube) (hy : y ∈ tube) :
    ‖F t x - F t y‖ ≤ (e 195) ^ 3 * ‖x - y‖ ∧ ‖x - y‖ ≤ (e 195) ^ 3 * ‖F t x - F t y‖

  /-- Any unit vector with normal component 1 tests full size, even in reset. -/
  broad (t) (ht : t ∈ window) (x) (hx : x ∈ tube) (v : AsymptoticVector3)
      (hv : ‖v‖ ≤ 1) (hn : v 2 = 1) :
    ‖jacobianWithin univ (F t) x *ᵥ v‖ = ‖jacobianWithin univ (F t) x‖
  /-- Angular avoidance, probing at time `t` with direction designed for time `u`. -/
  avoid (t) (ht : t ∈ window) (u : 𝓡) (hl : gap u tTurn) (hr : gap u tReset)
      (h : gap u t) (x) (hx : x ∈ tube) :
    ‖jacobianWithin univ (F t) x *ᵥ asymptoticUnitVec 1‖ ≤ Real.exp (-0.1 * p.S 195) *
      ‖jacobianWithin univ (F t) x *ᵥ ![-base u, 0, 1]‖

  close (t) (ht : t ∈ scan) (x) (hx : x ∈ tube) :
    JetBound {v | ‖v‖ ≤ (e 195)⁻¹ ^ 2} (fun y => F t y - basis g t *ᵥ y) x (e 190)⁻¹

end Shear

end HarmonicTransfer.TwoRegionControl

end

end OAI.MathematicalPhysics.NavierStokes
