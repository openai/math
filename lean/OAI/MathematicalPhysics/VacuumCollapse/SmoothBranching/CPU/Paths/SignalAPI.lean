module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.PathsJourneyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPUCkMarker
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.PacketWaveAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPUCalClock

/-!
# Routing between stamps

Two consequences of the through-passage analysis of the wave kernel.

* `WireAPI`: restrictions and price estimates on individual packet pairs
  transmitting from a logic gate to a receiving gate (regardless of schedule).
  In particular we get write-envelope estimates (Ck9.1).
* `PairAPI`: given a scheduled connection, match the exact masked transfer,
  applied to a compact gate source, with a sum of contributions from
  individual routes. These are in the integral kernel format (Ci6). Multiply by the terminal cut to use in signal calculus.

Used to get the estimates and exact formulas on the routing maps of Ck.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Paths

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped Ultra.LocalTactic
open Ultra Param Cal Code
open Pass (Ink)
open Ribbons (mark)

variable [Built] [Device] [Schedule] [Annual] [Ink] [Ribbons] [Drum]

/-! ## Wire transmission estimates -/

/-- Longitudinal frequency matching a stamp at its wavelength. -/
def OnBand [Scale] (h : Hy ℝ) (f : Hy Face) (b : Hy Beam) : Prop :=
  ‖h • b.k - f.stamp.k‖ ≲[sub] hh ^ e

@[upar_def] def wireFee : Hy ℝ := giant 1179

/-- Sharp price with a bonus. -/
def WirePrice [Scale] (t : Hy Terminal) (size d : Hy ℝ) : Prop :=
  size ≲[sub] hh ^ (volts.target t - 4 * a - wireFee + d)

structure WireResult [Scale]
    (g : Hy Gate) (i : Hy ℤ) (g' : Hy Gate) (j : Hy ℤ) (k : Fin 4)
    (b b' : Hy Beam) (size : Hy ℝ) : Prop where
  cost : WirePrice ⟨g', k⟩ size 0

  enabled {y : Hy ℕ} : Ev (emit g i = some y) →
    Ev ((routes g i ⟨g', k⟩ j y).Nonempty)
  band {y : Hy ℕ} : Ev (emit g i = some y) →
    OnBand (cal.h (g.nextY y)) (outFace g i) b →
    OnBand (gateH g' j) (inFace g' j k) b'
  angle {y : Hy ℕ} : Ev (emit g i = some y) →
    dirErr b'.k (inFace g' j k).stamp.k ≲[sub] hh ^ (0.20 * σ0)

  env : Ev (g'.kind = .write) →
    ∀ {d : Hy ℝ}, EnvTag k ((inFace g' j k).phase b'.x) d →
    WirePrice ⟨g', k⟩ size d
  tail : Ev (g'.kind = .write) → k ≠ 0 →
    hh ^ (0.69 * δ) ≲[sub] |(inFace g' j k).phase b'.x| →
    WirePrice ⟨g', k⟩ size (0.01 * (S : ℝ))
  align : Ev (g'.kind = .write) →
    dirErr b'.k ((inFace g' j k).slope b'.x) ≲[sub] hh ^ (0.2 : ℝ) ∨
    WirePrice ⟨g', k⟩ size (0.01 * (S : ℝ))

class WireAPI [Ch.Green] : Prop where
  through [Scale] {n : Hy Fld} {l r : Hy ℝ} {b b' : Hy Beam} {u u' : Hy ℝ}
    {Y X : Hy CFld} {g g' : Hy Gate} {i j : Hy ℤ} {k : Fin 4} {v : Bool} :
    WPair n l r b b' u u' Y X → 1 ≲[powb] ‖pair X (Ch.w n l Y)‖ →
    Ev (0.995 ≤ u) → Ev (0.995 ≤ u') →
    StampOn .logic g i → Stamp g' j →
    Mic (0.67 * σ0) (mark g i) b.x →
    dirErr (b.polar v).k (outFace g i).stamp.k ≺[Budget.level YY] 1 →
    Mic (0.90 * σ0) (mark g' j) b'.x →
    dirErr b'.k (inFace g' j k).stamp.k ≺[Budget.level YY] 1 →
    v = true ∧ WireResult g i g' j k b b' ‖pair X (Ch.w n l Y)‖

/-! ## Matching an enabled transmission -/

def emitMask : Hy (Gate → ℤ → Beam → Prop) :=
  fun g i => catchFace (gateH g i) σ0 (outFace g i) 0.70

def receiveMask : Hy (Terminal → ℤ → Beam → Prop) :=
  fun t j => catchFace (gateH t.gate j) σ0 (inFace t.gate j t.slot) 1

@[upar_def] def sendSpot : Hy ℝ := 0.70 * σ0

variable [Filters] [GreenOps]

/-- A compact source taken at the emitting gate; the masked band must be clean. -/
def Primed [Scale] (g : Hy Gate) (i : Hy ℤ) (y : Hy ℕ) (F : Hy CFld) : Prop :=
  RouteSource sendSpot (mark g i) F ∧
  ∀ b : Hy Beam, Mic sendSpot (mark g i) b.x → Ev (emitMask g i b) →
    ∀ d : Hy ℝ, Std YY d → Narrow F b d →
      OnBand (cal.h (g.nextY y)) (outFace g i) b

@[mk_iff]
structure Matched [Scale] (n : Hy Fld)
    (g : Hy Gate) (i : Hy ℤ) (t : Hy Terminal) (j : Hy ℤ) (y : Hy ℕ)
    (F : Hy CFld) (J : Hy (Route → Journey)) : Prop where
  journey {p : Hy Route} : Ev (p ∈ routes g i t j y) → JourneyOK n i y p (J p)
  agrees {x : Hy (V 4)} : Mic σ0 (mark t.gate j) x →
    ‖(gateH t.gate j ^ (-volts.target t)) •
        scopeMask (receiveMask t j) (green n (scopeMask (emitMask g i) F)) x -
      ∑ p ∈ routes g i t j y, deliver (inFace t.gate j t.slot) ((J p).last p F) x‖ ≺[powb] 1

class PairAPI : Prop where
  match_gate [Scale] {n : Hy Fld} {g : Hy Gate} {i : Hy ℤ} {t : Hy Terminal}
      {j : Hy ℤ} {y : Hy ℕ} {F : Hy CFld} :
    ValidN n → StampOn .logic g i → Ev ((routes g i t j y).Nonempty) →
    Primed g i y F → ∃ J : Hy (Route → Journey), Matched n g i t j y F J

omit [Drum] in
@[local_rule] theorem local_matched :
    Local YY (fun x : Hy (ℝ × (Fld × Gate × ℤ) × (Terminal × ℤ × ℕ)
        × CFld × (Route → Journey)) =>
      letI : Scale := ⟨x.1⟩
      Matched x.2.1.1 x.2.1.2.1 x.2.1.2.2 x.2.2.1.1 x.2.2.1.2.1 x.2.2.1.2.2
        x.2.2.2.1 x.2.2.2.2) := by
  simp only [matched_iff]
  show_local

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Paths
