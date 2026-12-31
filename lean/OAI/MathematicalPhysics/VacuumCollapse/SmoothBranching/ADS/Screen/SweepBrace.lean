module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.CollarBase

/-!
# Local fit correction, loads and costs

ADS qscreen. In inner units we work with compactly supported corrections
to the field that adjust induced metric discrepancy. The resulting field
then fits the screen. It is convenient to keep this correction and the
message (work load) together, and to have the linearization.

Here are the rules for these operations, and for costs including estimates
on short time intervals. We also give the short-time costs for the two
charges.

With the width framework these rules can be used both in the nonlinear
low-band iteration and in the high-band linear construction of qpre.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc AxK

namespace Kin
open Kiosk

variable [Zoom]

def wing (f : K → KS2 → KMat 4 4) : Inn := fun x =>
  K.smoothTransition (7 - 2 * srad x) • f (x 0) (KSph.toSph (ksp x))

def brace (p : Pilot) (c : Pair) : Pair :=
  (-wing (fun T => gap p c.1 (c.2 T) T), fun T => msg p c.1 (c.2 T) T)

def dBrace (p : Pilot) (c h : Pair) : Pair :=
  (-wing (fun T n => cut n (h.1 (face T n)) - dpin p (c.2 T) (h.2 T) n),
    fun T => dmsg p c.1 h.1 (c.2 T) (h.2 T) T)

def restPair (p : Pilot) : Pair := (p.g, fun _ => stand)

structure Reliable (p : Pilot) (P : K) (c : Pair) : Prop where
  wide : Wide P p.width c
  cost : Cost 0 c
  close : ∀ x ∈ cabin, High 0 (c.1 x - p.g x)

abbrev braceFee (p : Pilot) : ℝ := 100 * p.width

/-- Cost through one time window in the cabin. -/
structure Short (T : K) (v : ℝ) (h : Pair) : Prop where
  bulk : ∀ x ∈ cabin, Price 0 (x 0 - T) → Price v (h.1 x)
  screen (u) : Price 0 (u - T) → ∀ n, Price v (readK h.2 (u, n))

lemma Short.of_cost {v : ℝ} {h : Pair} (hc : Cost v h) (T : K) :
    Short T v h :=
  ⟨fun _ hx _ => hc.bulk _ hx, fun _ _ _ => hc.screen _⟩

lemma Short.cost {v : ℝ} {h : Pair} (hh : ∀ T, Short T v h) :
    Cost v h :=
  ⟨fun x hx => (hh (x 0)).bulk x hx (sub_self (x 0) ▸ Price.zero),
    fun p => (hh p.1).screen _ (sub_self p.1 ▸ Price.zero) p.2⟩

structure BraceAt (p : Pilot) (P : K) (c : Pair) : Prop where
  wide : Wide P p.width (brace p c)
  even : EvenPair c → EvenPair (brace p c)
  yaw {b} : 0 ≤ b → Yaw b c → Yaw b (brace p c)
  scan {T b} : Scan T b c → Scan T b (brace p c)

  cost : Cost (-braceFee p) (brace p c)
  congr {d} : Reliable p P d → Same c d → Same (brace p c) (brace p d)

  lip {d T v} : Reliable p P d → Short T v (c - d) →
    Short T (v - braceFee p) (brace p c - brace p d)
  quad {d T v} : Reliable p P d → 0 ≤ v → Short T v (d - c) →
    Short T (2 * v - braceFee p) (brace p d - brace p c - dBrace p c (d - c))

structure DBraceAt (p : Pilot) (P : K) (c h : Pair) : Prop where
  wide : Wide P p.width (dBrace p c h)
  even : EvenPair c → EvenPair h → EvenPair (dBrace p c h)
  yaw {b} : 0 ≤ b → Yaw b c → Yaw b h → Yaw b (dBrace p c h)
  scan {T b} : Scan T b c → Scan T b h → Scan T b (dBrace p c h)
  hollow {q} : (∀ T, q T ≤ p.width) → (∀ T, Scan T (q T) c) →
    HollowPair P q h → HollowPair P q (dBrace p c h)

  lifts_charge : Lifts (timeCharge c h) ∧ Lifts (axisCharge c h)
  per_charge : PerK P (timeCharge c h) ∧ PerK P (axisCharge c h)
  scan_charge {T b} : Scan T b c → Scan T b h →
    Hol (timeCharge c h) (disc b T) ∧ Hol (axisCharge c h) (disc b T)
  hollow_charge {q} : (∀ T, q T ≤ p.width) → (∀ T, Scan T (q T) c) →
    HollowPair P q h → Hollow P q (timeCharge c h) ∧ Hollow P q (axisCharge c h)

  cost {T v} : Short T v h →
    Short T (v - braceFee p) (dBrace p c h) ∧
    Price (v - braceFee p) (timeCharge c h T) ∧
    Price (v - braceFee p) (axisCharge c h T)

  lip {d k T v G} :
    Reliable p P d → Wide P p.width k → 0 ≤ G →
    Short T G (c - d) → Short T v h → Short T (v + G) (h - k) →
      Short T (v + G - braceFee p) (dBrace p c h - dBrace p d k) ∧
      Price (v + G - braceFee p) (timeCharge c h T - timeCharge d k T) ∧
      Price (v + G - braceFee p) (axisCharge c h T - axisCharge d k T)

  congr {d k} : Reliable p P d → Wide P p.width k → Same c d → Same h k →
    Same (dBrace p c h) (dBrace p d k)
  add {k} : Wide P p.width k → dBrace p c (h + k) = dBrace p c h + dBrace p c k
  smul (z : K) : dBrace p c (z • h) = z • dBrace p c h

structure BraceOps (p : Pilot) (P : K) : Prop where
  rest : Reliable p P (restPair p)
  zero : brace p (restPair p) = 0

  fits (c) : Fits p (c.1 + (brace p c).1, c.2)
  dfits (c h) : dFits p c (h.1 + (dBrace p c h).1, h.2)

  base {c} : Reliable p P c → BraceAt p P c
  lin {c h} : Reliable p P c → Wide P p.width h → DBraceAt p P c h

end Kin

open Kin Kiosk

class BraceTheory : Prop where
  ops [Zoom] {p : Pilot} {P : K} :
    p.Shape → 0 < P → BraceOps p P

  wing_face [Zoom] (f T n) : wing f (face T n) = f T n
  wing_short [Zoom] (f) : ShortF (7 / 2) (wing f)

  wide_station [Zoom] {w : ℝ} {g : Inn} {a : Knob} (P : K) :
    0 ≤ w → RegAF w g → (∀ x ∈ extAF w, StationaryAt g x) →
    (∀ x ∈ extAF w, (g x).IsSymm) →
    RegularZ w a.1 Set.univ →
      Wide P w (g, fun _ => a)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen
