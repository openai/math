module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIOrder
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Menu
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.LowTame

/-!
# Sideband interactions

For the stability analysis of the primary (ADS hstable). Here we set out the
specific AF estimates for winding changes and frequency differences.

The four slots of an AF interaction are axial packets; their frequencies `x` are
`ℓ²` times the angular frequencies. Each `Pair` contracts two slots, with the
same ruling and helicity. We frequently look at the coefficient of a transfer:
in one pair the first frequency bumps up by `ℓ² k`, in the other it's the
second frequency. It is important that the coefficient includes a specific
*reassignment* of same-ruling, opposite-helicity terms; see `score`.

Key points of the estimates in `Sideband.Law`:

* gains for charges (terms not fitting the pairing);
* a leading rule for modes of price zero, including zero transfer; and a cusp
  rule in a special case;
* decay strong enough to exploit the large-`k` tail (including an inverse-`k`
  bound even on the haze budget);
* stability of estimates through frequency differences, taken at fixed slot
  profile.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Pack
open scoped ComplexConjugate

namespace Sideband

variable [Zoom]

/-! ## Entries -/

/-- Increment in rescaled angular frequency. -/
def bump (ℓ k : K) : K := ℓ^2 * k

@[ext (iff := false)] structure Key where
  L : Line
  hel : Fin 2

namespace Key
variable (a : Key)

def f (x : K) : K := x / a.L.β

def bowl (x : K) : Bowl := ⟨a.L.τ, a.L.β, fun _ => a.f x⟩

def width (x : K) : K := (a.bowl x).width 0

def env (u : Y → KC) (x : K) : Y → KC :=
  qDil ((a.bowl x).D 0)⁻¹ u

/-- Action-norm convention: the packet norm is `ℓ` times the profile norm.
We use `qDil` so frequencies can vary keeping the profile fixed. -/
def put (ℓ : K) (u : Y → KC) (x : K) : Rad :=
  a.L.packOne ℓ a.hel (fun _ => x) (fun _ => a.env u x)

end Key

@[ext (iff := false)] structure Pair where
  a : Key
  u : Y → KC
  v : Y → KC

open Classical in
/-- Reassign the ket-reversed term if the ruling is the same but helicities differ.
This pairs even helicity-flip interactions (which can be small but still non-negligible)
on same-helicity dyads, useful because we want to see exact cancellations
even when the two helicities are varied with opposite phases. -/
def booked (a b : Key) (x y w z : Rad) : KC :=
  afO 0 x y w z +
  if a.L = b.L ∧ a.hel ≠ b.hel then afO 0 y x w z else 0

/-- Interaction of two pairs with transfer `k`. -/
def score (ℓ k : K) (p q : Pair) (x y : K) : KC :=
  booked p.a q.a
    (p.a.put ℓ p.u (x + bump ℓ k)) (q.a.put ℓ q.u y)
    (p.a.put ℓ p.v x) (q.a.put ℓ q.v (y + bump ℓ k))

/-- Trap contribution, in oscillator coordinates of widths `p.a.width`, `q.a.width`.
Relevant for opposite rulings of one membrane. -/
def tide (k : K) (p q : Pair) (x y : K) : KC :=
  ∫ᶻ t, (1 - K.cos t) •
    (KC.phase (k*t) * kip2 p.v
      (logTrap (p.a.width x) (q.a.width y) (p.a.L.σ * t/2) q.u q.v p.u)) ∂circleZ

/-- Transfer coefficient of the classical delay. Independent of the two frequencies. -/
def delay (ℓ k : K) (a b : Key) : KC :=
  flatDelay ℓ (a.bowl 0) (b.bowl 0) (fun t => KC.phase (-(k*t))) 0

open Classical in
/-- Leading rule (low `k`), i.e. `flatEntry` with a single harmonic. -/
def lead (ℓ k : K) (p q : Pair) (x y : K) : KC :=
  (p.a.f x * q.a.f y) •
    (delay ℓ k p.a q.a * kip2 p.v p.u * kip2 q.v q.u -
      if (p.a.bowl 0).Opp (q.a.bowl 0) then tide k p q x y else 0)

def Pair.dens (p : Pair) (x t B : K) : Y → KC :=
  qDens (p.a.L.β * K.cos t - B/2) (- K.sin t / p.a.f x)
    (p.a.env p.u x) (p.a.env p.v x)

/-- Correction from a simple crossing; for pairs with small or zero mass. -/
def cusp (ℓ k : K) (p q : Pair) (x y : K) : KC :=
  let r := (p.a.bowl 0).root (q.a.bowl 0)
  let B := (p.a.bowl 0).span (q.a.bowl 0)
  (-(ℓ/B) * (p.a.f x * q.a.f y) * (1 - K.cos r)) •
    (KC.phase (k*r) * ∫ᶻ z, ∫ᶻ w,
      |z 1 + w 1| • (p.dens x (r/2) B z * q.dens y (-(r/2)) B w))

/-! ## Applicability -/

structure Key.Ok (a : Key) (ℓ x : K) : Prop where
  frm : a.L.frm = 1
  time : a.L.τ ≲ₖ[haze] 1
  radius : a.L.β ≐ₖ[haze] 1
  pos : 0 < a.f x
  freq : a.f x ≐ₖ[haze] 1
  wind : IntK (x / ℓ^2)

structure Fit (u : Y → KC) : Prop where
  band : Band 0 u
  price : Price 0 u

/-- Rulings are the same, opposite, or separated in time. -/
def Spaced (a b : Key) : Prop :=
  a.L = b.L ∨ (a.L.τ = b.L.τ ∧ a.L.β = -b.L.β) ∨ 1 ≲ₖ[haze] a.L.τ - b.L.τ

structure Good (ℓ : K) (p q : Pair) (x y : K) : Prop where
  left : p.a.Ok ℓ x
  right : q.a.Ok ℓ y
  spaced : Spaced p.a q.a
  pu : Fit p.u
  pv : Fit p.v
  qu : Fit q.u
  qv : Fit q.v

/-- At the base of a frequency change, we use equal frequencies if
on the same ruling. -/
def Shared (p q : Pair) (x y : K) : Prop := p.a.L = q.a.L → x = y

def Pair.Tame (p : Pair) : Prop := LowTame p.u ∧ LowTame p.v

/-! ## Frequency differences -/

def slope (t : K) (F : K → KC) (x : K) : KC :=
  t⁻¹ • (F x - F (x-t))

/-- A value on the two-stage stencil, or a difference quotient. -/
inductive Mark
  | front
  | back
  | rise
  deriving DecidableEq

def Mark.act (m : Mark) (t : K) (F : K → KC) (x : K) : KC :=
  match m with
  | .front => F x
  | .back => F (x-t)
  | .rise => slope t F x

def mark (m n : Mark) (t : K) (F : K → K → KC) (x y : K) : KC :=
  m.act t (fun u => n.act t (F u) y) x

/-! ## The estimates -/

def Range (r : ℝ) (k : K) : Prop := IntK k ∧ Price (-(1.95 * r)) k

/-- Price on a stencil through second differences. -/
structure Second (r : ℝ) (t : K) (F : K → KC) (x : K) : Prop where
  center : Price r (F x)
  first : Price r (slope t F x)
  second : Price r (slope t (slope t F) (x+t))

/-- For each primary quartet of slot keys, an order is a mismatch if
the helicities don't pair (up to reassignment on the same ruling). -/
def Mismatch (a b c d : Key) : Prop :=
  a.L = c.L ∧ b.L = d.L ∧ (a ≠ c ∨ b ≠ d) ∧ (a ≠ d ∨ b ≠ c)

/-- Higher-frequency estimates with a gain even on the mixed differences. -/
structure Gain (r ζ : ℝ) (k : K) (m n : Mark) (p q : Pair) (z : KC) : Prop where
  tiny : High 0 z
  sharp : p.a.L ≠ q.a.L → p.Tame → q.Tame →
    (m ≠ .rise ∨ n ≠ .rise) → z.abs ≲ₖ[haze] k⁻¹
  plain : p.a.L = q.a.L → m ≠ .rise → n ≠ .rise → High (min (2*ζ) (4*r - 2*ζ)) z
  mixed : p.a.L = q.a.L → (m = .rise ↔ n ≠ .rise) → High ζ z

structure Law (r : ℝ) (ℓ : K) : Prop where
  /-- Bad charge terms are negligible even compared with the inverse square
  of a frequency step. -/
  mismatch {a b c d : Key} {u v w z : Y → KC} {i j x y : K}
      (ha : a.Ok ℓ i) (hb : b.Ok ℓ j) (hc : c.Ok ℓ x) (hd : d.Ok ℓ y)
      (gap : Spaced a b) (hg : Mismatch a b c d)
      (hu : Fit u) (hv : Fit v) (hw : Fit w) (hz : Fit z) :
    Price (6*r) (afO 0 (a.put ℓ u i) (b.put ℓ v j) (c.put ℓ w x) (d.put ℓ z y))
  /-- For zero transfer use the leading rule also through two steps in one slot. -/
  direct {p q : Pair} {x y k : K}
      (hg : Good ℓ p q x y) (hs : Shared p q x y) (hk : Range r k) :
    Second r (bump ℓ k) (fun u => score ℓ 0 p q u y - lead ℓ 0 p q u y) x
  /-- At low frequency use the leading rule through a difference in each slot. -/
  low {p q : Pair} {x y k : K}
      (hg : Good ℓ p q x y) (hs : Shared p q x y)
      (hk : IntK k) (hp : Price 0 k) (m n : Mark) :
    Price r (mark m n (bump ℓ k) (score ℓ k p q - lead ℓ k p q) x y)
  /-- At high frequency use only decay (no leading rule). -/
  high {p q : Pair} {x y k : K} {ζ : ℝ}
      (hg : Good ℓ p q x y) (hs : Shared p q x y)
      (hk : Range r k) (hz : 0 < ζ) (hp : ExactPrice (-ζ) k) (m n : Mark) :
    Gain r ζ k m n p q (mark m n (bump ℓ k) (score ℓ k p q) x y)
  /-- The more precise low-mode rule, at a simple crossing. -/
  corner {p q : Pair} {x y k : K}
      (hg : Good ℓ p q x y) (ht : 1 ≲ₖ[haze] p.a.L.τ - q.a.L.τ)
      (hk : IntK k) (hp : Price 0 k)
      (hy : Price r (kip2 p.v p.u)) (hz : Price r (kip2 q.v q.u)) :
    Price (3*r/2) (score ℓ k p q x y - cusp ℓ k p q x y)

end Sideband

class SidebandTheory : Prop where
  law [Zoom] {r : ℝ} {ℓ : K} (hl : 0.9 ≤ r) (hu : r ≤ 1.1)
      (he : 0 < ℓ) (hp : ExactPrice r ℓ) :
    Sideband.Law r ℓ

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
