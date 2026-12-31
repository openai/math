module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APIBlend

/-!
# Fluence on compact generators

For the reflecting formation argument: the reference cap, the probe
and stability of the fluence. Cf. ADS (probe, esp. ap5–6).

`fluor` is the direction-wise integral of squared news, evaluated
right in the compact calibration. The argument R is a deep cutoff.
Our unit of news here is 2P, as for the squared density measured at
the exit slab. In particular, only use this for quiet (tip) models.

Two estimates:

* `FluorAPI`: Under additional L² control of a rough blend's
  unsplit connection on would-be generators, its fluence is close
  to that of a smooth probe. Uses a div-curl estimate; no positivity
  issue with the waves in rough blends.
* `SignalAPI`: Reads the *odd* fluence of the smooth probe, in a
  parity/signal experiment. If the compact fields carry an antipodally
  asymmetric packet where baseline news is zero, and are nearly mirror-even
  elsewhere, this odd fluence is governed by the square of the beat
  (a curvature primitive) on the packet. This includes controlling the
  contribution all the way to the tip: in particular it does not demand
  matching Bondi times of almost antipodal tails!

These are abstracted early in the construction: pure ingredients,
without the splicing or propagation required for use at the physical
launch.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix

open Filter Set Cartan Ultra
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

def fluxSq (P : Mat 3 3) : ℝ := ∑ i, ∑ j, (P i j)^2

/-- Read fluence on a tick interval. F is the half-news. Use unit
angular input in `F`, i.e. `F(t)` already evaluated at that angle. -/
def fluence (F : ℝ → Mat 3 3) (c d : ℝ) : ℝ :=
  ∫ t in c..d, 4 * fluxSq (F t) / t ^ 2

/-- Total compact fluence to a deep cutoff. θ should be a unit vector. -/
def fluor (l : Sleeve) (f : Rig) (R : ℝ) (θ : V 3) : ℝ :=
  fluence (fun s => (f.cal l).P f (tx s θ)) R⁻¹ 1

/-- The friendly blend for comparison. -/
structure Clear (m : Model) (ρ : ℝ) (z : Depth) (g : Hy Rig) : Prop where
  quiet : m.quiet = true
  blend : Blend m ∞ ρ z g
  firm : Firm m ∞ ρ g

/-- A budget: losses subpower in h⁻¹; strict smallness wrt this
budget means a gain of some positive power of h. -/
def Depth.haze (z : Depth) := Budget.subpow 0 z.h⁻¹

/-- RMS connection agreement on full tracks near calibration
generators, and some jet agreement at the rim.

Use in addition to blend hypotheses; `σ` here will be the room
parameter of the rough blend f. -/
structure Resemble (m : Model) (σ : ℝ) (z : Depth) (g f : Hy Rig) : Prop where
  rim_A (p : Hy (V 4)) (rim : Ev (p ∈ m.Rim)) :
    jnorm 1 (fun q => f.A q - g.A q) p ≺[z.haze] 1
  rim_I (p : Hy (V 4)) (rim : Ev (p ∈ m.Rim)) :
    jnorm 2 (fun q => f.I q - g.I q) p ≺[z.haze] 1
  along (x : V 3) (p : Hy (ℝ → V 4)) (tracks : Shadow m σ (tx 0 x) p) :
    (∫ t in (0 : ℝ)..1, ‖f.A (p t) - g.A (p t)‖^2) ≺[z.haze] 1

class FluorAPI : Prop where
  /-- Bounded on smooth probes. -/
  bounded {m ρ z} {g : Hy Rig} : Clear m ρ z g →
    ∀ θ : Hy (V 3), Ev (rad θ = 1) → fluor m.sl g z.R θ ≲ 1

  /-- On the rough blend, fluence differs pointwise only by
  some positive power of h. -/
  resemble {m ρ σ z} {g f : Hy Rig} : Clear m ρ z g → Blend m ∞ σ z f →
    Resemble m σ z g f →
    ∀ θ : Hy (V 3), Ev (rad θ = 1) →
      fluor m.sl f z.R θ - fluor m.sl g z.R θ ≺[z.haze] 1

/-! ## Odd fluence signature

Here the comparison is between the smooth blend g and the
baseline (the model).

Packet ticks [c,d]. The beat is evaluated at baseline positions,
using only the baseline calibration and the change of the Cartan
curvature.

`a` is the upper size allowed in pointwise curvature/connection
comparisons. `ζ` the connection primitive tolerance during packet,
`b` the beat size bound; `a² ≲ ζ ≲ b ≲ a`. We think of a packet
with rapid oscillations (but much smaller amplitude than the
carrier length); thus b can be much smaller than a, ζ in turn much
smaller than b.
-/

namespace Signal

/-- Tractor curvature slots. -/
abbrev Curvy := Fin 4 → Fin 4 → Mat 6 6

/-- Curvature reading on a calibrated generator. `c` should
have unit spatial part. -/
def read (a : Lace) (f : Rig) (c : V 4) (F : Curvy) : Mat 3 3 :=
  Matrix.of fun i j =>
    c 0 / a.lam c *
      ((∑ k, ∑ l, (pd 0 a.pos c k * pd i.succ a.pos c l) • F k l)
        *ᵥ a.E f c j) 1

/-- The beat is a baseline reading of the curvature difference,
integrated from the start of the packet. -/
def beat (m : Model) (g : Rig) (d : ℝ) (θ : V 3) (t : ℝ) : Mat 3 3 :=
  ∫ s in d..t,
    read m.line m.f (tx s θ)
      (Cartan.F g.A (m.line.pos (tx s θ)) - Cartan.F m.f.A (m.line.pos (tx s θ)))

/-- Packing the point fields needed in the estimates below. -/
def hear (g : Rig) (p : V 4) : Fiber × Curvy := (g.A p, Cartan.F g.A p)

def sign4 (i : Fin 4) : ℝ := if i = 0 then 1 else -1
def sign6 (i : Fin 6) : ℝ := if i.val < 3 then 1 else -1

def mirror4 (p : V 4) : V 4 := fun i => sign4 i * p i
def mirror6 (w : V 6) : V 6 := fun i => sign6 i * w i
def mirrorB (b : Mat 6 6) : Mat 6 6 :=
  Matrix.of fun i j => (sign6 i * sign6 j) * b i j
def mirrorA (a : Fiber) : Fiber := fun i => sign4 i • mirrorB (a i)
def mirrorF (F : Curvy) : Curvy := fun i j => (sign4 i * sign4 j) • mirrorB (F i j)

/-- Defect from mirror parity, indexed by either of the two points. -/
def asym (g : Rig) (p : V 4) : Fiber × Curvy :=
  (mirrorA (g.A p), mirrorF (Cartan.F g.A p)) - hear g (mirror4 p)

/-- Exact agreement and parity at the rim itself. -/
structure Matched (m : Model) (g : Rig) : Prop where
  factor (x : V 3) (hne : x ≠ 0) :
    m.sl.factor (m.sl.rim (-x)) = m.sl.factor (m.sl.rim x)
  agrees (p : V 4) (rim : p ∈ m.Rim) :
    g.A p = m.f.A p ∧ g.I p = m.f.I p
  parity (p : V 4) (rim : p ∈ m.Rim) :
    mirrorA (g.A p) = g.A (mirror4 p) ∧ mirror6 (g.I p) = g.I (mirror4 p)

/-- On pre-packet and packet ticks of one generator θ.

Field difference tiny before the packet; field difference small and
connection primitive error controlled during the packet. -/
structure Packet (m : Model) (g : Hy Rig) (c d : ℝ) (a ζ b : Hy ℝ)
    (θ : Hy (V 3)) : Prop where
  pre (s : Hy ℝ) (hs : Ev (s ∈ Icc d 1)) :
    ‖hear g (m.line.pos (tx s θ)) - hear m.f (m.line.pos (tx s θ))‖ ≲ a^3
  size (s : Hy ℝ) (hs : Ev (s ∈ Icc c d)) :
    ‖hear g (m.line.pos (tx s θ)) - hear m.f (m.line.pos (tx s θ))‖ ≲ a
  prim (s : Hy ℝ) (hs : Ev (s ∈ Icc c d)) :
    ‖∫ t in d..s, (g.A (m.line.pos (tx t θ)) - m.f.A (m.line.pos (tx t θ)))‖ ≲ ζ
  beats (s : Hy ℝ) (hs : Ev (s ∈ Icc c d)) : ‖beat m g d θ s‖ ≲ b

/-- Hypotheses for reading an odd signal.

The baseline should have zero news in the packet. In addition
to `Packet`, we ask that the blend's mirror defect be at most of
order a; and of order a³ away from the packet × belt. Here
the mirror estimates are in monads of points on the baseline
curve, including near its final endpoint (the tip).
-/
structure Sent (m : Model) (z : Depth) (g : Hy Rig) (c d : ℝ)
    (a ζ b : Hy ℝ) : Prop where
  cuts : 0 < c ∧ c < d ∧ d < 1
  positive : Ev (0 < a ∧ 0 < ζ ∧ 0 < b)
  small : a ≺ 1
  sizes : z.R⁻¹ ≲ a^3 ∧ a^2 ≲ ζ ∧ ζ ≲ b ∧ b ≲ a
  matched : Ev (Matched m g)
  quiet (θ : V 3) (unit : rad θ = 1) (s : ℝ) (hs : s ∈ Icc c d) :
    m.line.P m.f (tx s θ) = 0
  packet (θ : Hy (V 3)) (unit : Ev (rad θ = 1)) :
    Packet m g c d a ζ b θ
  parity (θ : Hy (V 3)) (unit : Ev (rad θ = 1))
      (s : Hy ℝ) (hs : Ev (s ∈ Icc 0 1))
      (p : Hy (V 4)) (hp : ‖p - m.line.pos (tx s θ)‖ ≺ 1) :
    ‖asym g p‖ ≲ a ∧
    (Ev (s ≤ c ∨ d ≤ s ∨ 1/2 ≤ |θ 2|) → ‖asym g p‖ ≲ a^3)

end Signal

class SignalAPI : Prop where
  /-- Up to O(a³+bζ), the odd fluence of a smooth probe
  comes entirely from integrating the squared beat over the packet. -/
  signal {m ρ z} {g : Hy Rig} {c d : ℝ} {a ζ b : Hy ℝ} :
    Clear m ρ z g → Signal.Sent m z g c d a ζ b →
    ∀ θ : Hy (V 3), Ev (rad θ = 1) →
      (fluor m.sl g z.R θ - fluor m.sl g z.R (-θ)) -
        (fluence (Signal.beat m g d θ) c d - fluence (Signal.beat m g d (-θ)) c d)
      ≲ a^3 + b*ζ

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit
