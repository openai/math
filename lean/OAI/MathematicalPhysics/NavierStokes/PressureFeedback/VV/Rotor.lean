module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.WindingPlacement.Readout


open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.PotentialTheory.BiotSavart
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.VV
open Analysis.AsymptoticField Set Cadence BufferedCylinder LaunchDepth WindingPlacement LaunchLabels
open LaunchLabels.Address MovingDomain
open scoped FastCol Matrix Matrix.Norms.Elementwise

/-! ## Runs

Sharp values expressed with depth `d` (e.g. velocity budget `P/d²`).
Working depth is `R₂ i` for a piece at `i`.
-/

variable [Scale] [a : Params]

inductive Run
| first
| second

namespace Run

def P : Run → ℝ
  | first => Real.exp (a.B 499.1)
  | second => Real.exp (a.B 799)

def bill : Run → ℝ
  | first => Real.exp (a.B 499.2)
  | second => Real.exp (a.B 799.1)

def maxRate : Run → ℝ
  | first => Real.exp (a.B 499.9)
  | second => Real.exp (0.979 * Cadence.delta)

def pays (r : Run) (H : ℝ) : Prop :=
  Real.exp (a.B 400) ≤ H ∧ H ≤ r.maxRate

variable [Act]

def start : Run → ℕ
  | first => nodeV
  | second => 0

def stop : Run → ℕ
  | first => Act.loom.passes
  | second => nodeV

def depth (r : Run) := R₂ r.start

def rates (r : Run) (H : ℝ) :=
  window H⁻¹ (r.bill * r.depth ^ 2)⁻¹

def gates (r : Run) := Icc r.start r.stop

end Run

/-! ## Relabeling

*Bias* is horizontal translation depending on z.
-/

def shift (T : 𝓡 → AsymptoticVector2) (p : AsymptoticVector3) : AsymptoticVector3 :=
  p + mk3 (T (p 2)) 0

structure Rotor where
  bias : 𝓡 → AsymptoticVector2
  send : AsymptoticVector3 → AsymptoticVector3

def Rotor.push (T : 𝓡 → AsymptoticVector2) : Rotor := ⟨T, shift T⟩

def Rotor.err (z : Rotor) (p : AsymptoticVector3) :
    AsymptoticVector2 := hor (z.send p - p) - z.bias (p 2)
def Rotor.hop (z : Rotor) (p : AsymptoticVector3) : 𝓡 := z.send p 2 - p 2

variable [Day] [Hall] [Act] [Address]

structure Bias (P d : ℝ) (T : 𝓡 → AsymptoticVector2) : Prop where
  reg : RegularOn T Address.axial
  zero {p : AsymptoticVector3} : p ∈ disk ∩ active → T (p 2) = 0
  jets {t} : t ∈ Address.axial →
    JetBound {v | ‖v‖ ≤ (P * d ^ 2)⁻¹} T t (P / Real.exp rNeck)
  slopes {t} : t ∈ Address.axial →
    ‖dirDerivWithin univ 1 T t‖ ≤ P * d

/-- A good rotor at depth d, peeling off a bias. Prices including H,
the horizontal rate for this tour:

* bias derivatives pay according to this depth;
* errors may pay according to the deepest depth for vertical derivatives;
  but for the first such derivative we can use this depth. -/
structure Bearing (r : Run) (d H : ℝ) (z : Rotor) : Prop where
  bias : Bias r.bill d z.bias
  place : Place disk z.send
  onto : BijOn z.send disk disk
  holds : EqOn z.send id (disk ∩ active)
  err {p} : p ∈ disk → JetBound (r.rates H) z.err p (r.bill / d ^ 2)
  hop {p} : p ∈ disk → JetBound (r.rates H) z.hop p (r.bill / d ^ 4)
  err_z {p} : p ∈ disk → ‖dirDerivWithin univ (asymptoticUnitVec 2) z.err p‖ ≤ r.bill
  hop_z {p} : p ∈ disk → ‖dirDerivWithin univ (asymptoticUnitVec 2) z.hop p‖ ≤ r.bill / d ^ 2
  movement {p} : p ∈ disk → ‖z.send p - p‖ < Real.exp (-a.B 799.9)

/-! ## Local pieces

Local pose: `Y β (t,p)`. Matched means that it agrees on collisions
throughout the collar, and with unchanged label on receptive slices.
-/

variable [Encore] [LaunchDepth.Cabinet]

abbrev Pose (B : Type) := B → 𝓡 × AsymptoticVector3 → AsymptoticVector3

def gateOverlap (i : ℕ) : Set 𝓡 := {t | ‖t - t2.gate (i + 1)‖ < Cadence.collar}

structure Matched {B} (i : ℕ) (Y Y' : Pose B) : Prop where
  collision (β) {p p' : AsymptoticVector3} :
    p ∈ disk → p' ∈ disk →
    Y β (t2.gate (i + 1), p) = Y' β (t2.gate (i + 1), p') →
    ∀ t ∈ gateOverlap i, Y β (t, p) = Y' β (t, p')
  room (β) {p : AsymptoticVector3} : p ∈ disk → Receptive (i + 1) (p 2) →
    Y β (t2.gate (i + 1), p) = Y' β (t2.gate (i + 1), p)

/-- CJet claim for the flow and its inverse, at each time.
No sharp z result needed here. -/
def Slides (d H P : ℝ) (q : AsymptoticVector3 → AsymptoticVector3) : Prop :=
  ∀ p ∈ disk,
    JetBound (window H⁻¹ (P * d ^ 2)⁻¹) (fun x => hor (q x - x)) p (P / d) ∧
    JetBound (window H⁻¹ (P * d ^ 2)⁻¹) (fun x => q x 2 - x 2) p (P / d ^ 4)

/-- Local hull. We need only the passive role of its placements.
`w` the compact pre-velocity in physical coordinates; even in passive mode,
we use the active support property on all `w`. -/
structure Tire {B} (P H : ℝ) (I : Set 𝓡) (i : ℕ) (Y : Pose B)
    (q inv w : 𝓡 × AsymptoticVector3 → AsymptoticVector3) : Prop where
  passive (β) {t p} : t ∈ I → p ∈ disk → p ∉ active →
    Y β (t, p) = S₂ i t (q (t, p))
  q_reg : RegularOn q (I ×ˢ disk)
  q_map {t} : t ∈ I → MapsTo (freeze q t) disk disk
  inv_map {t} : t ∈ I → MapsTo (freeze inv t) disk disk
  inverse {t} : t ∈ I → InvOn (freeze inv t) (freeze q t) disk disk
  slides {t} : t ∈ I → Slides (R₂ i) H P (freeze q t)
  inv_slides {t} : t ∈ I → Slides (R₂ i) H P (freeze inv t)
  launch {p} : p ∈ disk → q (t2.start i, p) = p
  ode {t p} : t ∈ I → p ∈ disk →
    MovingDomain.dot q (t, p) = (jacobianWithin univ (S₂ i t) (q (t, p)))⁻¹ *ᵥ
      NearlyInternal.cLeray (freeze w t) (S₂ i t (q (t, p)))
  w_regular {t} : t ∈ I → Regular (freeze w t)
  w_cost {t} : t ∈ I → ∀ x, ‖w (t, x)‖ ≤ P / (R₂ i) ^ 2
  support {t x} : t ∈ I → w (t, x) ≠ 0 → x ∈ S₂ i t '' (disk ∩ active)

structure Rolls {B} (P H : ℝ) (I : Set 𝓡) (i : ℕ) (Y : Pose B) : Prop where
  place (β) {t} : t ∈ I → Place disk (freeze (Y β) t)
  tire : ∃ q inv w, Tire P H I i Y q inv w

structure Drive {B} (r : Run) (H : ℝ) (Y : ℕ → Pose B) : Prop where
  pays : r.pays H
  pair {i} : r.start ≤ i → i < r.stop → Rolls r.P H (Track.pairBand t2 i) i (Y i)
  short : Rolls r.P H (Track.shortBand t2 r.stop) r.stop (Y r.stop)
  matched {i} : r.start ≤ i → i < r.stop → Matched i (Y i) (Y (i + 1))

/-! ## Output: path of relabelings

Request a terminal bias `T`. We give one more rotor at the end:
`tail`, with this bias already subtracted. It's for a terminal
piece already using the translation `T`.
-/

structure Tour where
  leg : ℕ → Rotor
  tail : Rotor

def Tour.bias (t : Tour) (r : Run) := (t.leg r.start).bias

structure Rides {B} (r : Run) (H : ℝ) (Y : ℕ → Pose B)
    (T : 𝓡 → AsymptoticVector2) (t : Tour) : Prop where
  bearing {i} : i ∈ r.gates → Bearing r (R₂ i) H (t.leg i)
  start : t.leg r.start = Rotor.push (t.bias r)
  stop : (t.leg r.stop).bias = T
  tail : Bearing r (R₂ r.stop) H t.tail
  tail_bias : t.tail.bias = 0
  tail_shift : EqOn (shift T ∘ t.tail.send) (t.leg r.stop).send disk
  seam {i} : r.start ≤ i → i < r.stop → ∀ s ∈ gateOverlap i, ∀ β,
    EqOn (freeze (Y i β) s ∘ (t.leg i).send)
      (freeze (Y (i + 1) β) s ∘ (t.leg (i + 1)).send) disk

class Guide : Prop where
  make {B} [Nonempty B] {r H} {Y : ℕ → Pose B} :
    Drive r H Y → ∀ {T}, Bias r.P (R₂ r.stop) T → ∃ tour, Rides r H Y T tour
  zero {r : Run} : Bias r.P (R₂ r.stop) 0
  relay {B H} {Y : ℕ → Pose B} {T tour} :
    Rides .first H Y T tour →
    Bias Run.second.P (R₂ Run.second.stop) (tour.bias .first)

end PressureFeedback.VV

end

end OAI.MathematicalPhysics.NavierStokes
