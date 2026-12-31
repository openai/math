module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Masks
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SeedResponse.Line
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SeedResponse.Show
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.DifferentialLayer.Cell.PivotAndLabelDisplacementEquation
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Modes.RealProbeHarmonics


open OAI.Analysis.AsymptoticField.GaugeSpace OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback

open Analysis.AsymptoticField Set NonlinearStack SymbolAlgebra DifferentialLayer FirstVariation
open scoped FastCol

variable [Scale] {I : Type} [Fintype I] [DecidableEq I] {w : World I} {J : ℕ}

/-!
## Signal returned through the slots

Paper III RF.e2: collapsing a flight to a fixed scripted branch at a
given label. We allow a scalar window weight on all angles together;
only where nonzero must the scripted strokes pass the signal densities.
-/

namespace NonlinearStack.Flight

open scoped Matrix.Norms.Elementwise

/-- A prescription of signals for one label. Two fixed stress
densities in time per slot (one pair per interface in front of a cell,
up to and including the final cell). A rule for converting
a reading (a pairing with the sensor density) to a weight
for the output density. And an angle window to focus on certain
histories through the stack. -/
structure Signal (I : Type) (J : ℕ) where
  window : Masks.Ang I → 𝓡
  listen : Slot J → 𝓡 → AsymptoticMatrix3
  paint : Slot J → 𝓡 → AsymptoticMatrix3
  /-- How to convert a scalar reading into the write command. -/
  write : 𝓡 → 𝓡

/-- Stress prescribed upon a test at one slot, before applying
the angle window. -/
def Signal.play (c : Signal I J) (start stop : 𝓡) (i : Slot J)
    (M : 𝓡 → AsymptoticMatrix3) (t : 𝓡) : AsymptoticMatrix3 :=
  c.write (Stroke.pair start stop M (c.listen i)) • c.paint i t

/-- At a fixed label: advanced passes for the sensor density;
retarded passes for the output density. -/
structure Sends (b : Flight w J) (stop : 𝓡) (x : AsymptoticVector3) (c : Signal I J) : Prop where
  ni : NearlyInternal c.window
  listen : NearlyInternalOn (c.listen (Fin.last J)) (uIcc w.start stop)
  paint : NearlyInternalOn (c.paint (Fin.last J)) (uIcc w.start stop)
  in_pass (θ) : c.window θ ≠ 0 → ∀ i : Fin J, EqOn (c.listen i.castSucc)
    ((b.stroke i.castSucc (x, θ)).pass stop (c.listen i.succ)) (uIcc w.start stop)
  out_pass (θ) : c.window θ ≠ 0 → ∀ i : Fin J, EqOn (c.paint i.castSucc)
    ((b.stroke i.castSucc (x, θ)).pass w.start (c.paint i.succ)) (uIcc w.start stop)

end NonlinearStack.Flight

namespace SeedResponse

/-! ## Writing line families as symbols -/

/-- Stage axes and support. X: probe angle, Y: shear angle. -/
structure Seat (I : Type) where
  X : I
  Y : I
  live : Set (Venue I)

namespace Seat
variable (s : Seat I)

/-- Location at angles x,y, keeping the label and earlier angles. -/
def place (q : Venue I) (x y : 𝓡) : Venue I :=
  (q.1, Function.update (Function.update q.2 s.X x) s.Y y)

/-- Base location of the line; X,Y both set to zero. -/
def base (q : Venue I) : Venue I := s.place q 0 0

/-- Valid base for a line. -/
def Bases (w : World I) : Set (Venue I) := {q | q.1 ∈ w.W ∧ s.base q = q}

variable {E : Type}

/-- A family on all the lines defines a field on the cell, not seeing X
(with distinct X,Y as we use here). -/
def field (f : Venue I → TY E) (p : Pt I) : E :=
  f (s.base p.2) p.1 (p.2.2 s.Y)

variable (w : World I)

/-- The family of lines is represented by a symbol on the world. -/
abbrev Inks {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
    (f : Venue I → TY E) : Prop := w.Nice (s.field f)

/-- Joint regularity of a ray family. -/
structure InkRay (f : Venue I → Ray) : Prop where
  z : s.Inks w (fun q => (f q).z)
  m : s.Inks w (fun q _ => (f q).m)
  contour : s.Inks w (fun q => (f q).f)
  clip : s.Inks w (fun q t _ => (f q).clip t)

/-- Support condition for the source and correction. -/
def EmptyAt [Zero E] (f : Venue I → TY E) : Prop :=
  ∀ q ∈ s.Bases w \ s.live, ∀ t ∈ w.U, ∀ y, f q t y = 0

/-- Regularity and support of a correction family. -/
structure InkFix (f : Venue I → Fix) : Prop where
  z : s.Inks w (fun q => (f q).z)
  coeff : s.Inks w (fun q _ _ => (f q).coeff)
  z_off : s.EmptyAt w (fun q => (f q).z)
  coeff_off : s.EmptyAt w (fun q _ _ => (f q).coeff)

/-- Excite a harmonic in X by real part (with the factor two). -/
def light (m : 𝓡) (f : Venue I → TY 𝓒) : w.Sym :=
  w.write fun p => Modes.harmonic m (p.2.2 s.X) (s.field f p)

/-- Both entries of a wave played as a cell state. -/
def lightLag (m : 𝓡) (f : Venue I → Lag) : DifferentialLayer.State w.Sym :=
  (fun i => s.light w m (fun q t y => (f q t y).1 i),
   s.light w m (fun q t y => (f q t y).2))

end Seat

/-! ## Nominal write and actuator -/

structure Tape (I : Type) extends Seat I where
  duo : Venue I → Duo
  plus : Venue I → 𝓡
  minus : Venue I → 𝓡
  actuator : Venue I → 𝓡

namespace Tape

variable (r : Tape I)

/-- Joint regularity of the two rays and the parameters. -/
structure Ink (w : World I) : Prop where
  plus : r.toSeat.InkRay w (fun q => (r.duo q).plus)
  minus : r.toSeat.InkRay w (fun q => (r.duo q).minus)
  amp : r.toSeat.Inks w (fun q _ _ => (r.duo q).amp)
  plusAmp : r.toSeat.Inks w (fun q _ _ => r.plus q)
  minusAmp : r.toSeat.Inks w (fun q _ _ => r.minus q)
  actuator : r.toSeat.Inks w (fun q _ _ => r.actuator q)

/-- Writes the actor at the plus amplitude, using the plus ray. -/
def left (q : Venue I) : 𝓒 := r.plus q

/-- Writes the sensor at half the minus amplitude, using the minus ray with
its calibration factor. -/
def right (q : Venue I) : 𝓒 := (r.duo q).amp * (r.minus q * 2⁻¹ : 𝓡)

/-- Nominal wave on each line: actor + sensor. -/
def writeZ (q : Venue I) : Lag :=
  r.left q • (r.duo q).plus.z + r.right q • (r.duo q).minus.z

/-- Its vertical launch (momentum source). -/
def writeM (q : Venue I) (_ : 𝓡) (y : 𝓡) : 𝓒 :=
  r.left q * (r.duo q).plus.m y + r.right q * (r.duo q).minus.m y

/-- Nominal contour. -/
def writeF (q : Venue I) (t y : 𝓡) : 𝓒 :=
  r.left q * (r.duo q).plus.f t y + r.right q * (r.duo q).minus.f t y

/-- Actuator launch in the response. Same ray as the actor, scaled for
full gain. -/
def pulseM [Params] (q : Venue I) (_ : 𝓡) (y : 𝓡) : 𝓒 :=
  (ShearAmplifier.gain * (r.actuator q * 2⁻¹) : 𝓡) * (r.duo q).plus.m y

/-- Nominal wave as played on the cell (displacement variables). -/
def nominal (w : World I) : DifferentialLayer.State w.Sym := r.toSeat.lightLag w 1 r.writeZ

/-- Its launch on the cell. -/
def launch (w : World I) : DifferentialLayer.Vec w.Sym := Pi.single 2 (r.toSeat.light w 1 r.writeM)

/-- Actuator launch on the cell. -/
def pulse [Params] (w : World I) : DifferentialLayer.Vec w.Sym :=
    Pi.single 2 (r.toSeat.light w 1 r.pulseM)

end Tape

/-! ## Full studio -/

open Matrix
open scoped Matrix.Norms.Elementwise

/-- Change of Gram in terms of relative deformation. -/
def metric (F M : AsymptoticMatrix3) : AsymptoticMatrix3 := Fᵀ * (M + Mᵀ) * F

/-- Setup for exhibiting a performance.

The `film` need only faithfully reflect the geometry on
live lines. It supplies inputs to the calibrated first-harmonic
solution. `signal` is the promised behavior at each label.
Parameters (lane support, readout stop, log rise, actuator price,
log wavenumber) as in `Play`.
-/
structure Studio (w : World I) (J : ℕ) extends Tape I where
  film : Venue I → Stage
  lanes : Set AsymptoticVector3
  stop : 𝓡
  rise : Rise
  price : ℝ
  k : ℝ
  signal : AsymptoticVector3 → Flight.Signal I J

namespace Studio
variable (r : Studio w J)

abbrev active : Set (Venue I) := r.toSeat.Bases w ∩ r.live

/-- Log rise, read on a line. -/
def log (q : Venue I) (t) :=
  let p := w.here (t, q)
  r.rise p.1 p.2.1

/-- The post-shear change of Gram for a test variation. -/
def dG (b : Flight w J) (q : Venue I) (M : 𝓡 → AsymptoticMatrix3) (t y) :=
  metric ((r.film q).F t y) ((b.stroke (Fin.last J) (r.toSeat.place q 0 y)).carry w.start M t)

/-- Geometry at a position of a live line.
`u`: location at probe angle zero, `R`: line's shear frame,
`P`: deformation entering the final cell. We ask for alignment
and for some axial conditions (effectively 2D structure).
`F,B` then read the post-shear geometry; affected by this shear. -/
structure Looks (s : Score w J) (b : Flight w J) (q : Venue I)
    (t y : 𝓡) (u : Venue I) (R : GramTriple) (P : AsymptoticMatrix3) [Params] : Prop where
  valid : R.Valid
  perp : R.d 2 = 0
  wx : w.pathV u (s.wave r.X) t = ShearAmplifier.probe • R.kx
  wy : w.pathV u (s.wave r.Y) t = R.ky
  pre_axis : (w.pathM u (DifferentialLayer.beta (b.F (Fin.last J).castSucc)) t) *ᵥ R.d = 0
  F : (r.film q).F t y = w.pathM u (b.F (Fin.last (J + 1))).1 t
  B : (r.film q).B t y = w.pathM u (DifferentialLayer.beta (b.F (Fin.last (J + 1)))) t
  B_axis : (r.film q).B t y *ᵥ R.d = 0
  v : (r.film q).v t y = P *ᵥ w.pathV u (b.v (Fin.last J)) t
  v_axis : (P *ᵥ R.d) ⬝ᵥ (r.film q).v t y = 0
  v'' : (r.film q).v'' t y = P *ᵥ w.pathV u
    (w.daAngle r.Y ∘ w.daAngle r.Y ∘ b.v (Fin.last J)) t
  edge : (r.film q).edge t y = (P *ᵥ R.x) ⬝ᵥ (r.film q).v'' t y

variable (s : Score w J) (b : Flight w J) [p : Params]

/-- The rise, support and wavelength conventions. -/
structure SetUp : Prop where
  ready : b.Ready s r.X
  slots (i) : s.slot i = Fin.last J ↔ i = r.X ∨ i = r.Y
  distinct : r.X ≠ r.Y
  probe : 1 ≤ ‖w.da r.X‖
  stop : r.stop ∈ w.U
  ordered : w.start < r.stop
  live (q) : q ∈ r.active → q.1 ∈ r.lanes
  weight : A.GoodWeight w.box r.rise
  range (t x) : r.rise t x ∈ Icc 0 Expo.gain
  start (q) : r.log q w.start = 0
  ell : s.ell (Fin.last J).castSucc = cpowN (-r.k)

/-- Convenient currency for routine costs. -/
abbrev cost := Real.exp (p.B 812.91)

/-- Response coefficient before multiplication by half the gain.
The claimed stress (used up to tolerated error) at the last cell (before averaging any other
angles) is this times the plus amplitude times actor color. -/
def listen (q : Venue I) (M : 𝓡 → AsymptoticMatrix3) :=
  r.actuator q + r.minus q *
    Stroke.pair w.start r.stop M ((r.film q).color (r.duo q).minus)

/-- Full calibration on the last cell and signal assignment.
The conditions for correction and painting are tested against an
*arbitrary* regular trace-free history `M` at the entrance to the cell.
In the calibration we use this history to test the solver on the
induced metric source. In painting, the same test drives both the
listener (and therefore the concluding stress) and the prescription
through the signal play rule. Sends and gate conditions allow this
answer at the last cell to travel back to the root. -/
structure Ready : Prop extends r.SetUp s b, ink : r.toTape.Ink w where
  looks (q) : q ∈ r.active → ∀ t ∈ w.U, ∀ y,
    let u := r.toSeat.place q 0 y
    r.Looks s b q t y u (r.film q).tri
      (w.pathM u (b.F (Fin.last J).castSucc).1 t)
  off (q) : q ∈ r.toSeat.Bases w \ r.live →
    r.plus q = 0 ∧ r.minus q = 0 ∧ r.actuator q = 0
  waves (q) : q ∈ r.active → (r.duo q).Pair (r.film q) w.U w.start (r.log q) cost
  prices (q) : q ∈ r.active →
    ‖r.plus q‖ ≤ cost ∧ ‖r.minus q‖ ≤ cost ∧ ‖r.actuator q‖ ≤ cost * r.price
  fix (src) : r.toSeat.Inks w src → r.toSeat.EmptyAt w src →
    ∃ z, r.toSeat.InkFix w z ∧ ∀ q ∈ r.active,
      (z q).Works (r.film q) w.U w.start (r.duo q) (src q) cost ∧
      ∀ M, RegularOn M w.U → (∀ t ∈ w.U, (M t).trace = 0) →
        (z q).Calibrated (r.film q) w.U w.start r.stop (r.duo q) (src q)
          M (r.dG b q M) cost
  sends (x) : x ∈ w.W → b.Sends r.stop x (r.signal x)
  paints (u : Venue I) : u.1 ∈ w.W →
    let q := r.toSeat.base u
    let c := r.signal u.1
    ∀ M, RegularOn M w.U → (∀ t ∈ w.U, (M t).trace = 0) →
      ∀ t ∈ w.U, (r.plus q * r.listen q M) • (r.film q).color (r.duo q).plus t =
        c.window u.2 • c.play w.start r.stop (Fin.last J) M t
  gate (u : Venue I) : u.1 ∈ w.W → ∀ i a, u ∈ s.gate i a →
    (r.signal u.1).window (u.2 + a) = (r.signal u.1).window u.2

/-- Seed scale. Used on both the writing wave and actuator pulse. -/
def tau := cpowN (logSeed r.k)

/-- Claimed performance: transform the wave to the original cell variables,
apply the seed scaling; read the signal with averaged window weight. -/
def play : Play w J where
  probe := r.X
  lanes := r.lanes
  k := r.k
  rise := r.rise
  price := r.price
  stop := r.stop
  seed :=
    let i := Fin.last J
    ⟨r.tau • (Cell.fromLag (s.cell i)) (b.F i.castSucc) (b.v i) (r.toTape.nominal w),
     r.tau • r.toTape.launch w⟩
  pulse := r.tau • r.toTape.pulse w
  ring x M t := Masks.mean (r.signal x).window • (r.signal x).play w.start r.stop 0 M t

end Studio
end SeedResponse
end PressureFeedback
end

end OAI.MathematicalPhysics.NavierStokes
