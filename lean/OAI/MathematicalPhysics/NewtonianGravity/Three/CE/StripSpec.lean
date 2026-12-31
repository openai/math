module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Job
public import OAI.MathematicalPhysics.NewtonianGravity.Three.StaticSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Lab

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CE

variable {D : Dim} {A : CB.Alphabet D.d}

/-- Default stack placement, under the header. -/
def staticPlace (k : Knobs) (p : Priv D) : Lift D.d ℂ :=
  CD.place k p.n (fun _ => CK.depth k p.n) (CK.layout k p.n p.s)

/-- Default placement with header at a boundary in the deck. -/
def seat (E : CB.Engine A) (k : Knobs) (p : Priv D) (lane : Bool) (off mem : ℕ) :
    Lift D.d ℂ :=
  Macro.seam E (p.job.boot k) lane off ⟨mem, staticPlace k p⟩

/-- Reference parameter read from an installed spin and a setting.
Here we regard it simply as three numbers. -/
def reference (j : ℝ) (k : Knobs) (p : Priv D) : ℝ × ℝ × ℝ :=
  (j, p.s.mass k p.n)

end OAI.MathematicalPhysics.NewtonianGravity.Three.CE

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CE
open Filter NC Two Final

variable {D : Dim} {A : CB.Alphabet D.d} {E : CB.Engine A}

/-! ### Through strips -/

/-- Space rate available to compute **settings** of a call -- not enough
in general to predict an intermediate step. -/
abbrev low (k : Knobs) : NC.Mode := .rate (k.lo 33000)

/-- Space rate for predicting through steps individually. -/
abbrev middle (k : Knobs) : NC.Mode := .rate (k.lo 31600)

/-- A PC strip with endpoints given by the placements at its left and right cuts.

A strip with `k.stripLen n` **tokens** occupies `k.stripLen n * E.time (k.width n)`
**slots**, each with one strict through prescription (see `CB.Score`). The
certification via `StrictPath` includes applicability and size bounds
on the whole complex offset ball of radius `L^(-0.902A)`.

`off` is the public address on the given lane. In the prediction context, `y`
includes the private operand and the strip's index in the family. -/
def HasStrip (E : CB.Engine A) (k : Knobs) (S : Setup D) (a : Loop) (lane : Bool)
    (off : PubIndex D → ℕ)
    (left right : PrivIndex D → Lift D.d ℂ) : Prop :=
  ∃ ops : PubIndex D → List (CB.Op A),
    Index .nc (a.pub D) ops ∧
    (∀ᶠ x in (a.pub D).l, (ops x).length = k.stripLen x.1.n) ∧
    let C := (a.priv S k).on {y |
      Macro.Deck E (y.1.job.boot k) lane (off (drop y)) (ops (drop y))}
    ∃ p, Macro.RunsPath (middle k) C p ∧
      ∀ᶠ y in C.l, (p y : Macro.StrictPath E).On
        (Metric.closedBall 0 (scaleL y.1.n ^ (-0.902 * k.A)))
        (k.stripLen y.1.n * E.time (k.width y.1.n))
        (left y) (right y)

/-! ### Linear calibration -/

/-- Precision of the dyadic coefficients used in the linear calibration. -/
def bits (k : Knobs) (n : ℕ) : ℕ := ⌈k.hi 29500 * n⌉₊

def coeff (k : Knobs) (n : ℕ) (c : ℤ) : ℝ := c / (2 ^ bits k n : ℝ)

/-- Symplectic product in chronological order (first root goes on the right). -/
def word {d m : ℕ} {R : Type} [CommRing R] (roots : Fin m → Root d) (t : Fin m → R) :
    Sp d R :=
  ((List.ofFn fun i => (roots i).sp (t i)).reverse).prod

/-- At the call side of a linear calibration strip, offsets have been transformed
by this lift. On the side **away from** the call they are in default placement.
The same convention applies on both sides of a call. -/
def action {d m : ℕ} (roots : Fin m → Root d) (k : Knobs) (n : ℕ)
    (c : Fin m → ℤ) : Lift d ℂ :=
  Lift.linear (word roots (fun i => coeff k n (c i)))

/-- Contract used from CC, at given engine, root word and knobs.

Here `side` selects send (calibrating on the way to the call; thus in the
forward direction from the default seat), vs receive (on the way back;
thus *uncalibrating* to return to the seat). -/
def Linear (E : CB.Engine A) {m : ℕ} (roots : Fin m → Root D.d) (k : Knobs) : Prop :=
  ∀ (S : Setup D) (a : Loop) (lane side : Bool)
    (off : PubIndex D → ℕ)
    (c : PrivIndex D → Fin m → ℤ),
  Runs .nc (a.pub D) off →
  (∀ i, Runs (low k) (a.priv S k) (fun y => c y i)) →
  (∀ᶠ y in (a.priv S k).l, ∀ i, |coeff k y.1.n (c y i)| ≤ scaleL y.1.n ^ k.lo 30100) →
  HasStrip E k S a lane off
    (fun y =>
      let s := seat E k y.1 lane (off (drop y)) 0
      bif side then s else s * action roots k y.1.n (c y))
    (fun y =>
      let s := seat E k y.1 lane (off (drop y) + k.stripLen y.1.n) 0
      bif side then s * action roots k y.1.n (c y) else s)

/-- Linear strips are available. -/
def LinearTheorem : Prop :=
  ∀ {D : Dim} {A : CB.Alphabet D.d} (E : CB.Engine A),
  A.bands = CD.alphabet → E.Spec →
  ∀ {m} (roots : Fin m → Root D.d),
  ∀ᶠ k in hierarchy, Linear E roots k

/-! ### Call gateway strips

An exact dyadic completion is adequate for the placements. CE will make
a small correction using the true match; the correction may be made at
the *raw call* rather than at a through step.
-/

/-- Two placement centers in W level units. `wide` records **two positions**
(despite being packaged in `PC`) and `narrow` records **two momenta**.
For each, sending first. -/
structure Centers (d : ℕ) where
  wide : PC d
  narrow : PC d

def Centers.point {d : ℕ} (c : Centers d) (side : Bool) : PC d :=
  (Lab.pick side c.wide, Lab.pick side c.narrow)

/-- Placement at the call: no dilation, position first and momentum second. -/
def placeAt {d : ℕ} (x : PC d) : Lift d ℂ :=
  Lift.center fun i => (pairsPC d).symm x i

def Centers.place {d : ℕ} (c : Centers d) (side : Bool) : Lift d ℂ :=
  placeAt (c.point side)

/-- Displacement for a slider. -/
def pitch (step : ℕ) : ℝ := (2 ^ step)⁻¹

/-- Estimates on the candidate placements on both sides of a raw call. -/
structure Fits (l : Lab E) (k : Knobs) (p : Priv D) (c : Lab.Call) (step : ℕ)
    (z : Bool → Centers D.d) : Prop where
  wide : ∀ b, dist (z b).wide (l.wides c) ≤ scaleL p.n ^ (-0.9 * k.ey)
  narrow : ∀ b, dist (z b).narrow
      ((l.raw c).narrow p.n (reference l.j k p, (z b).wide)) ≤ scaleL p.n ^ (-k.hi 29500)
  toggle : c = Lab.slider →
    dist ((z true).wide - (z false).wide) (Pi.single l.axis (pitch step), 0) ≤
      scaleL p.n ^ (-0.01 * k.A) * pitch step

/-- Public requests for calling raw slots at a pair of consecutive strips. -/
structure Requests (D : Dim) where
  lane : Bool
  off : PubIndex D → ℕ
  who : PubIndex D → Lab.Call
  step : PubIndex D → ℕ

structure Requests.Easy (r : Requests D) (k : Knobs) (a : Loop) : Prop where
  off : Runs .nc (a.pub D) r.off
  who : Runs .nc (a.pub D) r.who
  step : Runs .nc (a.pub D) r.step
  room : ∀ᶠ x in (a.pub D).l, r.off x + 2 * k.stripLen x.1.n ≤ 2 ^ k.width x.1.n
  pitch : ∀ᶠ x in (a.pub D).l,
    pitch (r.step x) ∈ Set.Icc (scaleL x.1.n ^ (-1.02 * k.A)) (scaleL x.1.n ^ (-k.ey))

/--
Placements for both candidates of a bit per call (keep candidate 0
unless a slider), usable at an arbitrary computable choice.
For a non-slider one can simply repeat candidate 0 as candidate 1.
-/
structure Placements (l : Lab E) (k : Knobs) (S : Setup D) (a : Loop) (r : Requests D)
    (z : PrivIndex D → Bool → Centers D.d) : Prop where
  wide (b) : RunsR .nc (a.priv S k) (fun y => (z y b).wide)
  narrow (b) : RunsR .nc (a.priv S k) (fun y => (z y b).narrow)
  fits : ∀ᶠ y in (a.priv S k).l, Fits l k y.1 (r.who (drop y)) (r.step (drop y)) (z y)
  strips (bit : PrivIndex D → Bool) : Runs (low k) (a.priv S k) bit →
    (∀ᶠ y in (a.priv S k).l, r.who (drop y) ≠ Lab.slider → bit y = false) →
    HasStrip E k S a r.lane r.off
      (fun y => seat E k y.1 r.lane (r.off (drop y)) 0)
      (fun y => (z y (bit y)).place true) ∧
    HasStrip E k S a r.lane (fun x => r.off x + k.stripLen x.1.n)
      (fun y => (z y (bit y)).place false)
      (fun y => seat E k y.1 r.lane (r.off (drop y) + 2 * k.stripLen y.1.n) 0)

/-- Contract used from CD. -/
def Gateways (E : CB.Engine A) (k : Knobs) : Prop :=
  ∀ (l : Lab E) (S : Setup D), l.Good k → l.ref.2 = S.w.1 →
  ∀ a r, Requests.Easy r k a → ∃ z, Placements l k S a r z

def GatewayTheorem : Prop :=
  ∀ {D : Dim} {A : CB.Alphabet D.d} (E : CB.Engine A),
  A.bands = CD.alphabet → E.Spec →
  ∀ᶠ k in hierarchy, Gateways E k

end OAI.MathematicalPhysics.NewtonianGravity.Three.CE
