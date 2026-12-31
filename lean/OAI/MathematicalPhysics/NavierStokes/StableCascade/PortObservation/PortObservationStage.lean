module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PortObservation.Payload
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PortObservation.Reads
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.DelayedFeedbackStatement
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.FrameRegistration.Stage
public import OAI.Analysis.AsymptoticField.ValuationHistory.MCad.Control
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ExchangeMoments.InteriorJetCharges


open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.Restart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.PortObservation
open Analysis.AsymptoticField RegularStages FrameRegistration Set HarmonicTransfer
open scoped FastCol FastVector Matrix

variable [Scale] [p : Params]

abbrev Place := 𝓡 × AsymptoticVector3

/-- Frame and placement parameters (without boosts). -/
abbrev Angles := Sim 𝓡 × Place

/-- Nominal frame and placement (identities). -/
def front : Angles := ((0, 1, 0), 1, 0)

/-- Main velocity posed in current coordinates. -/
def emission (m : Place) (b : PacketField) (y : AsymptoticVector3) : AsymptoticVector3 :=
  m.1 • SolX.evalLift b (m.1⁻¹ • (y - m.2))

/-- Transport current velocity into raw slot coordinates. Does not boost. -/
def project (f : Sim 𝓡) (v : AsymptoticVector3 → AsymptoticVector3)
    (x : AsymptoticVector3) : AsymptoticVector3 :=
  let y := f.2.1⁻¹ • ((cay f.1)ᵀ *ᵥ (x - f.2.2))
  f.2.1⁻¹ • (cay f.1 *ᵥ v y)

abbrev Signal := (PortJet × PortJet) × PacketField

/-- Input to a shot:
`(((F,M), c), (K,J), b)`.
Here `c` is child placement, `K` regular polynomial in the moving
frame (**includes** frame boost), `J` singular jet, `b` Main intrinsic. -/
abbrev Negative := (Angles × AsymptoticVector3) × Signal

/-- Instant inward/outward readings. -/
def shot (q : Negative) : PortJet × PortJet :=
  let (((f, m), c), (k, j), b) := q
  let v := emission m b
  (readIn c v + plunge c k,
    readOut (project f (v + singular c j)))

/-- Variation of instant readings. -/
def dshot (q : Negative) := fderiv 𝓡 shot q

/-- Frame and placement angles at a single instant. -/
abbrev anglesOfNote (n : NoteAt 𝓡 FieldsAt) : Angles :=
  let f := n.1.2
  let m := n.2.1
  ((f.1, f.2.1, f.2.2.1), m.1, m.2.1)

def angles (n : Note.X) (t : Hyper ℝ) : Angles := anglesOfNote (lookNote n t)

/-! Shorthand for `Payload` entries. -/

abbrev note (x : Payload.X) : Note.X := x.1.1.1
abbrev regular (x : Payload.X) : Ribbon := (note x).1.1
abbrev beacon (x : Payload.X) : Ribbon := x.1.1.2
abbrev childWarp (x : Payload.X) : MCad 𝓡 := x.1.2
abbrev placement (x : Payload.X) : MCad AsymptoticVector3 := (note x).2.2.1
abbrev mainTape (x : Payload.X) : Tape := SmTime.trace x.2.1
abbrev sideTape (x : Payload.X) : Tape := SmTime.trace x.2.2

/-- Inputs to the shot at any time. -/
def focus (x : Payload.X) (t : Hyper ℝ) : Negative :=
  ((angles (note x) t, placement x t), (regular x t, beacon x t), mainTape x t)

abbrev cap := Budget.fee 929.39
abbrev price := Budget.fee 929.4

/-- Qualified for pointwise reading. -/
structure Aimed (q : Negative) : Prop where
  size : ‖q‖ ≤ cap
  pose : ‖q.1.1 - front‖ ≤ (Real.exp (p.B 400))⁻¹
  placement : ‖q.1.2‖ ≤ 1

/-- Qualification required at input to the stage. -/
structure Ready (x : Payload.X) : Prop where
  size : ‖x‖ ≤ cap
  pose : ∀ t ∈ Age.life, ‖angles (note x) t - front‖ ≤ (Real.exp (p.B 400))⁻¹
  placed : ∀ t ∈ Age.life, ‖placement x t‖ ≤ 1

/-- Transparent reading at reference geometry. -/
theorem shot_front [Reads] {c} (hc : ‖c‖ ≤ 1) (k j) (b) :
    shot ((front, c), (k, j), b) =
      (interior c b + plunge c k, exterior b + rise c j) := by
  have em : emission front.2 b = SolX.evalLift b := by
    funext x; simp [front, emission]
  have pr (v) : project front.1 v = v := by
    funext x; simp [front, project]
  rw [shot, em, pr, Reads.outward.add (ni_packet b) (Reads.ni_singular hc j),
    Reads.outward_singular hc]
  rfl

/-!
## Stage laws

Actual equations of the modeled read stage. The output k (first)
is reported in child time. Output j (second) is in slot time.
-/

section
variable [Score]

/-- Stage equations pointwise in slot time. -/
structure Readout (x : Dot Payload.X) (y : Dot (Ribbon × Ribbon)) : Prop where
  ready : Ready x.val
  k {t} (ht : t ∈ Age.life) :
    y.val.1 t = (shot (focus x.val (Age.dn t))).1 + bonus -
      Score.H t - childWarp x.val t • Score.H' t
  j {t} (ht : t ∈ Age.life) :
    y.val.2 t = (shot (focus x.val t)).2 + exterior (sideTape x.val t) - Score.J t
  dk {t} (ht : t ∈ Age.life) :
    y.vel.1 t = (dshot (focus x.val (Age.dn t)) (focus x.vel (Age.dn t))).1 -
      childWarp x.vel t • Score.H' t
  dj {t} (ht : t ∈ Age.life) :
    y.vel.2 t = (dshot (focus x.val t) (focus x.vel t)).2 + exterior (sideTape x.vel t)
  idle {t} (ht : t ∉ Age.life) :
    y.val.1 t = 0 ∧ y.val.2 t = 0 ∧ y.vel.1 t = 0 ∧ y.vel.2 t = 0

/-- Admissibility, formulas and regularity of the stage. -/
class Op.Law [Op] : Prop where
  ok (x) : Op.send.Ok x ↔ Ready x
  read {x y} : Op.send.At x y → Readout x y
  reg : Op.send.Reg price

end

/-!
## Sharp pricing of output readings

Instantaneous splitting at the reference pose, for arbitrary columns.
We remove a direct term (one transmission, one Main velocity reading with
clock compensation, and exterior side reading). The remainder pays for
geometry and clocks. On the inward edge there's an improved primitive
estimate on this remainder when the warp co-varies with the rate; this
uses quadratic time regularity of the nominal profiles and nominal
inward-edge mismatch.
-/

section

/-- Spatial sup and Lipschitz price on an aperture. -/
structure Aperture (b : PacketField) (s : Set AsymptoticVector3) (L : ℝ) : Prop where
  sup : ∀ x ∈ s, ‖SolX.evalLift b x‖ ≤ L
  lip : ∀ x ∈ s, ∀ y ∈ s, ‖SolX.evalLift b y - SolX.evalLift b x‖ ≤ L * ‖y - x‖

/-- Geometric and clock credentials for Main base report b. -/
structure Exposure (b b' : Tape) : Prop where
  outer : ∀ t ∈ Age.life, Aperture (b t) shell (stepFee 540)
  inner : ∀ t ∈ cavity, Aperture (b t) (eye (pole t)) (stepFee 540)
  rate : ∀ t ∈ cavity, ∀ x ∈ shell ∪ eye (pole t), ‖SolX.evalLift (b' t) x‖ ≤ stepFee 540
  smooth : ∃ L : ℝ, ∀ t ∈ cavity, ∀ u ∈ cavity,
    ‖b u - b t - (u.col - t.col) • b' t‖ ≤ L * ‖u.col - t.col‖ ^ 2

variable [Score]

/-- Pose credentials at the reference play. -/
structure Straight (x : Payload.X) : Prop where
  fixed : ∀ t ∈ Age.life, angles (note x) t = front
  pole : ∀ t ∈ cavity, placement x t = PortObservation.pole t
  regular : ∀ t ∈ cavity, regular x t = Score.H t
  beacon : ∀ t ∈ cavity, beacon x t = Score.J (Age.up t)
  pre : ∀ t ∈ Ico 0 1, PortObservation.beacon x t = 0
  warp : ∀ t ∈ Age.life, childWarp x t = 0
  early : ∀ t ∈ Ico 0 1, placement x t = 0

theorem Straight.placed [Reads] {x} (s : Straight x) : ∀ t ∈ Age.life, ‖placement x t‖ ≤ 1 := by
  intro t ht
  rcases lt_or_ge t 1 with h | h
  · rw [s.early t ⟨ht.1, h⟩, norm_zero]
    exact zero_le_one
  · have hc : t ∈ cavity := ⟨h, ht.2⟩
    rw [s.pole t hc]
    exact Reads.pole_le hc

open Score Age in
theorem straight_rest [Rest.Law] {pose} (hp : pose = rest H J) (x : Payload.X)
    (hx : x.1.1 = (pose.1.2.1, pose.1.1.2.2.2.2.1)) (hw : childWarp x = 0) :
    Straight x := by
  have g (t) : look pose t = Mask.bundle t (Rest.nominal H J t) := by rw [hp, Rest.Law.look]
  have b (t) : beacon x t = Mask.cut 1 last t (J (Age.up t)) := by
    rw [beacon, hx]
    exact congrArg (·.1.1.2.2.2.2.1) (g t)
  have n (t) : lookNote (note x) t = (Rest.nominal H J t).2.1 := by
    rw [note, hx]
    exact congrArg (·.1.2.1) (g t)
  have p₀ (t) : placement x t = (Mask.cut 1 last t (pole t, -Slot.boost)).1 :=
    congrArg (·.2.2.1) (n t)
  constructor
  · intro t ht
    refine (congrArg anglesOfNote (n t)).trans ?_
    let l := Mask.cut 0 last t (1 : 𝓡)
    change ((0, l, 0), l, 0) = front
    rw [show l = 1 from ite_eq_left ht]
    rfl
  · intro t ht
    rw [p₀, show Mask.cut 1 last t (pole t, -Slot.boost) = _ from ite_eq_left ht]
  · intro t ht
    have r : regular x t = Mask.cut 0.129 last t (H t) := congrArg (·.1.1) (n t)
    exact r.trans (ite_eq_left ⟨le_trans (by norm_num) ht.1, ht.2⟩)
  · exact fun t ht => (b t).trans (ite_eq_left ht)
  · exact fun t ht => (b t).trans (ite_eq_right (fun h => ht.2.not_ge h.1))
  · intro t _
    rw [hw, MCad.zero_apply]
  · intro t ht
    rw [p₀, Mask.cut, ite_eq_right (fun h => ht.2.not_ge h.1)]; rfl

/-- Column ingredients:
* `b'` time derivative of reference Main report.
* r parent clock correction (center shifts by `-r • boost`).
* h regular variation after removing clock.
* Y Main report variation after removing clock.
-/
structure Splits (v : Payload.X) (b' : Tape) (r : Hyper ℝ → 𝓡) (h : Ribbon)
    (Y : Tape) : Prop where
  placement : ∀ t ∈ cavity, PortObservation.placement v t = -(r t • Slot.boost)
  regular : ∀ t ∈ cavity, PortObservation.regular v t = h t + r t • Score.H' t
  report : ∀ t ∈ cavity, mainTape v t = Y t + r t • b' t
  pre : ∀ t ∈ Ico 0 1, mainTape v t = Y t ∧ beacon v t = 0

/-- Retime a history by `Age.dn`, reading parent values at child times. -/
abbrev child : Ribbon →L[𝓡] Ribbon :=
  MCad.retime 1 (Age.n ^ 2)⁻¹

def directK (h : Ribbon) (Y : Tape) : Ribbon :=
  child (down h + inside Y)

def directJ (v : Payload.X) (Y : Tape) : Ribbon :=
  up (beacon v) + outside Y + outside (sideTape v)

/-- Sharp claims on the residuals `k,j` (output variations minus direct).
Here `k₀` is *base* k output. -/
structure Residual (x : Dot Payload.X) (k₀ : Ribbon) (r : Hyper ℝ → 𝓡)
    (k j : Ribbon) : Prop where
  inward : ∀ t ∈ Age.life, ‖k t‖ ≤ stepFee 550 *
    max ‖(angles (note x.vel) (Age.dn t)).2‖
      (max ‖r (Age.dn t)‖ ‖childWarp x.vel t‖)
  cavity_out : ∀ t ∈ cavity,
    ‖j t‖ ≤ stepFee 550 * max ‖angles (note x.vel) t‖ ‖r t‖
  early_out : ∀ t ∈ Ico 0 1, ∀ L : ℝ, Aperture (mainTape x.val t) shell L →
    ‖j t‖ ≤ stepFee 500 * L * ‖angles (note x.vel) t‖
  /-- Primitive price when placement angle variation is zero.
  Track child accumulated excess z; the M pose does not vary,
  warp tracks z to error ε, mismatch is bounded δ. -/
  warp : ∀ δ ε : ℝ, (∀ t ∈ Ico 0 1, ‖k₀ t‖ ≤ δ) → ∀ z : MCad 𝓡,
    (∀ t ∈ Ico 0 1, ‖z t‖ ≤ 1) →
    (∀ t ∈ Ico 0 1, ∀ u ∈ Ico 0 1, ‖z t - z u‖ ≤ ‖t.col - u.col‖) →
    (∀ t ∈ Ico 0 1, ‖childWarp x.vel t - z t‖ ≤ ε) →
    (∀ t ∈ Ico 0 1, (angles (note x.vel) (Age.dn t)).2 = 0) →
    (∀ t ∈ Ico 0 1, r (Age.dn t) = z t / Nscl ^ 2) →
    MCad.IILe 0 1 k (max δ (stepFee 540 * ε))

/-- Sharp costs of residuals after extracting the direct terms,
and a primitive price for direct transfer. -/
class Sharp : Prop where
  residual {x y} (hxy : Readout x y) (hx : Straight x.val)
    {b' r h Y} (he : Exposure (mainTape x.val) b') (hs : Splits x.vel b' r h Y) :
    Residual x y.val.1 r (y.vel.1 - directK h Y) (y.vel.2 - directJ x.vel Y)
  /-- The regular transfer also respects primitive costs in cavity time. -/
  transfer (h : Ribbon) {C} (hh : MCad.IILe 1 Age.last h C) :
    MCad.IILe 1 Age.last (down h) (stepFee 500 * C)

omit [Score] in
theorem child_apply (v) (t) : child v t = v (Age.dn t) := by
  rw [child, MCad.retime_apply, max_eq_left (inv_pos.mpr Age.good.sq_pos).le, mul_comm]
  simp only [Age.dn, IV.Age.Clock.dn, div_eq_mul_inv]

end

/-!
## Smooth time-window passage through readings

Used for GT. The `quiet` condition below gets
the extra-small fee for the positive-order jets of moving coordinates;
this allows evaluating posed velocity reports taking only narrow
spatial jets.
-/

open ExchangeMoments

/-- Admission of pose data through GT. -/
structure Veil (a b : Hyper ℝ) (n : Note.X) (j : Ribbon) : Prop where
  pose : Silk a b rateGT (fun t => (angles n t, n.2.2.1 t))
  quiet : Calm a b (fun t => (angles n t, n.2.2.1 t))
  current : Silk a b rateGT n.1.1
  singular : Silk a b rateGT j

/-- Joint smoothness on the time window, at GT widths, of reported velocity. -/
def Sheer (a b : Hyper ℝ) (f : Tape) : Prop :=
  Warp a b rateGT widthGT (fun t => SolX.evalLift (f t))

class VeilLaw : Prop where
  shot {a b} (hab : Span a b) (hs : Ico a b ⊆ Age.life)
    {x} (hx : Ready x) (hv : Veil a b (note x) (beacon x)) (hm : Sheer a b (mainTape x)) :
    Silk a b rateGT (fun t => PortObservation.shot (focus x t))
  exterior {a b} (hab : Span a b) {f} (hf : Sheer a b f) :
    Silk a b rateGT (fun t => exterior (f t))

end StableCascade.PortObservation

end

end OAI.MathematicalPhysics.NavierStokes
