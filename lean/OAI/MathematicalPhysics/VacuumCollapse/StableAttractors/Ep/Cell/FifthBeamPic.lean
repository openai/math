module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell.FifthBeamFoundationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamTransfer
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthPelInstall
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.WKB.Defs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Carrier

/-!
# Iteration behind the cell solver

Internal to Beam.
This file defines the Picard map and saturated limit used by Core.
The bounds and proof of convergence in powers are in subsequent files.

A state stores actual and comparison entries: envelope fields at high
charges (displacements), at the low charge an effective source for
the low equation. Also a low "driver" field for the parametrix.
All stored in unnormalized physical units, but against the leading
transport / elliptic operators with estimates in scaled units.

The two normalizations:
* Raw solves use scale K (full carrier oscillation).
* Driver update uses a much lower scale (envelope oscillation only),
  to gain on undifferentiated displacement terms.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell

set_option autoImplicit false
noncomputable section
@[expose] public section

open Fifth ER Fourth
open Far (Charge)

/-- Scalar multiplier. -/
def dmul (g : Charge → X 4 → ℂ) (v : Entry) : Entry :=
  fun q x => g q x • v q x

variable [Epoch]

section
variable [Cur]

/-! Wave polynomial after conjugation: terms by modulation order. -/

def slow (v : Entry) : Entry := fun q => L0 (v q)

def drift (v : Entry) : Entry :=
  fun q => Complex.I • WKB.T bgWave (carrier.phase q) (v q)

def characteristic (q : Charge) : X 4 → ℝ :=
  WKB.eik 1 bgWave (carrier.phase q)

/-- Lower-order terms of the raw linearization. -/
def trailing (v : Entry) : Entry
  | .lf => 0
  | .harm p n => slow v (.harm p n)
  | .mixed a w => slow v (.mixed a w) + drift v (.mixed a w)

def principalPart (v : Entry) : Entry :=
  dmul (fun q x => -↑(characteristic q x)) v

/-- Leading terms. Identity on the low source, principal multiplication
on mixed charges. On harmonic charges include both the principal
term and transport term (reduce together to ray transport on support). -/
def leading (v : Entry) : Entry
  | .lf => v .lf
  | .harm p n => drift v (.harm p n) + principalPart v (.harm p n)
  | .mixed a w => principalPart v (.mixed a w)

def soft (x : ℝ) : ℝ :=
  x⁻¹ * Real.smoothTransition (x^2 - 1)

/-- Inversion multipliers. Use a clipped reciprocal through any
forbidden degeneracies of mixed characteristics off support. -/
def direct : Charge → X 4 → ℂ
  | .lf => 1
  | .harm .. => 0
  | .mixed a w => fun x => -↑(soft (characteristic (.mixed a w) x))

/-- Factor converting clock transport to wave residual. -/
def intensity (c : Cell) (p : Port) (n : ℤ) (x : X 4) : ℂ :=
  Complex.I * (↑(n * K.val) : ℂ) * (c.tube p).bulk g0 ((c.tube p).back x)

open Classical in
def forced (c : Cell) : Charge → X 4 → ℂ
  | .harm p n => if c.Has p then fun x => (intensity c p n x)⁻¹ else 0
  | _ => 0

/-- Solve for `leading` given forcing and feed. Direct inversion
on low and mixed slots; transport primitive plus homogeneous propagation
on harmonic slots. Tested for suitable inputs and only on cell view. -/
def leadingSolve (c : Cell) (u : Feed) (F : Entry) : Entry :=
  dmul direct F + (c.primitive (dmul (forced c) F) + c.liftIn u)

/-! ## Nonlinear remainder -/

/-- Complex jet on charges, differentiating through the carrier. -/
def jetH (v : Entry) (q : Charge) (x : X 4) : Inp ℂ :=
  Inp.mk (v q x)
    (fun i => carrier.diff i v q x)
    (fun i j => carrier.diff i (carrier.diff j v) q x)
    0

def denRecip : X 4 → ℂ :=
  fun x => (baseInp x).den⁻¹

/-- Error term after realization (equation
`L0 H + Q + post s f D H Q = 0`, `s` inverse scale). -/
def post (s : ℂ) (f : LF) (D H Q : CTenF) : CTenF :=
  (s^2)⁻¹ • (fun x =>
    Rem.err (scaledJet s baseInp x) (denRecip x)
      (scaledJet s (jetF f D) x) (scaledJet s (jetC H) x)
      ((s^2 • Q) x))

/-- Its carrier version (in radiation update; scale K). -/
def pre (f : LF) (D : CTenF) (v : Entry) : Entry :=
  let s := defl 1
  (s^2)⁻¹ • carrier.errN K.val
    (carrier.pure (scaledJet s baseInp))
    (carrier.pure denRecip)
    (carrier.pure (scaledJet s (jetF f D)))
    (fun q => scaledJet s (jetH v.high q))
    (carrier.pure (s^2 • v.low))

def forcing (f : LF) (D : CTenF) (v : Entry) : Entry :=
  -(trailing v + pre f D v)

/-- Radiation update, with low correction `D` and old field `v`. -/
def update (c : Cell) (u : Feed) (f : LF) (D : CTenF) (v : Entry) : Entry :=
  c.leadingSolve u (forcing f D v)

end

/-! ## Driver and full iteration -/

abbrev Stage := Entry × Entry × CTenF
abbrev Stage.act (s : Stage) := s.1
abbrev Stage.cmp (s : Stage) := s.2.1
abbrev Stage.R (s : Stage) := s.2.2

/-- Difference of low source channels. -/
def Stage.delta (s : Stage) : CTenF :=
  s.act.low - s.cmp.low

section
variable [Cur]

def correction (c : Cell) (r : CTenF) : CTenF :=
  c.elPi .W r

def filtered (c : Cell) (r : CTenF) : CTenF :=
  c.elPi .S r

def leftover (c : Cell) (r : CTenF) : CTenF :=
  r - c.filtered r

def defect (c : Cell) (r : CTenF) : CTenF :=
  L0 (c.correction r) - c.filtered r

/-- Driver update from difference of low sources and old driver. -/
def updateLow (c : Cell) (f : LF) (d r : CTenF) : CTenF :=
  d - c.defect r -
    post (defl 0.06) f 0 (c.correction r) (c.leftover r - d)

/-- Joint Picard update (simultaneous). -/
def pic (c : Cell) (f : LF) (u v : Feed) (s : Stage) : Stage :=
  (c.update u f (c.correction s.R) s.act,
   c.update v f 0 s.cmp,
   c.updateLow f s.delta s.R)

def iter (c : Cell) (f : LF) (u v : Feed) (n : ℕ) :=
  (c.pic f u v)^[n] 0

/-- Output channels of a stage. -/
def page (c : Cell) (s : Stage) : Page
  | .act => s.act
  | .cmp => s.cmp
  | .bound => carrier.pure (c.correction s.R)
  | .driver => carrier.pure s.R
  | .rem => carrier.pure (c.leftover s.R)

theorem pure_low (g : CTenF) : Entry.low (carrier.pure g) = g :=
  carrier.pure_lf _

theorem pure_high (g : CTenF) : Entry.high (carrier.pure g) = 0 := by
  funext q
  unfold Entry.high
  split
  · rfl
  · exact carrier.pure_eq_zero _ ‹_›

variable (c : Cell) (s : Stage)

theorem page_bound : (c.page s .bound).low = c.correction s.R := pure_low _
theorem page_driver : (c.page s .driver).low = s.R := pure_low _
theorem page_rem : (c.page s .rem).low = c.leftover s.R := pure_low _

theorem page_high {i : FieldTag} (hi : i.lowOnly) : (c.page s i).high = 0 := by
  cases i <;> first | exact hi.elim | exact pure_high _

end

/-! ## Saturated choice -/

/-- Geometric convergence with rate z (gain-weighted,
matching envelopes to all orders). -/
def Series (c : ℋ Cell) (d b : ℝ) (f : ℋ (ℕ → CTenF)) (g : ℋ CTenF) : Prop :=
  ∀ n : ℕ, (viewGain c).Band 0 d (b - n*z) (g - f n)

/-- Arbitrary selector converging when the iteration does. -/
def pick : ℋ (Cell × (ℕ → CTenF) → CTenF) :=
  @Classical.epsilon _ _ fun u : ℋ (Cell × (ℕ → CTenF) → CTenF) =>
    ∀ p : ℋ (Cell × (ℕ → CTenF)), (∃ g : ℋ CTenF, Series p.1 0.051 0 p.2 g) →
      Series p.1 0.051 0 p.2 (u p)

variable [Cur]

/-- Limit by coordinates. -/
def limit (c : Cell) (s : ℕ → Stage) : Stage :=
  (fun q => pick (c, fun n => (s n).act q),
   fun q => pick (c, fun n => (s n).cmp q),
   pick (c, fun n => (s n).R))

/-- Result of joint iteration. -/
def last (c : Cell) (f : LF) (u v : Feed) : Stage :=
  c.limit (c.iter f u v)

variable (c : Cell) (f : LF) (u v : Feed)

theorem iter_zero : c.iter f u v 0 = 0 := rfl

theorem iter_succ (n : ℕ) :
    c.iter f u v (n+1) = c.pic f u v (c.iter f u v n) :=
  Function.iterate_succ_apply' ..

theorem iter_cmp (n : ℕ) :
    (c.iter f u v n).cmp = (c.iter f v v n).cmp := by
  induction n with
  | zero => simp only [iter_zero]
  | succ n ih =>
    rw [iter_succ, iter_succ]
    exact congrArg (c.update v f 0) ih

theorem last_cmp : (c.last f u v).cmp = (c.last f v v).cmp := by
  funext q
  change pick (c, fun n => (c.iter f u v n).cmp q) = _
  rw [show (fun n => (c.iter f u v n).cmp q) = (fun n => (c.iter f v v n).cmp q)
      from funext fun n => congrFun (iter_cmp c f u v n) q]
  rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell
