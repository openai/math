module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Solver
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Bridge.Statement
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.MemoryGeometry.Studio
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Glass.ViscosityDetectorWithOneIngress


open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

/-!
## Minus chamber layout

The minus entry slip specifies the receiver configuration
from Studio (including journey finish positions). In particular,
use the full intermediate pad cube (not just occupied positions).

For departure: sign packets with fee involving the visibility τ;
service fee on other lanes.
-/

namespace StableCascade.MemoryGeometry

open LocalizedVorticity Bridge

abbrev Root.exitRad (x : Root) := x.N ^ (0.23 : ℝ)

namespace Studio

variable {d : Dim} (T : Studio d)

abbrev slip : Slip (d.Cargo .late) (d.cell .sign) where
  Em := T.x.Em
  Ei := T.x.Ei
  n := T.x.n
  τ := T.x.τ
  T := T.x.gift
  W := T.x.W
  p := T.x.recipient
  cargo := fun i => T.finish .late (.inr i)
  spent := T.spent
  dest := T.ain .late

abbrev Pad := T.slip.Pad (T.caps .late)

abbrev mid := T.slip.mid (T.caps .late)

abbrev ingress : Board (d.Port .late) := T.slip.start (T.caps .late)
abbrev pad : Board T.Pad := T.slip.award (T.caps .late)

def signFee := T.x.τ * ((T.caps .late).cell T.x.Em).unit

def signExit :=
  ((T.caps .late).cell T.x.Em).board T.sign T.signFee T.x.exitRad

def cornExit :=
  ((T.caps .late).cell T.x.Em).board T.corn ((T.caps .late).fee T.x.Em) T.x.exitRad

def exit : Board d.Husk := T.signExit.sum T.cornExit

end Studio
end StableCascade.MemoryGeometry

namespace StableCascade.Cabin

open MemoryGeometry Analysis.AsymptoticField
open LocalizedVorticity SDK
open Set Metric
open scoped FastVector

variable {d : Dim}

abbrev price (c : Caps) := c.u 3100
abbrev cost (c : Caps) := c.u 95000
abbrev capacity (c : Caps) := c.u 50

/-- Order range for the extra bills here. -/
abbrev reach (c : Caps) := Icc 2 c.depth
abbrev beat (c : Caps) := Icc 1 (c.high ^ (0.2 : ℝ))

abbrev Tape := ℝ → VF

/-! ## Entry -/

/-- Entry solver. Its `Tip` includes encoding profiles.
* `survey`: through-carrier readings for the cargo.
* `busy`: reading of a single unknown input, at the activity port.
* `act`: emission, controlled by that single scalar.
* `gain`: for reading the signal of that emission.
-/
structure Arch (d : Dim) extends Book.Tip (d.Cargo .early) where
  survey : Env → Tape → Bridge.Survey (d.Cargo .early)
  busy : Env → Bridge.Survey Unit
  act : Env → ℂ → Tape
  gain : ℝ

namespace Arch

abbrev start : ℝ := 0.130
abbrev stop : ℝ := 0.147

abbrev epoch : Set ℝ := Ico 0.13425 Glass.stop
abbrev rise : Set ℝ := Ico start 0.135

variable (T : Studio d)
local notation "c" => T.caps ResponseSwitch.Phase.early
local notation "E" => T.x.Eo

abbrev emission (D : Arch d) (e : Env) (f : VF) :=
  D.act e (D.busy e () f)

def inlet :=
  ((c).cell T.x.Em).board (T.finish .early) ((c).fee T.x.Em) (Bridge.entry T.x.N)

/-- Cheap control of measurements on a cell. Arrival radius still set
by the *minus* spacing but read-error using the *main* spacing. -/
structure Measurement {ι : Type} (w : Bridge.Survey ι) : Prop where
  linear : Bridge.Linear (Bridge.entry T.x.N) w
  bound {f A} : IsPacket (Bridge.entry T.x.N) f → SupLe f A →
    ∀ i, ‖w i f‖ ≤ T.x.n ^ (0.002 : ℝ) * A
  near {f A} : IsPacket (Bridge.entry T.x.N) f → SupLe f A →
    ∀ i, ‖w i f - Bridge.response (dipole f)‖ ≤
      (c).N ^ (-0.9 : ℝ) * (A + ‖dipole f‖)

structure Event (S : MotionSchedule) (e : Env) (b : ℂ) (g : ℝ) (J : Tape) : Prop
    extends Radiant.Plain c E S e J where
  off (t : ℝ) : t ∉ Ico Glass.start Glass.stop → J t = 0
  pace {k B} : k ∈ reach c → B ∈ beat c → Pace S.I k B e.w →
    Pace S.I k (((c).tax k) ^ 100 * B) J
  /-- Sharp readings for a test one-form even independent of settlement. -/
  sticker {φ} : Glass.Coupon c φ →
    Glass.Reading c E e b (Glass.readout T.x.L g φ J)

structure Charter (D : Arch d) : Prop extends Book.Polished c E D.toTip where
  inlet_ok : (inlet T).OK c
  paid : Book.Paid c (T.seat .early) start stop D.score
  survey {e q} : (c).Mild E D.score.I e → (c).Proxy D.score.I q →
    Measurement T (D.survey e q)
  busy {e} : (c).Mild E D.score.I e → Measurement T (D.busy e)
  gain : D.gain ∈ Icc ((c).V ^ (0.9999 : ℝ)) ((c).V ^ (1.0001 : ℝ))
  event {e b} : (c).Mild E D.score.I e → ‖b‖ ≤ 3 →
    Event T D.score e b D.gain (D.act e b)
  /-- Given just the busy scalar, emission forgets pre-epoch weather.
  (For profile erasure behind this, see `point_local` in Arch.) -/
  act_local {e g} : Env.Agrees epoch e g → D.act e = D.act g
  busy_local {e g} : Env.Agrees rise e g → D.busy e = D.busy g
  test_busy {m e} : TestEnv m D.score.I e →
    (∀ z ∈ disk, (c).Mild E D.score.I (e z)) →
    Bridge.Tested (Bridge.entry T.x.N) m (fun z => D.busy (e z))
  test_act {m e b} : TestEnv m D.score.I e → Test m b →
    (∀ z ∈ disk, (c).Mild E D.score.I (e z)) →
    (∀ z ∈ disk, ‖b z‖ ≤ 3) →
    TestTape m univ (fun z => D.act (e z) (b z))
  test_survey {m e q} : TestEnv m D.score.I e → TestTape m D.score.I q →
    (∀ z ∈ disk, (c).Mild E D.score.I (e z)) →
    (∀ z ∈ disk, (c).Proxy D.score.I (q z)) →
    Bridge.Tested (Bridge.entry T.x.N) m (fun z => D.survey (e z) (q z))
  shadow {e q x} :
    (c).Mild E D.score.I e → (c).Proxy D.score.I q →
    (inlet T).Has x → (∀ i, SupLe (x i) (capacity c)) → ‖D.busy e () (x (.inl ()))‖ ≤ 3 →
    let J := D.emission e (x (.inl ()))
    EqOn q ((c).proxyOf J) D.score.J →
    Shadow c D.score (inlet T) ((c).cut E (T.ain .early)) e x
      (Book.encode (D.profile e) (fun i => D.survey e q i (x (.inr i))))
      J (price c) (cost c)

end Arch

/-! ## Coat -/

open Bridge

def skew : Fin 3 → R3 :=
  ![0, Mag.offset • unitVec 0, Mag.offset • unitVec 1]

theorem skew_bound (i) : ‖skew i‖ ≤ Mag.offset := by
  have := (Mag.offset_mem).1.le
  fin_cases i <;> simp [skew, norm_smul, abs_of_nonneg this, this]

def tilt (T : Studio d) : d.Corn → R3 :=
  Sum.elim (fun i => skew (T.scan i)) (fun _ => 0)

theorem tilt_bound (T : Studio d) (i) : ‖tilt T i‖ ≤ Mag.offset :=
  match i with
  | .inl _ => skew_bound _
  | .inr _ => by simpa [tilt] using (Mag.offset_mem).1.le

abbrev Sign (d : Dim) := d.cell .sign

structure Glow (d : Dim) where
  J : Tape
  sign : Sign d → VF

/-- Coat solver. For incoming profiles:
* `pilot`: passive outputs on corn channels, apart from payload.
* `launch` at `β`: emission and sign outputs if active
  (`β = τ`), with a dark calibration mode (`β = 0`).
-/
structure Cape (d : Dim) where
  score : MotionSchedule
  launch : Env → (d.Husk → VF) → ℂ → (Sign d → ℂ) → Glow d
  pilot : Env → (d.Husk → VF) → Tape → d.Corn → VF

namespace Cape

/-- Sign-channel pilot (available at invisibility). -/
abbrev primary (D : Cape d) (e : Env) (f : d.Husk → VF) :=
  (D.launch e f 0 1).sign

abbrev start : ℝ := 0.042
abbrev stop : ℝ := 0.055

variable (T : Studio d)
local notation "c" => T.caps ResponseSwitch.Phase.late
local notation "E" => T.x.Em

/-- High-weather criterion for sharp calibration and bills.
Through `k + 2` because of heating and the final storage. -/
structure Dear (S : MotionSchedule) (w : Tape) (k : ℕ) : Prop where
  lo : 2 ≤ k
  hi : k + 2 ≤ (c).depth
  jet (t) : t ∈ S.I →
    JetBoundOn (k + 2) 2 (E ^ (-70 : ℝ)) (w t) univ (E ^ (-0.1 : ℝ) / (c).V)

abbrev fee (k : ℕ) (B : ℝ) := (c).tax k ^ 100 * B

abbrev window := E ^ (1e-12 : ℝ)

structure Relit (S : MotionSchedule) (e : Env) (β : ℂ) (g : Glow d) : Prop
    extends Radiant c E S e g.J where
  start : g.J S.a = 0
  finish : SupLe (g.J S.b - T.signExit.load c (fun _ => β / T.x.τ) g.sign) (c).D⁻¹
  dark : β = 0 → g.J = 0
  has : T.signExit.Has g.sign
  sup (i) : SupLe (g.sign i) E
  pace {k B} : k ∈ reach c → B ∈ beat c → Pace S.I k B e.w →
    Pace S.I k (fee T k B) g.J
  silky {k B} : k ∈ reach c → B ∈ beat c → Pace S.I k B e.w →
    ∀ i, Silky k 0.7 (fee T k B) (g.sign i)

structure Sharp (k : ℕ) (m : C3) (z : R3) (f : VF) : Prop
    extends Mag.Close m z f (Mag.cost (c).N) where
  jets : Jets k ((c).N ^ (0.014 : ℝ)) f

structure Rested (S : MotionSchedule) (e : Env) (q : Tape) (p : d.Corn → VF) : Prop where
  has : T.cornExit.Has p
  sup (i) : SupLe (p i) ((c).N ^ (0.002 : ℝ))
  silky {k B} : k ∈ reach c → B ∈ beat c → Pace S.I k B e.w → Pace S.I k B q →
    ∀ i, Silky k 0.7 (fee T k B) (p i)
  sharp {k} : Dear T S e.w k → Dear T S q k →
    ∀ i, Sharp T k (unitVec 0) (tilt T i) (p i)

structure Arranged (S : MotionSchedule) (e : Env) (f : d.Husk → VF) : Prop where
  mild : (c).Mild E S.I e
  profiles : (c).Profiles E f

/-- Re-encoding exit payloads (active and passive). -/
abbrev cover (g : Glow d) (p : d.Corn → VF) (v : d.Corn → ℂ) : d.Husk → VF :=
  Sum.elim g.sign (Book.encode p v)

structure Charter (D : Cape d) : Prop where
  paid : Book.Paid c (T.seat .late) start stop D.score
  glow {e f β η} : Arranged T D.score e f → ‖β‖ ≤ 1 → (∀ i, ‖η i‖ ≤ window T) →
    Relit T D.score e β (D.launch e f β η)
  rested {e f q} : Arranged T D.score e f → (c).Proxy D.score.I q →
    Rested T D.score e q (D.pilot e f q)
  lane {e f η} : Arranged T D.score e f → (∀ i, ‖η i‖ ≤ window T) →
    ∀ i, (D.launch e f 0 η).sign i = η i • D.primary e f i
  sharp {e f k} : Arranged T D.score e f → Dear T D.score e.w k →
    ∀ i, Sharp T k (unitVec i.1) 0 (D.primary e f i)
  test_glow {m e} {f : ℂ → d.Husk → VF} {β} {η : ℂ → Sign d → ℂ} :
    TestEnv m D.score.I e → (∀ i, TestVF m (fun z => f z i)) →
    Test m β → (∀ i, Test m (fun z => η z i)) →
    (∀ z ∈ disk, Arranged T D.score (e z) (f z)) →
    (∀ z ∈ disk, ‖β z‖ ≤ 1) → (∀ z ∈ disk, ∀ i, ‖η z i‖ ≤ window T) →
    let g z := D.launch (e z) (f z) (β z) (η z)
    TestTape m univ (fun z => (g z).J) ∧ ∀ i, TestVF m (fun z => (g z).sign i)
  test_pilot {m e} {f : ℂ → d.Husk → VF} {q} :
    TestEnv m D.score.I e → (∀ i, TestVF m (fun z => f z i)) →
    TestTape m D.score.I q →
    (∀ z ∈ disk, Arranged T D.score (e z) (f z)) →
    (∀ z ∈ disk, (c).Proxy D.score.I (q z)) →
    ∀ i, TestVF m (fun z => D.pilot (e z) (f z) (q z) i)
  shadow {e f q η v} :
    Arranged T D.score e f → (c).Proxy D.score.I q →
    (∀ i, ‖η i‖ ≤ window T) → (∀ i, ‖v i‖ ≤ capacity c) →
    let g := D.launch e f T.x.τ η
    EqOn q ((c).proxyOf g.J) D.score.J →
    Shadow c D.score ((c).cut E T.husk) T.exit e
      (Book.encode f (Sum.elim η v)) (cover g (D.pilot e f q) v) g.J
      (price c) (cost c) (Dress c D.score)
  exit_ok : T.exit.OK c
  exit_apart : T.exit.Apart

end Cape

/-! ## Minus entrance -/

abbrev Door (d : Dim) := Voucher (d.Cargo .late) (Sign d)

namespace Door

abbrev start : ℝ := 0.020
abbrev mid : ℝ := 0.027
abbrev stop : ℝ := 0.030

variable (T : Studio d)
local notation "c" => T.caps ResponseSwitch.Phase.late

structure Charter (D : Door d) : Prop extends Awards c T.slip D where
  paidA : Book.Paid c (c).pay.seat start mid D.scoreA
  paidB : Book.Paid c (T.seat .late) mid stop D.scoreB

end Door

instance : Inhabited (Arch d) := ⟨⟨⟨⟨0, 0, 0⟩, 0⟩, 0, 0, 0, 0⟩⟩

instance : Inhabited (Cape d) :=
  ⟨⟨⟨0, 0, 0⟩, fun _ _ _ _ => ⟨0, 0⟩, 0⟩⟩

class Granted [Scale] [Params] [Width] [Rental] [Roster] [Fleet] : Prop where
  arch : Ev i, ∃ D, Arch.Charter (Studio.current i) D
  door : Ev i, ∃ D, Door.Charter (Studio.current i) D
  cape : Ev i, ∃ D, Cape.Charter (Studio.current i) D

end StableCascade.Cabin

end

end OAI.MathematicalPhysics.NavierStokes
