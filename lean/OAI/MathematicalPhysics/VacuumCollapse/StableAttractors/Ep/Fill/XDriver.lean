module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthExteriorStation
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondFoundryPeriod
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonScales
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPullDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# The exterior host-response iteration (EXLow)

Interface between

* **assembly**, which takes a trial slow host, runs its ribbons and emits
  an approximate metric whose residual, scaled, is slowly varying;
* **correction**, which applies the low solver at the station to improve
  the residual; also solves a forced linearized problem.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill

set_option autoImplicit false
open scoped Accelerate FastAdditive

open ER Cyl Set

abbrev Duo := Side → TenF

/-- A common two-cylinder host and its derivative-loss slope
(which can affect representative choices). -/
structure Trial where
  slope : ℝ
  g : ℋ Duo
deriving Inhabited

/-- Exterior assembler. The factor field accounts for converting
a normalized local residual to another choice of clock;
through the working zone it is close to 1 when metric and host are close. -/
structure Driver where
  origin : ℋ Duo
  emit : Trial → ℋ Duo
  factor : Trial → ℋ (Side → ScalF)
  pad : ℋ ℝ

/-- Compatible and time-periodic fields. -/
structure Cocycle (T : ℝ) (u : Duo) : Prop where
  periodic (s) : Periodic (u s) T
  overlap (s) : EqOn (u s) (pullTen (cross s) (u s.other)) over

variable [Epoch]

/-- Measure passage through either entrance, on the master (extended
inner) chart. For the second entrance we use a simple radial formula. -/
def gate [Cur] : Side → X 4 → ℝ
  | .inner => startX .inner
  | .outer => fun x => 200 * (rad x - 0.5)

/-- Vanishing of the inner field prior to the given gate level. -/
def Late [Cur] (s : Side) (a : ℝ) (u : Duo) : Prop :=
  ∀ x ∈ tube 1, gate s x < a → u .inner x = 0

namespace Driver

variable (D : Driver)

/-- A zone on which we keep the slow residual representation. -/
def field [Cur] (s : Side) : Set (X 4) :=
  zoneX s 0.5 (10 * D.pad)

def initial : Trial :=
  ⟨0.1 * hostX, D.origin⟩

def scaled [Cur] (w : Trial) (s : Side) : TenF :=
  fun x => D.factor w s x • (stationX s).F (D.emit w s) x

/-- Scaled source minus the bare host contribution. -/
def extra [Cur] (w : Trial) (s : Side) : TenF :=
  D.scaled w s - (stationX s).F (w.g s)

/-- Trial hosts at period `T`: small, late change to the initial
host in a (potentially increased) low band. -/
structure Eligible (T : ℋ ℝ) (w : Trial) : Prop where
  period : Ev (∃ n : ℕ, n > 0 ∧ T = n * Δ)
  budget : w.slope ∈ Icc (0.1 * hostX) σX
  cocycle : Ev (Cocycle T w.g)
  late : Ev (Late .inner 1 (w.g - D.origin))
  change (s : Side) : (View.all H _).Band 0 w.slope (-0.04) (w.g s - D.origin s)

/-- Emission estimates at a trial host. -/
structure Works (T : ℋ ℝ) (w : Trial) : Prop where
  periodic (s : Side) :
    Ev (PerX T (D.emit w s) ∧ Periodic (D.factor w s) T)
  smooth (s : Side) : Ev (COn ⊤ (D.emit w s) univ)
  band (s : Side) : (View.all H _).Band 0 5 0 (D.emit w s)
  close (s : Side) :
    (View.of H (D.field s)).Bd (-0.1) (D.emit w s - w.g s)
  overlap (s : Side) :
    (View.of H over).Null (D.emit w s - pullTen (cross s) (D.emit w s.other))
  ratio (s : Side) (x : ℋ (X 4)) : Ev (x ∈ D.field s) →
    H.g.Dom (D.factor w s x - 1) ‖D.emit w s x - w.g s x‖
  slow (s : Side) :
    (View.of H (D.field s)).Band 0 w.slope (-0.2) (D.extra w s)

/-- The assembly hypotheses for correction.

`origin` is an approximation to station with the EFill collar built
in, its emission already producing very small residual in that collar.
Key gain: the response of the extra forcing to a change in host costs
*less than* the host change. -/
structure Good : Prop where
  room : Cv D.pad 0 ∧ H.Mag 0 D.pad ∧ Ev (0 < D.pad)
  anchor : Ev (Cocycle Δ D.origin)
  band (s : Side) :
    (View.all H _).Band 0 (0.1 * hostX) 0 (D.origin s)
  near (s : Side) :
    (View.of H (tube 1)).Low 5 (-0.1) (D.origin s - station.g s)
  collar :
    (View.of H {x ∈ D.field .inner | startX .inner x ≤ 30}).Bd (-10000 * lowX)
      ((stationX .inner).F (D.emit D.initial .inner))
  works {T : ℋ ℝ} {w : Trial} : D.Eligible T w → D.Works T w
  response {T : ℋ ℝ} {w w' : Trial} (hw : D.Eligible T w) (hw' : D.Eligible T w')
      (c : ℝ) (hc : c ≤ -0.04) (hb : w.slope ≤ w'.slope)
      (step : ∀ s : Side, (View.all H _).Band 0 w'.slope c (w'.g s - w.g s)) :
    ∀ s : Side,
      (View.of H (D.field s)).Bd (c + 6) (D.emit w' s - D.emit w s) ∧
      (View.of H (D.field s)).Bd (c - 0.1) (D.extra w' s - D.extra w s)
  retarded {T : ℋ ℝ} {w w' : Trial} (hw : D.Eligible T w) (hw' : D.Eligible T w')
      (s : Side) (a a' : ℋ ℝ) (ha : Ev (1 ≤ a' ∧ a' ≤ a ∧ a ≤ 30))
      (gap : H.Lo 0 (a - a')) (h : Ev (Late s a (w'.g - w.g))) :
    (View.of H {x ∈ D.field .inner | gate s x ≤ a'}).Null
      (D.emit w' .inner - D.emit w .inner) ∧
    (View.of H {x ∈ D.field s | startX s x ≤ a'}).Null (D.emit w' s - D.emit w s)

/-- End result of the correction: a solution to high accuracy;
solver for a low forcing at the linearization about that solution
(subject to clearance). No linear solution *map* is required. -/
structure Winner (w : Trial) : Prop extends D.Eligible Δ w where
  full : w.slope = hostX
  collar : Ev (Late .inner 26 (w.g - D.origin))
  solves (s : Side) :
    (View.of H (zoneX s 0.8 D.pad)).Low lowX (-(lowX : ℝ)) ((stationX s).F (D.emit w s))
  /-- Low exterior solve for clear sources. -/
  linear (s : Side) (T : ℋ ℝ)
      (period : Ev (∃ n : ℕ, T = n * Δ ∧ 1 ≤ T ∧ T ≤ H.val))
      (a : ℋ ℝ) (ha : Ev (3 < a)) (lo : H.Lo 0 (a - 3))
      (f : ℋ TenF) (c : ℝ)
      (band : (View.all H _).Band 0 (σX / 10) c f)
      (start : Ev (PerX T f ∧ StartsX s a f))
      (clear : ∀ x : ℋ (X 4), Ev (x ∈ D.field s) → Ev (f x ≠ 0) →
        H.Negl (D.emit w s x - w.g s x)) :
    ∃ u : ℋ TenF,
      Ev (COn ⊤ u univ ∧ PerX T u ∧ StartsX s 3 u) ∧
      (View.all H _).Band 0 5 (c + 10) u ∧
      (View.of H (zoneX s 2 widthX)).Low vacX (c - vacX)
        ((stationX s).linF (D.emit w s) u - f)

end Driver

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill
