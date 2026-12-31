module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendFlash
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentSight
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.FifthIncidentPullTen
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentLine
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthScreenDrive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthScatterPrintedLaw
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Flash signal and its table

Response of a single beam to a test profile. The inputs here underlie
`printFace` and `dFace` (tables of `Fifth.Incident.Face`).
In particular we make the centering explicit:
test on fixed glyphs, not on monomials varying with output point.
This ensures the coefficient fields have actual symbol regularity,
even though our test operator is linear only modulo negligible fields.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Incident

set_option autoImplicit false

open Fifth Fifth.Canon

def cutoffBump : ContDiffBump (0 : X 3) := ⟨1, 2, by norm_num, by norm_num⟩

def cutoff (y : X 3) : ℂ := cutoffBump y

abbrev Switch (n : ℕ) := Fin n → Bool

def fac (n : ℕ) : ℂ := (n.factorial : ℂ)⁻¹

/-- Fixed tests in the expansion of `cutoff y * (y-Y)^α / n!`. -/
def test {n : ℕ} (α : Word n) (w : Switch n) (Y : X 3) : ℂ :=
  cutoff Y * ∏ i, if w i then (Y (α i) : ℂ) else 1

def weight {n : ℕ} (α : Word n) (w : Switch n) (Y : X 3) : ℂ :=
  fac n * ∏ i, if w i then 1 else -(Y (α i) : ℂ)

/-- A printing row, epoch and state. -/
structure Lamp where
  f : Fibre
  fast : Bool
  k : ℤ
  v : Low

namespace Lamp

variable [Epoch] [Cur] (u : Lamp)

def trace (J : Glyph) : Profile :=
  flash u.v u.f u.fast u.k J

abbrev drive : Profile := flashDrive u.v u.f u.fast u.k

abbrev last : Cell := Cell.print u.f.sender u.k

abbrev φ := fromPrint u.f.sender u.k

def emit (J : Glyph) : X 4 → ER.Ten ℂ :=
  u.last.response u.v.lf u.f.gate 1 (u.trace J)

/-- Centered response to the positive flash with glyph J, stripped of carrier phase. -/
def out (J : Glyph) : X 4 → ER.Ten ℂ :=
  ER.pullTenℂ u.φ (u.emit J)

/-- The ‘reading’: value and first derivatives. -/
def observe (J : Glyph) : X 4 → FaceJet :=
  faceJet (u.out J)

/-- Table coefficients: test on centered monomials / n!, using fixed tests. -/
def coef : FaceCoef :=
  fun _ α x => ∑ w, weight α w (printY u.f x) • u.observe (test α w) x

end Lamp

variable [Epoch] [Cur]

/-- Helicity frame used for a beam, transported from epoch zero. -/
def frame (f : Fibre) : PolFrame :=
  let φ := fromPrint f.sender 0
  let A x := (jac φ x).inv
  let E := printFrameAt f.port 0
  ⟨fun x => (A x).mv (E.n (φ x)), fun x i => (A x).mv (E.e (φ x) i)⟩

def calLow (a : Bool) : Low := (0, if a then tplDrive else 0)

def cal (k : ℤ) (f : Fibre) (fast : Bool) : Lamp :=
  ⟨f, fast, k, calLow f.sender⟩

def probe (k : ℤ) (f : Fibre) (e : LF) : Lamp :=
  ⟨f, true, k, (e, 0)⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Incident
