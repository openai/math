module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthMark
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHTape

/-!
# Mark variation data

Domain and convergence hypotheses for varying marks (`VariationAPI`).
Also, the mark right-hand side as a function of the metric tape,
to vary as a finite-dimensional observable (`Screen`).
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

set_option autoImplicit false

open Ray

/-- A convenient metric neighborhood for marking. -/
structure MarkDomain (g : GField) (L : ℝ) : Prop where
  pos : 0 < L
  periodic : Periodic g L
  good : ∀ x ∈ tube 0.3, TemporalAt 3 g x

def Mark.init (m : Mark) : Rates × Squad := (m.v, m.a 0)

/-- Jet convergence on the marking neighborhood. -/
def MarkCv (k : ℕ∞) (g : ℋ GField) (g₀ : GField) :=
  ∀ (x : ℋ (X 4)) y, Cv x y → Ev (x ∈ tube 0.3) → CvJet k g x g₀ y

/-- Comparing marked metrics. Initial-state convergence suffices. -/
structure MarkNear (L : ℝ) (g : ℋ GField) (m : ℋ Mark)
    (g₀ : GField) (m₀ : Mark) : Prop where
  domain₀ : MarkDomain g₀ L
  domain : Ev (MarkDomain g L)
  metric : MarkCv 3 g g₀
  mark₀ : IsMark g₀ L m₀
  mark : Ev (IsMark g L m)
  init : Cv m.init m₀.init

/-! Tape formulas on an open set (no symmetry needed nearby). -/

def HamOK (g : Mat 4) (p : X 3) :=
  CAt 2 (fun q => ham q.1 0 q.2) (g, p)

namespace Screen

def hamDiff (g : Mat 4) (p : X 3) :=
  fderiv ℝ (fun q => ham q.1 0 q.2) (g, p)

def dx (g : Mat 4) (p : X 3) : X 3 :=
  fun i => hamDiff g p (0, Pi.single i 1)

def dp (g : Mat 4) (p : X 3) (d : Arr3 4) : X 3 :=
  fun i => - hamDiff g p (d i.succ, 0)

def conn (g : Mat 4) (d : Arr3 4) : Arr3 4 :=
  fun k i j => ∑ l, g.inv k l * (d i j l + d j i l - d l i j) / 2

def rate (g : Mat 4) (p : X 3) (d : Arr3 4) :=
  let Y := screen p 0
  let DY := fderiv ℝ (fun q => screen q 0) p (dp g p d) +
    fun i => (conn g d i).bil (X.cons 1 (dx g p)) Y
  (- g.bil (screenZ g p) DY) / Real.sqrt (g.bil Y Y)

end Screen

/-- Coefficient of metric derivatives in `spin` (`spin_eq_coeff`). -/
def spinCoeff (g : Mat 4) (p : X 3) : Arr3 4 →L[ℝ] ℝ :=
  fderiv ℝ (Screen.rate g p) 0

abbrev MetricTape (n : ℕ) := Tape (Fin 4) (Mat 4) n

def spinTape (J : MetricTape 1) (p : X 3) : ℝ :=
  Screen.rate J.value p (fun i => (J.slice i).value)

def driveTape (J : MetricTape 1) (p : X 3) (κ : ℝ) : Phase 3 :=
  (Screen.dx J.value p,
    Screen.dp J.value p (fun i => (J.slice i).value) + κ • p)

/-- Linearization of `drive` in phase; uses spatial
derivatives of the metric 1-jet. -/
def driveDiffTape (J : MetricTape 2) (p : X 3) (κ : ℝ) (w : Phase 3) : Phase 3 :=
  fderiv ℝ (fun q => driveTape q.1 q.2.1 q.2.2)
    (J.trunc (show 1 ≤ 2 by decide), p, κ)
    (∑ i, event 0 w i • J.slice i, w.2, 0)

/-- Right-hand side at metric jet taken at the mark event. -/
def Squad.fieldTape (J : MetricTape 2) (v : Rates) (a : Squad) : Squad :=
  let J' := J.trunc (show 1 ≤ 2 by decide)
  (driveTape J' a.1.2 v.κ,
    fun i => driveDiffTape J a.1.2 v.κ (a.2.1 i) - (v.b i) • (a.2.1 i),
    spinTape J' a.1.2 - v.ω)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl
