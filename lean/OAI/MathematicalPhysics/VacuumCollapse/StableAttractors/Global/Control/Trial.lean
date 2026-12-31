-- Paper V (rank ≥ 2 per time).
module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGeodesicCoord
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzFrame
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorPull4
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Crossing experiment interface

A trial is a family of candidate extensions in a coordinate chart.
Its essential property is a rank lower bound: two independent variations
of tidal readings per observation time.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Control

set_option autoImplicit false
open scoped Accelerate FastAdditive
open Set

section Flight

variable (G : X 4 → Mat 4) (W : Set (X 4)) (x : X 4) (F : Mat 4) (t : ℝ)

/-- A geodesic carrying the frame F from parameter 0 to t, inside W.
The zeroth column is also the velocity. -/
structure Carries (γ : ℝ → X 4) (E : ℝ → Mat 4) : Prop where
  start : γ 0 = x
  frame : E 0 = F
  mem : MapsTo γ (uIcc 0 t) W
  geodesic : Coord.Geodesic G γ (fun s => (E s).col 0) (uIcc 0 t)
  parallel : ∀ i, Coord.Parallel G γ (fun s => (E s).col 0) (fun s => (E s).col i) (uIcc 0 t)

/-- Can fly to parameter t. -/
def Travels : Prop := ∃ γ E, Carries G W x F t γ E

/-- The tidal matrix, keeping also the zeroth row/column. -/
def reading : Mat 4 := fun i j => (riem G x).pull F 0 i 0 j

/-- Tidal measurement in transported frame (meaningful where travel is defined). -/
def tidal : Mat 4 :=
  Classical.epsilon fun M => ∃ γ E, Carries G W x F t γ E ∧ reading G (γ t) (E t) = M

end Flight

/-- A regular family of metric charts, parametrized on an open Banach ball or
more generally any nonempty open set. Here we only impose conditions needed to
make `tidal` jointly continuously differentiable on its domain. -/
structure Family where
  P : Type
  [add : NormedAddCommGroup P]
  [moduleP : NormedSpace ℝ P]
  [complete : CompleteSpace P]
  U : Set P
  W : Set (X 4)
  g : P → X 4 → Mat 4
  openU : IsOpen U
  openW : IsOpen W
  nonempty : U.Nonempty
  regΓ : COn 1 (fun z : P × X 4 => christ (g z.1) z.2) (U ×ˢ W)
  regR : COn 1 (fun z : P × X 4 => riem (g z.1) z.2) (U ×ˢ W)

attribute [instance] Family.add Family.moduleP Family.complete

namespace Family
variable (B : Family)

abbrev Goes (p : B.P) (x : X 4) (F : Mat 4) (t : ℝ) : Prop :=
  Travels (B.g p) B.W x F t

abbrev readout (p : B.P) (x : X 4) (F : Mat 4) (t : ℝ) : Mat 4 :=
  tidal (B.g p) B.W x F t

def domain : Set (B.P × X 4 × Mat 4 × ℝ) :=
  {z | z.1 ∈ B.U ∧ B.Goes z.1 z.2.1 z.2.2.1 z.2.2.2}

end Family

/-- Family of vacuum metrics about a null interface (`d = 0`).
For any observer launched there (timelike future-directed zeroth column)
and finitely many distinct positive observation times, the differential
of the list of readouts in the metric parameter can vary each readout
in at least two dimensions while holding all the others fixed (`rank₂`). Here the
launch point and frame stay fixed in taking the differential. -/
structure Trial (Λ : ℝ) (J : ℕ) extends Family where
  d : X 4 → ℝ
  regD : COn 30 d W
  reg : ∀ p ∈ U, COn 40 (g p) W
  high : ∀ p ∈ U, ∀ x ∈ W, HAt J (g p) x
  temporal : ∀ p ∈ U, ∀ x ∈ W, Temporal (g p x)
  vacuum : ∀ p ∈ U, ∀ x ∈ W, ric (g p) x = Λ • g p x
  null : ∀ p ∈ U, ∀ x ∈ W, d x = 0 →
    Lightlike (g p x) dtCov (-(g p x).inv.mv (fun i => pd i d x))
  rank₂ {p : P} {x : X 4} {F : Mat 4} {n : ℕ} {t : Fin n → ℝ} :
    p ∈ U → x ∈ W → d x = 0 →
    OrthoFrame (g p x) F → Timelike (g p x) dtCov (F.col 0) →
    Function.Injective t → (∀ i, 0 < t i) → (∀ i, toFamily.Goes p x F (t i)) →
    let D := fun i => fderiv ℝ (fun q => toFamily.readout q x F (t i)) p
    ∀ i, ∃ v : Fin 2 → P, LinearIndependent ℝ (fun k => D i (v k)) ∧
      ∀ j, j ≠ i → ∀ k, D j (v k) = 0

variable {Λ : ℝ} {J : ℕ}

/-- A trial sits over the given chart whenever we have a diffeomorphism
into the latter that is isometric on the pre side. -/
structure Trial.Sits (B : Trial Λ J) (W₀ : Set (X 4))
    (G : X 4 → Mat 4) (d₀ : X 4 → ℝ) (φ : X 4 → X 4) : Prop where
  reg : COn 41 φ B.W
  jac_det : ∀ x ∈ B.W, (jac φ x).det ≠ 0
  maps : MapsTo φ B.W W₀
  inj : InjOn φ B.W
  depth : ∀ x ∈ B.W, B.d x = d₀ (φ x)
  pull : ∀ p ∈ B.U, ∀ x ∈ B.W, B.d x ≤ 0 → pullMetric φ G x = B.g p x
  future : ∀ p ∈ B.U, ∀ x ∈ B.W, B.d x ≤ 0 →
    ∀ v, Future (B.g p x) dtCov v → Future (G (φ x)) dtCov ((jac φ x).mv v)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Control
