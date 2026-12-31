module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.HartVocab
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MemKT
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Prime
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeChart

/-!
# Partial primary solutions at prescribed poses

Reflecting proof, interface for the primary cell calculation (ADS hcell, hgeo).

* `UniformPair`: ideal normalized transverse states (indexed also by
  chamber).
* `Preset`, `PresetOK`: solve the cell problem at fixed chamber pose
  parameters and prescribed axial sky V. Keep pin gradient columns in
  the equations temporarily. The axial solution uses only carriers.
* `PrimeKT`: at the actual ideal primary (columns zero, sky from feedback),
  inversion for the KT systems, also away from axial symmetry.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

open WGeo Pack

variable [Request] [Design] [Book] [Block]

def widthRatio (i : Chamber) : K :=
  K.sqrt (Pose.f (Pose.minor i) / Pose.f (Pose.major i))

/-- Binding pairs for the primary widths. -/
class UniformPair where
  u : Side → Y → KC
  linked (i) : LinkedPair (widthRatio i) (u (Pose.major i)) (u (Pose.minor i))

namespace UniformPair

variable [UniformPair]

theorem narrow (i) : SchwartzCap .base slipRoot (u (Pose.major i) - squeezed) :=
  (linked i).approx

theorem tame (e) : SchwartzCap .base 1 (u e) := by
  rcases e with ⟨i, _ | _⟩
  · exact (linked i).narrow.smooth
  · exact (linked i).broad.smooth

theorem unit (e) : kip2 (u e) (u e) = 1 := by
  rcases e with ⟨i, _ | _⟩
  · exact (linked i).narrow.norm
  · exact (linked i).broad.norm

theorem real (e y) : (u e y).im = 0 := by
  rcases e with ⟨i, _ | _⟩
  · exact (linked i).narrow.real y
  · exact (linked i).broad.real y

theorem radial (e) {x y} : pairZ x x = pairZ y y → u e x = u e y := by
  rcases e with ⟨i, _ | _⟩
  · exact (linked i).narrow.radial
  · exact (linked i).broad.radial

end UniformPair

def poseLine (p : Pose) (e : Side) : Line :=
  ⟨1, p.T e.1, Pose.beta e⟩

def poseBowl (p : Pose) (e : Side) : Bowl :=
  ⟨p.T e.1, Pose.beta e, fun _ => Pose.f e⟩

def poseStamp (e : Side) : K → K :=
  fun _ => Pose.beta e * Pose.f e

structure RawSky (V : KS2 → K) : Prop where
  even : EvenZ (1-a₀) V
  axial : KS2.Axial V
  price : Price 0 V
  grad : Price 0 (KS2.grad V)

variable [Loom]

def poseLabel (e : Side) : Word :=
  Stem.car (Pose.clr e)

/-- Carrier profile in normalized variables. -/
def part (p : Pose) (e : Side) (h : Fin 2) (X : Sheaf) : Pattern KC :=
  (poseBowl p e).std
    ((poseLine p e).unpackOne plume h (poseStamp e) (X (poseLabel e)))

/-- Solutions with prescribed sky. -/
class Preset where
  cell : Pose → (KS2 → K) → Stem
  knobs : Pose → (KS2 → K) → GeoVec

variable [Through]

section Preset
variable [UniformPair]

/-- A partial solution and its column coefficients. -/
structure Posed (p : Pose) (V : KS2 → K) (s : Stem) (d : GeoVec) : Prop where
  ready : s.Ready true (1-a₀)
  can : s.can = p.can
  ears : s.ears = p.ears
  w : s.w = primaryβ • axisZ
  b : s.b = - integralZ kProb2 V
  field (n) : s.W n = V n + s.b
  pole : s.Pole Pose.wind
  carrier : Pose.CarrierOnly s.X
  norm (v) : Price (1-a₀) (knorm2 (s.X v))
  energy (e) : waveMass (s.X (poseLabel e)) = p.energy e
  eqn : s.G + s.cols { (0 : Aux) with geo := d } = 0
  knobs : Price 0 d
  inactive {i} : ¬s.Pin i → d i = 0
  tilt (i) : d i 2 = 0 ∧ d i 3 = 0
  const (e h ψ) : part p e h s.X ψ = part p e h s.X 0
  web (e h) : Web 0 0 0 (part p e h s.X)
  error (e h ψ) :
    Price (1-a₀) (part p e h s.X ψ - K.sqrt (p.energy e / 2) • UniformPair.u e)

open Preset
variable [Preset]

class PresetOK : Prop where
  posed {p : Pose} {V} : p.Valid → RawSky V →
    Posed p V (cell p V) (knobs p V)
  joint {P R : Type} [Reps P R] {U : Set P}
    {p : P → Pose} {V : P → KS2 → K} :
    (∀ y ∈ U, (p y).Valid ∧ RawSky (V y)) →
    LiftsOn p U →
    LiftsOn (fun y : P × KS2 => V y.1 y.2) {y | y.1 ∈ U} →
    Stem.Joint (fun y => cell (p y) (V y)) U ∧
    LiftsOn (fun y => knobs (p y) (V y)) U
  arc {p : K → Pose} {V : K → KS2 → K} :
    (∀ z ∈ delta, (p z).Valid ∧ RawSky (V z)) →
    Arc p → Arc V →
    (∀ z ∈ delta, Price 0.0001 (p z - p 0, V z - V 0)) →
    Arc (fun z => knobs (p z) (V z)) ∧
    Arc (fun z => (cell (p z) (V z)).nu) ∧
    (∀ e h, Arc (fun z => part (p z) e h (cell (p z) (V z)).X)) ∧
    ((∀ z ∈ delta, Price 300 (p z - p 0)) →
      Arc (fun z => cell (p z) (V z)))
  lip {p : Pose} {V₀ V₁ q} :
    p.Valid → RawSky V₀ → RawSky V₁ → Price q (V₁ - V₀) →
    ∀ v, Price (1-a₀+q) (knorm2 ((cell p V₁).X v - (cell p V₀).X v))

end Preset

open _root_.Prime WGeo.Prime

variable [Prime]

class PrimeKT : Prop where
  perfect : stem.Perfect true (1-a₀)
  joint {P R : Type} [Reps P R] {U : Set P}
    {a : P → Aux} {r : ℝ} :
    Aux.Joint a U → (∀ y ∈ U, Price r (a y)) →
    (∀ y ∈ U, (a y).Fits stem.can true auxTop) →
    Aux.Joint (fun y => stem.back true false (a y)) U
  /-- A refined L² estimate for carrier-only axial forcings. -/
  response {X : Sheaf} :
    Sheaf.Fits stem.can false auxTop X →
    Pose.CarrierOnly X → Sheaf.Axial Pose.wind X →
    (∀ v, Price (-(1-a₀)) (knorm2 (X v))) →
    let Y := (stem.back true false { (0 : Aux) with y.X := X }).y.X
    Pose.CarrierOnly Y ∧ Sheaf.Axial Pose.wind Y ∧
    ∀ v, Price (1-a₀-0.01) (knorm2 (Y v))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
