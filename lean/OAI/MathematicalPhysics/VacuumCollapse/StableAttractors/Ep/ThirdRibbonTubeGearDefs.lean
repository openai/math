module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeSteering
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubePatch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymbol

/-!
# Host estimates through trajectory duration

All times centered, thus durations in the launch clock.
Bundles a few estimates needed in the trajectory step
with more needed to go on to the tubes.

* `Gear`: master fields after composition with a coordinate
  system, including prepaid derivatives **before** composition.
* `TailGear`: in the deep regime; also controls a scaled
  deep metric and scaled columns of the chart Jacobian.

High estimates here are at a point, with Traj metering,
including free spacer derivatives and *reserved* parameter
cost (`D.fee`). This anticipates weaker prepaid estimates later
(compare `ScaleGeom/Input`'s `Reserve`, after composing through
the flight).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false
public section
noncomputable section

open Ribbon Wedge Cyl Ribbon.Launch ER
open Function Set Filter Topology

variable [Epoch]

@[expose] section

namespace Rail

variable (A : Rail)

/-- Comoving weights. -/
def q (t : ℝ) : X 4 := X.cons 1 (X.cons 1 (A.c.s.ti t))

/-- Scaled moving metric. -/
def model (L : Loom) (y : X 4) : Mat 4 :=
  let q := A.q (y 0)
  let d := A.c.s.d (y 0)
  fun i j => q i * q j / d * (A.launch L).moving y i j

/-- Normalized column weights of moving chart. -/
def columnScale (t : ℝ) : X 4 :=
  X.cons 1 fun i => A.c.s.d t ^ wt rates i

def columns (L : Loom) (y : X 4) : Mat 4 :=
  fun i j => jac (A.map L) y i j / A.columnScale (y 0) j

/-- Limit columns. -/
def crossSection (L : Loom) (t : ℝ) : Mat 4 :=
  jac (L.center A.c.center).chart (X.cons t focus)

end Rail

namespace Reed

variable {n : ℕ} (D : Reed n) (A : ℋ Rail)
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

def tailCap (t : ℋ ℝ) : ℋ (X 4) := twoCap rates (A.c.s.d t) D.R A.c.s.ℓ

def base : ℋ (X n → Ambient) := fun q => ((D.L q).center A.c.center).ambient

/-- Through 12 free spacer derivatives; Drift always gains `R`. -/
def Coated (t : ℋ ℝ) (y c : ℋ (X 4))
    (f : ℋ (X n → X 4 → F)) (s : ℋ ℝ) :=
  ∀ w : List (Fin 4), w.length ≤ 12 →
    (D.high A t).Bound K D.p (fun q => pds w (f q)) y c s

/-- Estimates on a master field in a chart at `y`: differentiate
in master first, then after expressing it in the chart. -/
structure Layer (t : ℋ ℝ) (y c : ℋ (X 4)) (C : ℋ (X n → X 4 → X 4))
    (f : ℋ (X n → X 4 → F)) (k : ℕ∞) : Prop where
  uc : UCAt ⊤ (uncurry f) (D.p, C D.p y)
  low : ordinary.Sym k (f D.p) (C D.p y) 1 1
  high (w : List (Fin 4)) (hw : w.length ≤ 6) :
    D.Coated A t y c (fun q z => pds w (f q) (C q z)) 1

/-- Estimates for all master fields in the chart. -/
structure Gear (t : ℋ ℝ) (y c : ℋ (X 4)) (C : ℋ (X n → X 4 → X 4)) : Prop where
  metric : D.Layer A t y c C (fun q => (D.base A q).metric) 214
  clock : D.Layer A t y c C (fun q => (D.base A q).clock) 214
  settings : D.Layer A t y c C (fun q => (D.base A q).a) 60
  regular : Ev (∀ᶠ z : X n × X 4 in 𝓝 (D.p, C D.p y),
    Oriented ((D.base A z.1).metric z.2) ((D.base A z.1).clock z.2) ∧
    PotentialAt (D.base A z.1).a z.2)
  compact :
    let x : ℋ (X 4) := C D.p y
    let g : ℋ (Mat 4) := (D.base A D.p).metric x
    let τ : ℋ (X 4) := (D.base A D.p).clock x
    ordinary.Dom (1 : ℋ ℝ) g.det ∧ ordinary.Dom (1 : ℋ ℝ) (g.inv.bil τ τ)
  price (i : Fin n) :
    let a : ℋ ℝ := D.pc ((C D.p y) 0 + A.c.center) i
    let b : ℋ ℝ := D.pc (t + A.c.center) i
    K.g.Dom a b ∧ K.g.Dom b a

/-- In deep coordinates. -/
structure Coating (t : ℋ ℝ) (y : ℋ (X 4)) (f : ℋ (X n → X 4 → F)) (s : ℋ ℝ) : Prop where
  low : ordinary.Sym 214 (f D.p) y 1 s
  high : D.Coated A t y (D.tailCap A t) f s

/-- With a positive power gain. -/
abbrev Cooling (t : ℋ ℝ) (y : ℋ (X 4)) (f : ℋ (X n → X 4 → F)) :=
  D.Coating A t y f (A.c.s.d t ^ liftGain)

/-- Metric slots that decay: 00,11,{0,1}×{2,3}. -/
def Fading (i j : Fin 4) := i ≤ 1 ∧ (i = j ∨ 2 ≤ j)

structure TailGear (t : ℋ ℝ) (y : ℋ (X 4)) : Prop
    extends Gear D A t y (D.tailCap A t) (fun q => A.map (D.L q)) where
  pose : D.Pose (y 0 + A.c.center)
  halo : Fleck (A.map (D.L D.p) y) (A.nominal.E t A.key)
  map : ordinary.Drift 214 (A.map (D.L D.p)) y 1 1 ∧
    D.Coated A t y (fun _ => D.R) (fun q => A.map (D.L q)) 1
  unmap : UCAt ⊤ (fun z : X n × X 4 => A.unmap (D.L z.1) z.2) (D.p, A.map (D.L D.p) y)
  move : Ev (∀ᶠ z : X n × X 4 in 𝓝 (D.p, y),
    (D.plot A z.1).Chart z.2 ∧
    A.unmap (D.L z.1) (A.map (D.L z.1) z.2) = z.2)
  inverse : Ev (∀ᶠ z : X n × X 4 in 𝓝 (D.p, A.map (D.L D.p) y),
    A.map (D.L z.1) (A.unmap (D.L z.1) z.2) = z.2)
  settings_axis : Ev (Raw.z ((D.base A D.p).a (A.map (D.L D.p) y)) = -dtCov)
  columns : D.Coating A t y (fun q => A.columns (D.L q)) 1
  columns_det : ordinary.Dom (1 : ℋ ℝ) (A.columns (D.L D.p) y).det
  columns_model : D.Cooling A t y (fun q z =>
    A.columns (D.L q) z - A.crossSection (D.L q) (z 0))
  model : D.Coating A t y (fun q => A.model (D.L q)) 1
  model_det : ordinary.Dom (1 : ℋ ℝ) (A.model (D.L D.p) y).det
  model_slot {i j : Fin 4} (h : Fading i j) :
    D.Cooling A t y (fun q z => A.model (D.L q) z i j)

end Reed
end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
