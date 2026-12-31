module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Trip
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Zoom

/-!
# Cube responses to probe trips

Our interface for the two-probe assertion [V] J2. Given the geometry
and the desired frequencies and polarizations, we are supplied a
finite-difference cube with suitably localized waves (`Waveforms`),
the field equations and estimates, and endpoint data (`Audible`).
Note the order of quantifiers in `Rich`: interaction width ε chosen
after the far time F and phase functions; K the frequency scale
tending to infinity on the resulting fixed geometry. We use this
richness precisely to choose frequencies resonant along the arc.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat

set_option autoImplicit false

open Filter Topology Weak
open ER Kernel Set
open Source (Config)
open Veil (Pt)

variable {c : Config} (s : Station c)

/-! ## Tail condition in the forward argument -/

/-- From aligned phase coordinates back to comoving at depth center zero. -/
def moving (z : Z) :=
  Z.ofPhase z.time (Wedge.uncomPhase Cyl.focus s.v 0 z.time z.phase)

/-- The tested ray tube at early times (aligned phase points). -/
def tailTube (U : Set Z) (t : ℝ) :=
  {z | ∃ a ∈ U, ∃ r ≤ t, a.atTime s.glass r = z}

/-- Ray transport derivative minus source (source given in comoving coordinates). -/
def tailError (Y F : Z → ℂ) (z : Z) : ℂ :=
  fderiv ℝ Y z (z.ray s.glass) - F (moving s z)

/-- Tail condition for a function Y. Comoving momentum derivatives of F
are exponentially decaying with *same* polynomial loss.
No uniformity in spacetime derivatives. -/
structure Decaying (K : Scale) (U : Set Z) (t μ a : ℝ) (Y F : ℋ (Z → ℂ)) : Prop where
  smooth : Ev (COn ⊤ Y (tailTube s U t) ∧ COn ⊤ F (moving s '' tailTube s U t))
  limit : Ev (∀ z ∈ U, Tendsto (Y ∘ z.atTime s.glass) atBot (𝓝 0))
  source (z : ℋ Z) (hz : Ev (z ∈ moving s '' tailTube s U t)) :
    K.g.Sym ⊤ (fun p => F (z.1, p)) z.2 1 (Real.exp (μ * z.time) * K.val ^ a)
  error (z : ℋ Z) (hz : Ev (z ∈ tailTube s U t)) :
    K.Negl (tailError s Y F z / Real.exp (μ * z.time))

def mixedPhase (δ : ℝ) (v : Cube Dark) : 𝒲 (Z → ℂ) :=
  Cube.beat δ (fun i j z => Complex.ofReal ((v i j).y z))

/-- Tail condition. In forward use the fields are actual functions so
do not depend on Tick. -/
def TailOK (K : Scale) (δ : ℋ ℝ) (v : ℋ (Cube Dark)) (z : Z) : Prop :=
  ∃ U ∈ 𝓝 z, ∃ t μ a, 0 < μ ∧ ∃ Y F : ℋ (Z → ℂ),
    Ev (∀ [Tick], mixedPhase δ v = Y) ∧
    Decaying s K U t μ a Y F

def tunes (a : Bool → Target) (φ : Bool → ScalF) (i : Bool) :=
  (a i).wave • φ i

/-! ## Full responses -/

/-- Metric waveforms in a pair probe. -/
structure Waveforms (m : Mode) (r : Trip) (a : Bool → Target) (φ : Bool → ScalF)
    (F ε : ℝ) (K : Scale) (δ : ℋ ℝ) (g : ℋ (Cube TenF)) : Prop where
  arc : ∀ t ∈ r.times m F,
    Quiet K δ g (r.listen s t).1 ∨
    (|t-r.time| < ε ∧ CarriesPair K δ g (tunes a φ) (r.listen s t).1)
  probe : ∀ i, ∀ t ∈ uIcc r.time r.T,
    Carries K (single δ g i) (tunes a φ i) (r.probe s i t).1
  hit : ∀ i, Hits K (single δ g i) (a i) (φ i) r.event

/-- Dark fields through the cube. -/
structure Audible (m : Mode) (r : Trip) (F : ℝ) (u : Dark) (K : Scale)
    (δ : ℋ ℝ) (v : ℋ (Cube Dark)) : Prop where
  arc : ∀ t ∈ r.times m F, Signal u K δ v (r.listen s t)
  probe : ∀ i, ∀ t ∈ uIcc r.time r.T, Signal u K δ v (r.probe s i t)
  arc_end : AllLinear v (r.listen s r.T)
  probe_end : ∀ i, AllLinear v (r.probe s i r.T)
  exterior : m = .adjoint → AllLinear v (r.listen s F)
  tail : m = .forward → TailOK s K δ v r.z

/-- Rich in probe pair deformations, with continued dark element. -/
def Rich (R : ℝ) (m : Mode) (u : Dark) : Prop :=
  ∀ r : Trip, r.Valid s R m → ∀ a : Bool → Target, r.Aims s a →
  ∃ F, (m = .adjoint → r.Far s F) ∧
  ∃ φ, r.Matched s φ ∧ ∀ ε : ℝ, 0 < ε →
    ∃ (K : Scale) (δ : ℋ ℝ) (v : ℋ (Cube Dark)),
      IsStep K δ ∧ Waveforms s m r a φ F ε K δ v.metric ∧ Audible s m r F u K δ v

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat
