module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ReferenceMotion.Plate
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LaunchLabels.Address
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Grid
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Story
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Material.Garden
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.PlayDefinition
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Slot
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.Geometry
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.Thicken

/-!
# The reference motion

Per virtual itinerary of T1. Itinerary zero corresponds to the actual slot.

`Plate.y i`, `Plate.play i`, etc.
On the full screen: motion working region = the open garden band
`work`, no need to restrict the marker-based thresholds in advance.
The motion covers the entire relevant layer (everything contributing
either to leading vorticity, its variation, or the stress).
Through parking (`stage`): the larger address disk, compact impulse laws.

From each itinerary's gate onwards there is exact agreement with itinerary zero.
-/

open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ReferenceMotion

open Cadence Ports HarmonicTransfer JoinedLayer BufferedCylinder Material Analysis.AsymptoticField
open LaunchLabels Set
open scoped FastCol Matrix

variable [Scale]

abbrev work [Farm] := Farm.garden.band 9

/-! ## Motion/disk laws -/

/-- Column cost in straight Cartesian coordinates. -/
def fee (d : ℝ) (j : Fin 3) := if j = 2 then d ^ 2 else d⁻¹

def line (v : AsymptoticVector3) := ∀ j, j ≠ 2 → v j = 0

variable [p : Params]

abbrev small := Real.exp (p.S 210.7)
abbrev rough := Real.exp (p.B 292)

namespace Playhead

/-- Estimates on disk stage at a point. -/
structure Ready (P : Playhead) (d : ℝ) (z : 𝓡 × AsymptoticVector3) : Prop where
  y_jet : JetBound (Geo.cone d small⁻¹ rough⁻¹) P.y z rough
  cols (j : Fin 3) : ‖P.F z *ᵥ asymptoticUnitVec j‖ ≤ small * fee d j
  transverse {j : Fin 3} (h : j ≠ 2) (k : Fin 3) :
    ‖dirDerivWithin univ (0, asymptoticUnitVec j)
      (fun z => P.F z *ᵥ asymptoticUnitVec k) z‖ ≤ rough / d * fee d k
  m_jet : JetBound (Geo.cone d small⁻¹ rough⁻¹) P.m z (rough * d ^ 1000000)
  credit_jet : JetBound (Geo.cone d small⁻¹ rough⁻¹) P.credit z (rough * d ^ 1000000)

/-- Dynamics in physical space and chart on a label set. -/
structure Steps [Page] [Farm] (P : Playhead) (I : Set 𝓡) (B : Set AsymptoticVector3) : Prop where
  evolve : P.layer.Evolving (HyperfiniteJoining.scope I) (fun q => P.ambient q.1) Page.weight
  reg : RegularOn P.y (I ×ˢ B)
  speed : ∀ t ∈ I, ∀ x ∈ B, dirDerivWithin univ (1, 0) P.y (t, x) =
    P.layer.current P.ambient t (P.y (t, x))
  snap : ∀ t ∈ I, Planted Farm.garden P.layer t (fun x => P.y (t, x))
  cage : ∀ t ∈ I, ∀ x ∈ B, ‖P.y (t, x)‖ ≤ 1

/-- Agrees with physical page. -/
def Matches [Page] (P : Playhead) (I : Set 𝓡) : Prop :=
  EqOn P.ambient Page.v I ∧ EqOn P.layer Page.layer (HyperfiniteJoining.scope I)

/-- Exact suffix agreement (on the motion itself and physical data). -/
def Same (P P' : Playhead) (I : Set 𝓡) (B : Set AsymptoticVector3) : Prop :=
  EqOn P.ambient P'.ambient I ∧ EqOn P.layer P'.layer (HyperfiniteJoining.scope I) ∧
    EqOn P.y P'.y (I ×ˢ B)

end Playhead

variable [Day] [Hall]

/-- Radius-depth on a path. Also used after the stage (it is then 1). -/
abbrev depth := d₁

def front : Set 𝓡 := {t | t ≤ Day.park ∨ ‖t - Day.park‖ < Slot.tiny}

def stage (i : ℕ) := LaunchDepth.Track.path t1 i ∩ front

section
variable [FarApart]

lemma front_early : front ⊆ (LaunchDepth.Track.early t1) := by
  rintro t (h | h)
  · exact subset_thicken (Real.exp_pos _) h
  · exact ⟨_, le_rfl, h.trans (by tfast)⟩

lemma front_lt [Encore] [Act] [Calendar] {t : 𝓡} (h : t ∈ front) : t < 0.31 :=
  Calendar.one.before (front_early h)

end

/-! The compact impulse laws hold through regular unwinding
and up to parking. They can be verified per virtual motion before gluing
the full motion through the slot. -/

section
open Address

variable [Page] [Farm] [Address]

namespace Playhead

structure FrontLaw (i : ℕ) (n : AsymptoticVector3 → AsymptoticVector3)
    (k : Set AsymptoticVector3) (P : Playhead) : Prop where
  steps : P.Steps (stage i) disk
  program : EqOn P.ambient (LaunchDepth.Track.play t1 i).prog (stage i)
  one : ∀ t ∈ stage i, Page.gamma t = 1
  inj : ∀ t ∈ stage i, InjOn (fun x => P.y (t, x)) disk
  det : ∀ t ∈ stage i, ∀ x ∈ disk, (P.F (t, x)).det = 1

  impulse : ∀ t ∈ stage i, ∀ x ∈ disk,
    P.F (t, x) *ᵥ ccurl univ n x = (P.layer.base t).ω (P.y (t, x))
  m_curl : ∀ t ∈ stage i, ∀ x ∈ disk,
    P.F (t, x) *ᵥ ccurl univ (fun x => P.m (t, x)) x =
      P.layer.omega1 t (P.y (t, x))
  m_reg : RegularOn P.m (stage i ×ˢ univ)
  m_inside : ∀ t ∈ stage i, ∀ x, P.m (t, x) ≠ 0 → x ∈ k
  m_line : ∀ x, line (P.m (t1.start i, x))
  m_dot : ∀ t ∈ stage i, ∀ x ∈ disk, dirDerivWithin univ (1, 0) P.m (t, x) =
    (P.F (t, x))ᵀ *ᵥ ((P.credit (t, x) ⨯₃ (P.layer.base t).ω (P.y (t, x))) +
      (P.layer.base t).force (P.y (t, x)))

  ready : ∀ t ∈ stage i, ∀ x ∈ disk, P.Ready (depth i t) (t, x)
  pair : ∀ t ∈ stage i, ∀ x ∈ disk, ∀ y ∈ disk,
    ‖dirDerivWithin univ (1, 0) P.y (t, x) - dirDerivWithin univ (1, 0) P.y (t, y)‖ ≤
      rough * ‖P.y (t, x) - P.y (t, y)‖

end Playhead

structure Setlist.FrontLaw (s : Setlist) : Prop where
  compact : KSet s.k
  contains : Farm.garden.band 9 ⊆ s.k
  sub : s.k ⊆ disk
  reg : Regular s.n
  n_inside : ∀ x, s.n x ≠ 0 → x ∈ s.k
  n_line : ∀ x, line (s.n x)
  n_jet : ∀ x, JetBound (Metric.closedBall 0 rough⁻¹) s.n x rough
  each {i} : i ≤ t1.m → (s.play i).FrontLaw i s.n s.k
  replay {i} : i ≤ t1.m → (s.play i).Same (s.play 0) (LaunchDepth.Track.suffixBand t1 i ∩ front) disk
  m_replay {i} : i ≤ t1.m → EqOn (s.play i).m (s.play 0).m
    ((LaunchDepth.Track.suffixBand t1 i ∩ front) ×ˢ univ)
  actual : (s.play 0).Matches (stage 0 ∩ Page.day)
  anchor : ∀ x ∈ Farm.garden.band 9, (s.play 0).y (Day.park, x) = Farm.Y (Day.park, x)

end

/-! ## On the full slot -/

/-- Suffix including gate collar. -/
def common (i : ℕ) := hours ∩ (LaunchDepth.Track.suffixBand t1) i

lemma shallow [Depth₁] {i t} (hi : i ≤ t1.m)
    (ht : t ∈ (LaunchDepth.Track.suffixBand t1) t1.m) : d₁ i t = 1 :=
  le_antisymm ((Depth₁.line.suffixBand hi le_rfl ht).trans Depth₁.endR.le)
    (Depth₁.line.one_le hi t)

namespace Plate

variable [Page] [Farm] [Address] [Plate]

class OnScreen : Prop where
  front : Plate.list.FrontLaw
  steps {i} : i ≤ t1.m → (play i).Steps (LaunchDepth.Track.screen t1 i) work
  same {i} : i ≤ t1.m → (play i).Same (play 0) (common i) work
  actual : (play 0).Matches (LaunchDepth.Track.screen t1 0 ∩ Page.day)
  farm : EqOn (y 0) Farm.Y ((LaunchDepth.Track.screen t1 0 ∩ Page.day) ×ˢ work)

end Plate

lemma work_disk [Page] [Farm] [Address] [Plate] [Plate.OnScreen] : work ⊆ Address.disk :=
  Plate.OnScreen.front.contains.trans Plate.OnScreen.front.sub

/-- Temporal rate used for reference-motion estimates. -/
def rate (t : 𝓡) := reach t / Real.exp (p.B 295)

structure Card (i : ℕ) : Prop where
  stage_subset : stage i ⊆ (LaunchDepth.Track.screen t1) i
  stage_open : OpenRep (stage i)
  common_subset : common i ⊆ (LaunchDepth.Track.screen t1) i
  common_open : OpenRep (common i)
  common_gate : t1.gate i ∈ common i
  common_after {t} (ht : t ∈ hours) (ge : t1.gate i ≤ t) : t ∈ common i
  launch_stage : t1.start i ∈ stage i
  stable {t u} : t ∈ (LaunchDepth.Track.screen t1) i →
    ‖u - t‖ ≤ rate t → u ∈ (LaunchDepth.Track.screen t1) i
  common_stable {t u} : t ∈ common i → ‖u - t‖ ≤ rate t → u ∈ common i

class Days [Page] : Prop where
  card {i} : i ≤ t1.m → Card i
  nest {i j} : i ≤ j → j ≤ t1.m → common j ⊆ common i
  day {i} : i ≤ t1.m → common i ⊆ Page.day
  actual : hours ∩ Ici Page.launch ⊆ (LaunchDepth.Track.screen t1) 0 ∩ Page.day
  enter : Page.launch = t1.start 0

namespace Playhead

/-- Tangent direction attached to circles, after deformation. -/
def string (P : Playhead) (z : 𝓡 × AsymptoticVector3) := P.F z *ᵥ O2.spin z.2
def D (P : Playhead) (z : 𝓡 × AsymptoticVector3) := clen (P.string z)
def axis (P : Playhead) (z : 𝓡 × AsymptoticVector3) := (P.D z)⁻¹ • P.string z

/-- Circle stress. The forcing sign convention is negative divergence.
Formula used on the band (and even the larger disk during winding;
off the band the weight is zero). -/
def circle [Page] [Farm] (P : Playhead) (z : 𝓡 × AsymptoticVector3) :=
  (-(Page.gamma z.1 * Farm.garden.a z.2 ^ 2 * P.D z)) •
    Matrix.vecMulVec (P.axis z) (P.axis z)

end Playhead

end PressureFeedback.ReferenceMotion

end

end OAI.MathematicalPhysics.NavierStokes
