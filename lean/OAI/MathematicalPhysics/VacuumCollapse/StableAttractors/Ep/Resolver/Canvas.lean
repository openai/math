module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver.Harness
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Coal.ThirdPacketBurstCoalData
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutPrescale
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthInteriorWedge
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketNomClip
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Profile

/-!
# Coupled plots and their outputs

Interface from clipped plots and first-order
comparison to downstream coupled assembly. Through the level-50
wedge, we have acceleration equations up to high accuracy. The mixed
field equation has a mixed pulse term and a slow residual; for a
first-order field we can achieve a more precise fit, gaining in the
slow residual, using `PrescaleOutput`.

`Canvas` records the results needed to make the atomic responses.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver

set_option autoImplicit false

@[expose] public section
noncomputable section

open ER Wedge Packet Filter Topology Function
set_option synthInstance.maxSize 512

variable [Epoch]

/-- Fields chosen during the ribbon stage. -/
abbrev Threads := Kit.Lens → Ribbon.Fields
abbrev Bobbin := X 2 → Threads

namespace Stroke
variable [Cur] (s : Stroke)

/-- Late portion of a pulse, for inclusion in the slow host, or
comparison with it. -/
def gate (b : Birth) (t : ℝ) : ℝ :=
  Real.smoothTransition (t - b.slot) *
    Real.smoothTransition (b.atDepth (-0.03) - t)

def beam (i : BID) : TenF :=
  realPair ∘ (s.stage (birth i)).beam (birth i).center (s.msg i)

def old (i : BID) : TenF :=
  realPair ∘ s.reference.beam (birth i).center (letter i)

def gated (f : BID → TenF) : TenF :=
  fun x => foldSlow fun i => gate (birth i) (x 0) • f i x

/-- Eulerian host. Slow geometry; live messages replace the original
slow cusp in late active windows. At fresh depths this replacement is
complete (no switch there). -/
def host : TenF :=
  fun x => s.draft.trim.lab x + s.bump (s.draft.back x) +
    (gated s.beam x - gated s.old x)

def shuttle : Shuttle where
  center :=
    { G := s.host
      a := s.law.base.a
      pose := s.draft.conf.pose }
  B := s.labB
  stage := fun l => s.stage (birth (bID l))
  msg := fun l => s.msg (bID l)

variable (Q : Threads)

def outer : TenF := s.host + s.shuttle.waves Q

def clip : TenF := splice s.labB (s.outer Q) s.spark

end Stroke

namespace Strokes
variable [Cur] (s : Strokes) (Q : Bobbin)

def clip (q : X 2) : TenF := (s.atQ q).clip (Q q)
def regular (q : X 2) : TenF := (s.atQ q).labB
def shuttle (q : X 2) : Shuttle := (s.atQ q).shuttle

/-- Recorded metric. -/
def h (v : List (Fin 2)) := Coal.record v (s.clip Q)

def coal (i : BID) : Coal where
  stage q := (s.atQ q).stage (birth i)
  msg q := (s.atQ q).msg i
  extra q := (s.atQ q).extra i

/-- Recorded acceleration, allowing a negligible gap `g` at nominal:
adjust at base to the filled field without changing variations. -/
def acc (g : TenF) (v : List (Fin 2)) :=
  Coal.record v fun q => (s.atQ q).law.F (s.clip Q q + g)

/-- Record the flashes (the acceleration counterpart to the fires
in `Stroke.spark`). -/
def pulse (v : List (Fin 2)) :=
  Coal.record v (Coal.flare s.coal)

end Strokes

/-! ## Seed -/

/-- A slow scalar. Only values. -/
structure Gradual (γ : ℋ ℝ) (σ : ℋ Wage) : Prop where
  size (t : ℋ ℝ) : K.g.Dom (σ t) (envelope γ t)
  diff {t u : ℋ ℝ} : K.Bd 0 (t-u) →
    K.g.Dom (σ t - σ u) (pay (-0.009) * (envelope γ t + envelope γ u))

/-- Additional CP and scalar messages. -/
structure Sends (γ : ℋ ℝ) (s : ℋ Stroke) (σ : ℋ Wage) : Prop extends Gradual γ σ where
  put {i : ℋ BID} : Born i →
    Stitch.Put (birth i).parcel (s.sent i - σ (birth i).slot • letter i)
      (Stitch.margin * envelope γ (birth i).slot)

/-- Stroke inputs after sending, for coupled assembly. Compared to
the abstract `Rig` regime we ask for extra cheap bump and scale;
we'll use that room when improving the plot price on a twin axis. -/
structure Sew (m : Mode) (γ : ℋ ℝ) (s : ℋ Stroke) : Prop where
  rig : Rig m (fun t => Winding.cost γ t 0) s
  small (x : ℋ (X 4)) :
    K.g.Sym ⊤ s.bump x (fun _ => m.cap) (rate γ (-0.008) (x 0))
  scale (i : ℋ ℤ) : K.g.Dom (s.M i) (rate γ (-0.008) (mark i))
  sends : ∃ σ, Sends γ s σ
  extra {i : ℋ BID} : Born i →
    CPAt (birth i) (Source.m rates) (envelope γ) (s.extra i)

/-- For comparison at first order. -/
structure Selected (m : Mode) (γ : ℋ ℝ) (s : ℋ Stroke) (σ : ℋ Wage)
    (f : ℋ TenF) : Prop where
  sends : Sends γ s σ
  cold : ∃ B, Ice m (rate γ (-0.02*a)) f B
  chosen : ∃ fB, PrescaleOutput m.spool tuned (envelope γ) σ f s.dx s.dB fB

open Fourth.I

/-- A plotted response including the choice of ribbon fields. -/
structure Fabric (m : Mode) (γ : ℋ ℝ) (s : ℋ Strokes) (Q : ℋ Bobbin) : Prop where
  weight : Weight γ
  sew (j : Fin 2) : Sew m γ (s j)
  played : Winding.Played s.shuttle m.cap γ Q

/-! ## Canvas output -/

def Gap (g : ℋ TenF) := (wedgeV 50).Null g

/-- Rebate: charged error after a slow residual. -/
def Rebate (m : Mode) (γ : ℋ ℝ) (c : ℝ) (f : ℋ TenF) : Prop :=
  ∃ r B : ℋ TenF, Ice m (rate γ c) r B ∧
    (wed 50 γ).Band root (2*p) (-300*theta) (f - r ∘ chartInv)

/-- Clearance for the soft bound. (Eulerian.) -/
def Light (x : ℋ (X 4)) : Prop :=
  EuMacro tuned x ∧ Ev (x ∉ album.zone (uTubeOn tuned))

def Cutout (h : ℋ TenF) : Prop :=
  (spliceV.restrict Light).Band 0 Region.interior.soft 0.0001 h ∧
  ∃ b B host : ℋ TenF,
    CPDisp (envelope 0) (h-b) ∧ Shade 0.0001 b B ∧
    spliceV.Band root (2*p) 0.0001 b ∧
    Fourth.Opt.Profile (pay 0.0001) host b

/-- Properties through a plot. -/
structure Weft (γ : ℋ ℝ) (s : ℋ Strokes) (Q : ℋ Bobbin) (m : Mode) : Prop where
  basket : Coal.Basket γ m.cap s.coal
  smooth (x : ℋ (X 4)) : Ev (x ∈ wedge 50) →
    UCAt ⊤ (uncurry (s.clip Q)) (0, x)
  base : Gap (gClip - s.clip Q 0)
  inner : Ev (∀ x, chartInv x ∈ interior Spool.plain.slow.under →
    uncurry (s.clip Q) =ᶠ[𝓝 (0, x)] uncurry s.regular)
  band (j : Fin 2) : (wed 50 γ).Band root (2*p) 0.0001 (s.h Q [j])

/-- Sensor detection. -/
def Detects (γ : ℋ ℝ) (σ : ℋ Wage) (h : ℋ TenF) : Prop :=
  ∀ y : ℋ (Aug.Run cfg ℝ), Ev (station.orbit.LinOrbit (0, station.profile, 0) y) →
    ∀ x : ℋ (X 4), Ev (x ∈ readPatch) →
      K.g.Dom (y.g x) (H.val ^ (0.001 : ℝ)) ∧
      K.g.Dom (h x - σ (x 0) • y.g x) (rate γ (-0.010*a) (x 0))

/-- Interface supplied by the clipped assembly:

* Playability given stroke data;
* through `Fabric` (data plus choice of ribbon fields), regularity
  and pricing;
* mixed equation (rate zero);
* shape for a low-mode reply (for Drop);
* precise first-order equation and sensor detection, with the initial
  data `Selected`. -/
class Canvas : Prop where
  playable {m : Mode} {γ : ℋ ℝ} {s : ℋ Strokes} :
    Weight γ → (∀ j, Sew m γ (s j)) → Winding.Playable s.shuttle m.cap γ
  weft {m : Mode} {γ : ℋ ℝ} {s : ℋ Strokes} {Q : ℋ Bobbin} :
    Fabric m γ s Q → Weft γ s Q m
  cross {m : Mode} {s : ℋ Strokes} {Q : ℋ Bobbin} {g : ℋ TenF} :
    Fabric m 0 s Q → Gap g →
      (wed 50 0).Band root (2*p) 0.0001 (s.h Q [0, 1]) ∧
      Rebate m 0 0.0001 (s.acc Q g [0, 1] - s.pulse [0, 1])
  shape {s : ℋ Strokes} {Q : ℋ Bobbin} :
    Fabric .low 0 s Q → Cutout (s.h Q [0])
  tangent {m : Mode} {γ : ℋ ℝ} {s : ℋ Strokes} {Q : ℋ Bobbin} {g : ℋ TenF}
      {σ : ℋ Wage} {f : ℋ TenF} :
    Fabric m γ s Q → Gap g → Selected m γ (s 0) σ f →
      Rebate m γ (-0.03*a) (s.acc Q g [0] - s.pulse [0] - f ∘ chartInv) ∧
      Detects γ σ (s.h Q [0])

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver
