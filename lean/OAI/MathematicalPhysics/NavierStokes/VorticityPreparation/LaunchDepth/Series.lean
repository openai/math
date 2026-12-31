module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.DepthAndReplayHelpers
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.PlayDefinition
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.EvalDefinition
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.SpoolDefinition
public import OAI.Analysis.AsymptoticField.Stress.Definition
public import OAI.Analysis.AsymptoticField.Flow.Room

/-!
# Physical reading of a tail evaluation

See Paper I §21, Paper II §RT. The Eulerian fields at each time
come from:

* a chart `Y` mapping fixed reference tubes to space according to
  the imposed control,
* the state `w`, with longitudinally periodic displacement and
  material impulse,
* passive material tags `B` (string weight and tangent).

All the tag data are in the *reference* labels of the evaluation,
not the current Eulerian coordinates. As for the material impulse
we use the actual parcel chart to read them into physical space.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Hyperfinite
open OAI.Analysis.AsymptoticField.Stress
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LaunchDepth

open Analysis.AsymptoticField Asymptotic.Wind Set Metric
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

/-- Tags for the square root of the stress weight and the material
tangent in reference labels. -/
structure Badge where
  W : Bool → AsymptoticVector3 → AsymptoticVector3
  a : Bool → AsymptoticVector3 → 𝓡

namespace Badge

/-- Admissible tags including compatibility with the normalization
in the tail evaluation (`F`). -/
structure OK (e : EvalParams) (F : Force) (τ : 𝓡) (B : Badge) : Prop where
  bW (b) : Band e.R⁻¹ (B.W b) e.R
  ba (b) : Band e.R⁻¹ (B.a b) e.R
  supp_W (b) : InTube (B.W b) (1 / 2)
  supp_a (b) : InTube (B.a b) (1 / 2)
  safe (b p) : B.a b p ≠ 0 → e.R⁻¹ ≤ ‖B.W b p‖
  off (b p) : B.a b p = 0 → F.a b p = 0
  agrees (b p) : B.a b p ≠ 0 → F.d b p = 0 ∧
    ∃ k : 𝓡, 0 < k ∧ B.W b p = k • F.W b p ∧ F.a b p = τ * B.a b p ^ 2 * k

def Horizontal (B : Badge) : Prop := ∀ b p, B.W b p 2 = 0

structure Plot (B : 𝓡 → Badge) : Prop where
  W (b p) : Disc (fun z => (B z).W b p)
  a (b p) : Disc (fun z => (B z).a b p)

end Badge


/-- Positive-time playback with a scene-fitting placement at each time.
`base` positions the rooms in canonical coordinates. -/
structure Playback where
  tape : Tape
  base : Bool → AsymptoticVector3 → AsymptoticVector3
  play : Play
  line : Timeline

namespace Playback

variable (P : Playback)

def chart (t : 𝓡) (b : Bool) (p : AsymptoticVector3) : AsymptoticVector3 := P.play.f t (P.base b p)

def step (i : Hyper ℕ) (t : 𝓡) : Scene :=
  P.tape.scene (i, P.line.phase i t)

/-- Gluing at actual times. -/
def run (e : EvalParams) (F : Force) (s : State) (u : 𝓡) : 𝓡 → State :=
  P.line.glue (fun i t => P.tape.solve e F s u (i, P.line.phase i t))

/-- The pointwise scene geometry and analytic rate assumptions, at
time width `T`, workspace radius `W`. -/
structure OK (e : EvalParams) (W T : ℝ) (P : Playback) : Prop where
  tape_ok : P.tape.OK e
  physical : P.tape.Physical e
  rate : e.L⁻¹ ≤ T
  short : ‖P.line.stop - P.line.start‖ ≤ 1
  size : P.line.n = P.tape.n
  duration {i} : i < P.line.n → P.line.dur i = P.tape.gain i
  fits : P.line.Fits T
  work : 1 < W
  good : ∃ ε, P.play.Good W ε T e.L⁻¹ univ
  base (b) : Band 1 (P.base b) 1
  sign (b) {p} : p ∈ tube (17 / 20) → 0 < (jacobianWithin univ (P.base b) p).det
  chart {i} : i < P.line.n → ∀ t ∈ thicken T (P.line.seg i),
    (P.step i t).FitsChart e (P.chart t)
  plot {i} : i < P.line.n → ∀ t ∈ thicken T (P.line.seg i),
    ∀ v : 𝓡, ‖v‖ ≤ T → Scene.Plot e (fun z => P.step i (t + v * z))

/-- Playback with nominal endpoint data. -/
structure Schedule (p : Playback) (e : EvalParams) (W T : ℝ) (d : 𝓡)
    (A B : Bool → AsymptoticVector3 → AsymptoticVector3) : Prop extends p.OK e W T where
  line0 : p.line.start = 0
  lined : p.line.stop = d
  first : p.chart 0 = A
  last : p.chart d = B

end Playback

/-! ## From theater to physical footage -/

namespace Theater

open scoped Asymptotic.Hyper

def playback (T : Theater) (r δ : 𝓡) (U : Excursion.Schedule Excursion.Spot) : Playback where
  tape := (T.reader r δ).tape U
  base b p := r • room b p
  play := T.D.replay r δ U
  line := U.runs

end Theater


/-- Coarse spacetime width cost. -/
def EvalParams.price (e : EvalParams) : ℝ := e.R ^ 100

/-- Initial data or data at any time; the tags don't change. -/
structure Cassette extends Spool where
  badge : Badge

namespace Cassette

def motion (r : Cassette) (Y : Bool → AsymptoticVector3 → AsymptoticVector3) := Chart.motion Y r.w

structure OK (e : EvalParams) (τ : 𝓡) (r : Cassette) : Prop where
  state : r.w.OK e
  force : r.F.OK e
  badge : r.badge.OK e r.F τ
  supp_N (b) : InTube (r.w.N b) (1 / 2)

structure Plot (r : 𝓡 → Cassette) : Prop where
  spool : Spool.Plot (fun z => (r z).toSpool)
  badge : Badge.Plot (fun z => (r z).badge)

end Cassette

/-- A cassette with actual motion map. -/
structure Still where
  c : Cassette
  Y : Bool → AsymptoticVector3 → AsymptoticVector3

/-- Snapshot geometry. -/
structure PhotoPlacement (e : EvalParams)
    (Y : Bool → AsymptoticVector3 → AsymptoticVector3) : Prop where
  chart : Chart Y
  pos (b p) : ‖Y b p‖ ≤ 1
  jac (b) {p} : p ∈ tube (4 / 5) → ‖jacobianWithin univ (Y b) p‖ ≤ e.L
  inv (b) {p} : p ∈ tube (4 / 5) → ‖(jacobianWithin univ (Y b) p)⁻¹‖ ≤ e.L
  sign (b) {p} : p ∈ tube (4 / 5) → 0 < (jacobianWithin univ (Y b) p).det

namespace Still

variable (F : Still)

def m := Chart.impulse F.Y F.c.w.N
def pushed (b) (p) := jacobianWithin univ (F.Y b) p *ᵥ F.c.badge.W b p

/-- Eulerian fields as read from the snapshot. -/
def raw : Raw :=
  fun x => (ccurl univ F.m x, Chart.push F.Y F.pushed x, Chart.push F.Y F.c.badge.a x)

/-- At the indicated bandwidth and accuracy: valid input, and good geometry
in the part of the parcel chart we use. -/
structure Fine (e : EvalParams) (F : Still) : Prop extends PhotoPlacement e F.Y where
  valid : ∃ τ, F.c.OK e τ

end Still

namespace Cassette

/-- Physical reading in a nominal placement `Y`, using `motion` for actual positions. -/
def read (r : Cassette) (Y : Bool → AsymptoticVector3 → AsymptoticVector3) : Raw :=
  Still.raw ⟨r, r.motion Y⟩

/-- Snapshot conclusions in nominal placement `Y`. -/
structure Photo (e : EvalParams) (r : Cassette)
    (Y : Bool → AsymptoticVector3 → AsymptoticVector3) : Prop
    extends PhotoPlacement e (r.motion Y) where
  window : (r.read Y).Window e.price
  supp : Function.support (r.read Y) ⊆ Chart.image (r.motion Y) (1 / 2)
  value (b) {p} : p ∈ tube (4 / 5) →
    let D := jacobianWithin univ (r.motion Y b) p
    r.read Y (r.motion Y b p) =
      (D.det⁻¹ • (D *ᵥ ccurl univ (r.w.N b) p),
       D *ᵥ r.badge.W b p, r.badge.a b p)

end Cassette

/-- One physical evaluation with fixed clock and comparison coordinates. -/
structure Shot where
  p : Playback
  e : EvalParams
  u : 𝓡
  r : Cassette

namespace Shot

variable (s : Shot)

def atTime (t : 𝓡) : Cassette :=
  { s.r with w := s.p.run s.e s.r.F s.r.w s.u t }

def motion (t : 𝓡) := (s.atTime t).motion (s.p.chart t)
def raw (t : 𝓡) := (s.atTime t).read (s.p.chart t)

/-- Material one-form in parcel labels. -/
def n (t : 𝓡) := (s.atTime t).w.N

def vel (t : 𝓡) := (s.raw t).vel (s.p.play.prog t) s.u

def showtime (T : ℝ) := thicken T s.p.line.span

/-- Run hypotheses. Fuel: tiny clock (for aliasing), or small curl. -/
structure Ready (W T : ℝ) (τ : 𝓡) : Prop where
  playback : s.p.OK s.e W T
  clock : ‖s.u‖ ≤ 1
  cassette : s.r.OK s.e τ
  fuel : ‖s.u‖ ≤ s.e.R⁻¹ ^ 6 ∨ s.r.w.SmallCurl s.e

end Shot

section
variable (p : Playback) (e : EvalParams) (u : 𝓡)

/-- Shot dependence. The full plot is visible in material coordinates
and far away; to observe everywhere in physical space, use a finer
disc. -/
structure Projection (r : 𝓡 → Cassette) (t : 𝓡) : Prop where
  plot : Cassette.Plot (fun z => (Shot.mk p e u (r z)).atTime t)
  motion (b x) : Disc (fun z => (Shot.mk p e u (r z)).motion t b x)
  exterior {x} : 1 < ‖x‖ → Disc (fun z => ((Shot.mk p e u (r z)).raw t).b x)
  raw {d : 𝓡} : ‖d‖ ≤ e.price⁻¹ →
    ∀ x, Disc (fun z => (Shot.mk p e u (r (d * z))).raw t x)

end

/-!
## A full series of launches and joins

Here is the exact launch comparison predicting the root output from
all the different depths (in particular greatest depth). Tension data
are on an open disc; we compare even the actual nonlinear solutions
on sufficiently tiny discs. There are also estimates on the natural
larger disc at each node.
-/

/-- Carry horizontal tags through a pass. -/
def Badge.carried (p : Pass) (B : Badge) : Badge where
  a b := p.load (B.a b)
  W b := p.load (p.h • B.W b)

namespace Cassette

structure Fit (e : EvalParams) (δ : ℝ) (τ : 𝓡) (c : Cassette) : Prop where
  spool : c.toSpool.Fit e δ
  badge : c.badge.OK e c.F τ
  horizontal : c.badge.Horizontal

/-- Input on a stress disc; physical tension `σ z`.
The impulse witness uses moment budget `K` and size parameter `δ`
(typically inverse depth). -/
structure Launch (e : EvalParams) (δ K : ℝ) (σ : 𝓡 → 𝓡) (c : 𝓡 → Cassette) : Prop where
  spool : Spool.Launch e δ (fun z => (c z).toSpool)
  weak : Spool.Weak e δ K (fun z => (c z).toSpool)
  badges : Badge.Plot (fun z => (c z).badge)
  badge {z} : ‖z‖ < 1 → (c z).badge.OK e (c z).F (σ z)
  horizontal {z} : ‖z‖ < 1 → (c z).badge.Horizontal

end Cassette

/-- Installed series. -/
structure Series where
  theater : Theater
  radius : 𝓡
  e : ℕ → EvalParams
  u : 𝓡

namespace Series

variable (s : Series)

abbrev loom := s.theater.L
abbrev top := s.loom.passes
abbrev base := s.theater.base s.radius
abbrev skein := s.theater.skein s.radius
abbrev pass := s.theater.pass
abbrev scale := s.skein.delta
abbrev squeeze := s.skein.squeeze

/-- Workspace radius W, time width T. -/
structure Good (W T : ℝ) : Prop where
  law : ∃ ε, s.theater.Law W ε
  work : 1 < W
  pos : 0 < s.radius
  norm : ‖s.radius‖ = 1
  ladder : s.theater.Ladder s.e
  clock : ‖s.u‖ ≤ 1
  rate : (s.e s.top).L⁻¹ ≤ T
  width : T ≤ s.loom.tick * s.theater.D.width

/-- Correction step from i+1 to i. -/
def descend (i : ℕ) (c : Cassette) : Cassette :=
  ⟨s.skein.advance s.e s.u i c.toSpool, c.badge.carried s.pass⟩

/-- Launch input at node i obtained by corrections down the spine. -/
def node (i : ℕ) (a : Cassette) : Cassette :=
  if h : i ≤ s.top then Nat.decreasingInduction (motive := fun _ _ => Cassette)
    (fun j _ => s.descend j) a h
  else a

lemma node_descend {i : ℕ} (hi : i < s.top) (a) :
    s.node i a = s.descend i (s.node (i + 1) a) := by
  rw [node, dite_eq_left hi.le, node, dite_eq_left (Nat.succ_le_of_lt hi)]
  exact Nat.decreasingInduction_succ_left _ _ hi hi.le

/-- Launch loop with arbitrary input, arbitrary twist. -/
def loop (i : ℕ) (d : 𝓡) (a : Cassette) : Shot :=
  ⟨s.theater.playback (s.base i) d (s.loom.short i), s.e i, s.u, a⟩

def short (i : ℕ) (a : Cassette) : Shot :=
  s.loop i 0 (s.node i a)

/-- Join i closes the gate at level i+1; uses label coordinates
of that level. -/
def join (i : ℕ) (a : Cassette) : Shot where
  p := s.theater.playback (s.base (i + 1)) 0 (s.loom.join i)
  e := s.e (i + 1)
  u := s.u
  r := let c := s.node (i + 1) a
       ⟨(s.skein.page (i + 1)).latch c.toSpool (s.e (i + 1)) s.u, c.badge⟩

/-- A seam of two physical solutions; includes parcel correspondence. -/
structure Seam (s₁ : Shot) (t₁ : 𝓡) (s₂ : Shot) (t₂ : 𝓡)
    (E : AsymptoticVector3 → AsymptoticVector3) : Prop where
  raw : s₂.raw t₂ = s₁.raw t₁
  motion (b) {p} : p ∈ tube (3 / 5) → s₂.motion t₂ b (E p) = s₁.motion t₁ b p
  n (b) {p} : p ∈ tube (3 / 5) → (jacobianWithin univ E p)ᵀ *ᵥ s₂.n t₂ b (E p) = s₁.n t₁ b p

/-- Caveat orientation of E: it takes parent labels to deeper
labels, not the other way around. -/
structure Linked (a : Cassette) : Prop where
  enter {i} : i < s.top →
    Seam (s.join i a) 0 (s.short i a) (s.loom.short i).time s.pass.E
  leave {i} : i < s.top →
    Seam (s.join i a) (s.loom.join i).time
      (s.short (i + 1) a) (s.loom.short (i + 1)).time id

end Series

namespace Shot

/-- Estimate on the same material evaluation across tension data.
`R * δ` is constant through depth changes. -/
def FarChange (f : 𝓡 → Shot) (T δ K : ℝ) : Prop :=
  ∀ z, ‖z‖ < 1 → ∀ t ∈ (f 0).showtime T, ∀ x : AsymptoticVector3, 1 < ‖x‖ →
    ‖((f z).raw t).b x - ((f 0).raw t).b x‖ ≤
      K * (f 0).e.L ^ 64 * ((f 0).e.R * δ) * δ ^ 3

end Shot

namespace Series

variable (s : Series)

/-- Fit at all nodes, used also for testing analyticity in other parameters. -/
def Fits (δ : ℝ) (τ : 𝓡) (a : Cassette) : Prop :=
  ∀ i, i ≤ s.top → (s.node i a).Fit (s.e i) (δ * s.scale i) τ

def hub (i : ℕ) (b : Bool) (x : AsymptoticVector3) := s.base i • room b x

end Series


namespace Cassette

variable {e : EvalParams} {δ K : ℝ}

lemma Fit.ok {a : Cassette} {τ} (h : a.Fit e δ τ) : a.OK e τ :=
  ⟨h.spool.state, h.spool.force, h.badge, h.spool.supp_N⟩

variable {σ : 𝓡 → 𝓡} {a : 𝓡 → Cassette}

lemma Launch.fit (h : Launch e δ K σ a) {z} (hz : ‖z‖ < 1) : (a z).Fit e δ (σ z) :=
  ⟨h.spool.fit hz, h.badge hz, h.horizontal hz⟩

lemma Launch.plot (h : Launch e δ K σ a) : Plot a :=
  ⟨h.spool.plot, h.badges⟩

end Cassette

namespace Series

@[simp] lemma node_top (s : Series) (a) : s.node s.top a = a := by
  rw [node, dite_eq_left le_rfl, Nat.decreasingInduction_self]

@[simp] lemma base_top (s : Series) : s.base s.top = s.radius :=
  s.theater.base_last _

end Series

end VorticityPreparation.LaunchDepth

end

end OAI.MathematicalPhysics.NavierStokes
