module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.EvalPack
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Nodes
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.Venue.SecondConicVoice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Screen
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Shift
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Gate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Macro

/-!
# Complete formal data for focused radiation

For the three applications (training, carving, probing) we construct
internally finite formal expansions with equations to every standard
order. They solve the mean + optical + wave-amplitude formal problem on
the exterior, the corner problem at each node, and conform to the trench
and incoming conditions near the past end. They match on overlap; all
echoes are included.

`Runs` specifies solving at a standard tick; `Atlas` the whole
formal solution we want to evaluate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false
@[expose] public section
noncomputable section

open Veil ER
open Corner hiding Pt
open Rows
open Set Filter Topology

variable {c : Source.Config} {j : Job c}

/-! ### Series data -/

/-- Exterior amplitude data at one tick, indexed by harmonic.
Data with inadmissible harmonic index don't enter the scroll (but
are still subject to `Suitable` etc.). -/
abbrev Notes := ℤ → Pt → Ten ℂ

/-- Port fields for the aligned equation. -/
abbrev Ink := Pt → Ports ℝ

/-- Corner data at one tick and one instance of a node. -/
abbrev Fork := Face → Front → ℤ → Pt → ℂ

/-- All data at one tick. -/
def Leaf (j : Job c) :=
  Chord c × Ink × ScalF × Notes × (j.Id → ℤ → Fork)

namespace Leaf

-- For inheriting instances on this large product of function spaces

set_option synthInstance.maxSize 1024

instance : AddCommGroup (Leaf j) := inferInstanceAs (AddCommGroup (_ × _))
instance : Module ℝ (Leaf j) := inferInstanceAs (Module ℝ (_ × _))

variable (x : Leaf j)

def chord := x.1
def ink := x.2.1
def phase := x.2.2.1
def notes := x.2.2.2.1
def fork := x.2.2.2.2

end Leaf

/-- An entire expansion. -/
abbrev World (j : Job c) := Tick → Leaf j

namespace World
variable (w : World j)

def scroll : Scroll c where
  metric t := (w t).chord.metric
  slots t := (w t).chord.slots
  profile t := (w t).chord.profile
  phase t := (w t).phase
  amp l := ⟨fun i x => (w i.tick).notes i.k x l⟩

def ink : Codes := fun t => (w t).ink

/-- Pencil on the exterior. -/
def pen : Pencil Sheet := w.scroll.pen w.ink

end World

/-- From node coordinates to aligned, including the echo. -/
def Job.here (j : Job c) (i : j.Id) (n : ℤ) (x : Pt) :=
  j.echo n ((j.beam i).a.lab x)

namespace World

/-- Node data. Background is always supplied from scroll and ink:
composing with `here`, e.g., the regular metric (keeping aligned
tensor components). -/
def coil (w : World j) (i : j.Id) (n : ℤ) : Coil
  | .bg (.bulk l) => ⟨fun s x => coef s (w.scroll.G l) (j.here i n x)⟩
  | .bg (.port l) => ⟨fun s x => coef s (w.ink.P l) (j.here i n x)⟩
  | .front f l => ⟨fun s => (w s.tick).fork i n f l s.k⟩

/-- Kill all variations. -/
def primal (w : World j) : World j :=
  fun z => if z.δ then 0 else w z

end World

/-! ### Basic estimates and regularity

A persistent condition (`Healthy`), even during intermediate
stages of calculation. Built up from conditions for each part
of a single leaf.
-/

variable (v : j.Venue) (K : Scale)

namespace Chord

def Beat (j : Job c) (late : Bool) (g : Chord c) : Prop :=
  if late then g.Late else g.Periodic j

structure Apt (j : Job c) (K : Scale) (g : ℋ (Chord c)) : Prop where
  tame : Both K (Tame j) g
  smooth : Ev (COn ⊤ g.metric j.arena)
  profile : Ev (COn ⊤ g.profile univ)
  slots : Ev (COn ⊤ g.slots univ)

end Chord

structure Ink.Apt (j : Job c) (K : Scale) (f : ℋ Ink) : Prop where
  smooth : Ev (COn ⊤ f j.base.D)
  bound (x : ℋ Pt) (_ : Ev (x ∈ j.base.D)) : K.g.Sym ⊤ f x 1 1

structure ClearPhase (f : ℋ ScalF) : Prop where
  smooth : Ev (COn ⊤ f v.exterior)
  bounds : Both K (Scroll.Bounds v 1) f
  inc : Both K v.IncPhase f

/-- Like `Job.tubes`; for the angle uses chordal distance
(Euclidean), as opposed to sup norm. -/
def Job.Venue.rays (e : ℝ) : Set Pt := {x | ∃ i n y,
  y ∈ (v.hub i 0).cap e ∧ (j.echo n x) 0 ≤ (j.beam i).hi ∧
    (j.beam i).a.fire j.G y ((j.echo n x) 0) = j.echo n x}

/-- Germ support on tubes of every fixed width above `b`. -/
def Aim {E : Type} [Zero E] (b : ℝ) (f : ℋ (Pt → E)) : Prop :=
  ∀ e : ℝ, b < e → Ev (∀ x ∈ v.exterior, x ∉ v.rays e → f =ᶠ[𝓝 x] 0)

structure FineAmp (b : ℝ) (f : ℋ (Pt → Ten ℂ)) : Prop where
  smooth : Ev (COn ⊤ f v.exterior)
  bounds : Both K (Scroll.Bounds v (fun x => j.ρ x ^ j.m)) f
  aim : Aim v b f

def Echoing (j : Job c) (late : Bool) (f : j.Id → ℤ → Fork) : Prop :=
  if late then ∀ i, ∀ n < 0, f i n = 0
  else ∀ i n, f i n = f i 0

variable (pin : Bool) (b : ℝ)

/-! Add time behavior, parity etc., to get the leaf invariant. -/

structure Chord.Suitable (j : Job c) (K : Scale) (pin : Bool) (z : ℋ Tick)
    (g : ℋ (Chord c)) : Prop extends Apt j K g where
  odd : Ev (Odd z.n → g = 0)
  beat : Ev (Beat j (pin && z.δ) g)
  carve : j.order ≠ 1 → Ev (z ≠ 0 → g.profile = 0)

structure Ink.Suitable (j : Job c) (K : Scale) (pin : Bool) (z : ℋ Tick)
    (d : ℋ Ink) : Prop extends Apt j K d where
  odd : Ev (Odd z.n → d = 0)
  beat : Ev (Rhythm j (pin && z.δ) d)

structure SuitablePhase (z : ℋ Tick) (φ : ℋ ScalF) : Prop
    extends ClearPhase v K φ where
  odd : Ev (Odd z.n → φ = 0)
  beat : Ev (Scroll.Repeat v (pin && z.δ) φ)

structure Notes.Suitable (z : ℋ Tick) (a : ℋ Notes) : Prop where
  mean : Ev (a 0 = 0)
  real : Ev (∀ k, a (-k) = star (a k))
  beat : Ev (∀ k, Scroll.Repeat v (pin && z.δ) (a k))
  fine (k : ℋ ℤ) : FineAmp v K b (a k)

/-- Admissible leaf data, for `Healthy`. Only echoing for the
corner fields. -/
structure Leaf.Safe (z : ℋ Tick) (x : ℋ (Leaf j)) : Prop where
  chord : Chord.Suitable j K pin z x.chord
  ink : Ink.Suitable j K pin z x.ink
  phase : SuitablePhase v K pin z x.phase
  notes : Notes.Suitable v K pin b z x.notes
  echo : Ev (Echoing j (pin && z.δ) x.fork)

/-- Prescribed base optical phase on exterior tubes (through
`4*w`, with echo time subtracted). -/
def Fundamental (φ : ScalF) : Prop :=
  ∀ i n x, x ∈ v.exterior →
    j.echo n x ∈ (j.beam i).tube j.G (4*j.w) →
      φ x = (j.beam i).phase (j.echo n x)

def Job.ink (j : Job c) : Ink :=
  fun x => Ports.mk (j.base.ice.data x) 0

namespace World

/-- Any leaf has good data. Finiteness and subpower limit on depth.
Basic normalizations at the zeroth tick. Not yet enforcing any
residual equations. -/
structure Healthy (w : ℋ (World j)) : Prop where
  safe (z : ℋ Tick) : Leaf.Safe v K pin b z (w z)
  finite : Ev ((Function.support w).Finite)
  depth (z : ℋ Tick) (_ : Ev (w z ≠ 0)) : K.Bd 0 (fun [Cur] => (z.n : ℝ))
  chord : Ev ((w 0).chord = j.chord)
  ink : Ev ((w 0).ink = j.ink)
  fundamental : Ev (Fundamental v (w 0).phase)

end World

/-! ### Matching and estimates -/

/-- Exterior eikonal workspace. -/
def Job.Venue.optics :=
  v.exterior ∩ j.tubes (2*j.w)

/-- Overlap near box. Puncture required. -/
def Job.Venue.gate (i : j.Id) (n : ℤ) : Set Pt :=
  {x | x ∈ v.exterior ∧
    j.echo (-n) x ∈ j.spot i (2*v.half) ∧
    (v.hub i 0).home (j.echo n 0) x ∈ (v.hub i 0).punct}

namespace World

/-- Match the exterior amplitude on the gate (against
corner amplitude divided by radius). -/
def AmpSync (w : World j) (t : Tone) : Prop :=
  ∀ i n l,
    EqOn (coef t (w.scroll.amp l))
      (coef t ((w.coil i n).labA (v.hub i 0) (j.echo n 0) l)) (v.gate i n)

/-- Match the exterior phase on gate intersect optics. -/
def PhaseSync (w : World j) (t : Tone) : Prop :=
  ∀ i n,
    EqOn (coef t w.scroll.phase.sheet)
      (coef t ((w.coil i n).labΦ (v.hub i 0) (j.echo n 0) none))
      (v.gate i n ∩ v.optics)

def Sync (w : World j) (t : Tone) : Prop :=
  AmpSync v w t ∧ PhaseSync v w t

/-- Bounds for using the corner outer fields away from axes. -/
def Far (h : Hub) (K : Scale) (q : ℋ Coil) (t : ℋ Tone) : Prop :=
  ∀ (l : Front) (d : ℝ), 0 < d → ∀ x : ℋ Pt, Ev (x ∈ h.dom ∧ d ≤ rad x) →
    K.g.Sym ⊤ (coef t (q (.front .outer l))) x 1 1

/-- Matching and estimates needed through saturation, e.g.,
`slim`: corner evaluation bounds. -/
structure Lite (w : ℋ (World j)) (t : ℋ Tone) : Prop where
  sync : Ev (Sync v w t)
  slim (i : j.Id) (n : ℋ ℤ) : Coil.Slim (v.hub i b) K (w.coil i n) t
  far (i : j.Id) (n : ℋ ℤ) : Far (v.hub i b) K (w.coil i n) t

/-! ### Solution conditions -/

/-- Port assignment by Taylor coefficients; includes target and
circle-mean feedback (see `Monitor`). -/
def Reads (r : Target) (w : World j) (z : Tick) : Prop :=
  w.ink z = w.scroll.codes j r z

def Eik (w : World j) (t : Tone) : Prop :=
  EqOn (coef t w.pen.eik) 0 v.optics

def Wave (w : World j) (t : Tone) : Prop :=
  ∀ l, EqOn (coef t (w.pen.wave l)) 0 v.exterior

/-- Trench: invariant for the regular series (velocity and high
cusp remainder; see `Second.Tail.Trench`). -/
def Dug (K : Scale) (w : ℋ (World j)) (z : Tick) : Prop :=
  Both K (fun G I a => Trench j G I a z) w.scroll.toLogbook

variable (e : Tick) (u : ℋ (Harp j)) (r : ℋ Target)

/-- Incoming amplitude prescription at a tone. -/
def Incident (w : ℋ (World j)) (t : Tone) : Prop :=
  Both K (fun G I (a : ℋ (Harp j × Scroll c)) =>
    v.IncAmp G I e a.1 a.2.toLogbook t (a.2.A t)) (u, w.scroll)

/-- Solution conditions at the standard tick `z` (for `works`,
through that tick). `b`: limiting aperture; `e`: insertion tick;
`u`: leading data; `r`: target. -/
structure Runs (w : ℋ (World j)) (z : Tick) : Prop where
  reads : Ev (Reads r w z)
  dug : Dug K w z
  eik (t : Tone) (_ : t.tick = z) : Ev (Eik v w t)
  wave (t : Tone) (_ : t.tick = z) : Ev (Wave v w t)
  incident (t : Tone) (_ : t.tick = z) : Incident v K e u w t
  sync (t : Tone) (_ : t.tick = z) : Ev (Sync v w t)
  works (i : j.Id) (n : ℋ ℤ) : Coil.Works (v.hub i b) K (w.coil i n) z

/-- Opening behavior. Quiet before insertion; leading amplitude
prescription at insertion (see `Starts` for the node condition,
in particular prescribing the outer wave). Componentwise tick
order — so, for instance, when inserting in the primal this
doesn't impose anything on the variation. -/
structure Opening (w : ℋ (World j)) : Prop where
  quiet (z : Tick) (_ : z ≤ e) (_ : z ≠ 0) :
    Ev ((w z).chord = 0 ∧ (w z).phase = 0 ∧ (w z).ink = 0)
  mute (t : Tone) (_ : t.tick < e) :
    Ev (w.scroll.A t = 0)
  enters (t : Tone) (_ : t.tick = e) (i : j.Id) (n : ℋ ℤ) :
    Ev (EqOn (w.scroll.A t ∘ j.echo n) (v.strum u i t.k)
      (v.exterior ∩ (j.beam i).tube j.G (2*j.w)))
  tip (i : j.Id) : Tip.OK (v.hub i b) K e (v.tip u i)
  starts (i : j.Id) (n : ℋ ℤ) :
    Coil.Starts (v.hub i b) (w.coil i n) e (v.tip u i)

/-- Outer corner amplitudes absent at second primal order
(used in Training). -/
def Halt (w : ℋ (World j)) : Prop :=
  ∀ (i : j.Id) (n : ℋ ℤ), Coil.NoTwo (v.hub i b) (w.coil i n)

/-- Full formal solution. Solve at all standard ticks; keep
matching and estimates through *all* tones. -/
structure Atlas (w : ℋ (World j)) : Prop extends Healthy v K pin b w where
  runs (z : Tick) : Runs v K b e u r w z
  lite (t : ℋ Tone) : Lite v K b w t
  opening : Opening v K b e u w

end World

namespace World

/-! ### Stabilization or carving -/

/-- Full primal, and availability of derivative series on demand,
for admissible targets. -/
structure Armed (u : ℋ (Harp j)) (w : ℋ (World j)) : Prop
    extends Atlas v K true 0 ⟨j.order, false⟩ u Target.zero w where
  base : Ev (w.primal = w)
  halt : j.order = 1 → Halt v 0 w
  response (r : ℋ Target) (_ : Admissible j K r) :
    ∃ w' : ℋ (World j), Ev (w'.primal = w) ∧ Atlas v K true 0 ⟨j.order, false⟩ u r w'

/-- For Carve: polynomial interpolation property on a parameter
disk. Includes mild count and weight Lipschitz bounds (for degrees
in use) to permit comparison at negligibly-close parameters. -/
structure Band {N : ℕ} (w : ℋ (X N → World j)) : Prop where
  fits : Ev (∀ t : Tick, Nodes.Fits t.degree (fun x => w x t))
  mild (t : ℋ Tick) (_ : Ev (∃ x, ‖x‖ ≤ 1 ∧ w x t ≠ 0)) :
    ∃ b : ℋ ℝ, K.Bd 0 b ∧ Ev ((Nodes.count N t.degree : ℝ) ≤ b ∧
      ∀ i : Nodes.Idx N t.degree, ∀ x y : X N, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
        dist (Nodes.wt x i) (Nodes.wt y i) ≤ b * dist x y)

/-! ### Probe -/

def Allowed (t : Tone) : Prop := t.δ = true ∧ |t.k| = 1

/-- Shape restriction for a pure variation with first harmonics
only (on amplitudes). Includes vanishing of singular mean and
quiet outer phase. -/
structure Solo (w : World j) : Prop where
  quiet (z : Tick) (_ : z ≠ 0) :
    (w z).chord = 0 ∧ (w z).ink = 0 ∧ (w z).phase = 0
  notes (t : Tone) (_ : ¬ Allowed t) : w.scroll.A t = 0
  amp (i : j.Id) (n : ℤ) (f : Face) (l : IdS) (t : Tone) (_ : ¬ Allowed t) :
    Vanishes (f.zone (v.hub i 0)) ((w.coil i n).amp f l) t
  sing (i : j.Id) (n : ℤ) (f : Face) (l : IdS) (t : Tone) :
    Vanishes (f.zone (v.hub i 0)) ((w.coil i n).sing f l) t
  chi (i : j.Id) (n : ℤ) (B : Branch) (t : Tone) (_ : t ≠ 0) :
    Vanishes (v.hub i 0).punct ((w.coil i n).chi .outer B) t

/-- Relative phase convention: outer amplitudes in the second
expansion turned by minus a quarter revolution. -/
structure Pair (w d : World j) : Prop where
  notes (t : Tone) : d.scroll.A t = t.cis (-Real.pi / 2) • w.scroll.A t
  amp (i : j.Id) (n : ℤ) (t : Tone) (l : IdS) :
    coef t ((d.coil i n).amp .outer l) =
      t.cis (-Real.pi / 2) • coef t ((w.coil i n).amp .outer l)

/-- Probe solution, to be paired with a second one via `Pair`. -/
structure Single (u : ℋ (Harp j)) (w : ℋ (World j)) : Prop
    extends Atlas v K false b ⟨1, true⟩ u Target.zero w where
  solo : Ev (Solo v w)

end World

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
