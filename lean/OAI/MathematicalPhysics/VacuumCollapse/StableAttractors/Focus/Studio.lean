module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Sides
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.NotesAPI

/-!
# Working states and edits in the focused recurrence

[V] K4, K7. Roughly:

* Start with a Session, ready to work on a new order. All lower
  orders solved.
* Arranging chords and ink gives Paved.
* Preparing the corner rows gives a Tunic (adds open nodes).
  Moreover at this point we are Prepared: regular mean residual there.
* When we have also canceled it we call the state Sounded;
  and when also phase has been solved, Lit.
* Finishing (fast solve including the column) gives a full solution through this tick.

Use these states also to track updates (trial, shifts, etc.).
Particularly in such updates the top-order exterior amplitude data
(`notes`) don't have to be populated yet.
We use all the invariants of each state **throughout all echoes**.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false
@[expose] public section
noncomputable section

open Veil ER Set Rows Job.Venue
open Corner hiding Pt

variable {c : Source.Config} {j : Job c} {v : j.Venue}

open Control

namespace World

/-- Only edit one tick. -/
def Touch (z : Tick) (w d : World j) : Prop := ∀ t ≠ z, w t = d t

/-- Only edit forks, at one tick. -/
structure Paint (z : Tick) (w d : World j) : Prop where
  touch : Touch z w d
  same : Parallel w d z

/-- Only edit at a tick, not changing the chords and ink there. -/
structure Hold (z : Tick) (w d : World j) : Prop where
  touch : Touch z w d
  chord : (w z).chord = (d z).chord
  ink : (w z).ink = (d z).ink

/-- Only edit in the resonance window. -/
def Window (N : ℕ) (w d : World j) : Prop :=
  ∀ t ∉ Icc (⟨N-4, true⟩ : Tick) ⟨N, true⟩, w t = d t

variable (v) (w : World j) (t : Tone)

/-- Amplitude cut values on exterior panel. -/
def epA (B : Branch) := v.mark B (w.scroll.A t)

/-- Phase cut values on exterior panel (for mean). -/
def epΦ (B : Branch) : Tag j ℝ :=
  fun i n => (w.ep n).φ t ∘ v.cutPt i B

/-- Amplitude cut values on corner panel. -/
def cpA (B : Branch) : Tag j (Ten ℂ) :=
  fun i n => (w.cp v i n).a t ∘ v.cutPt i B

/-- Phase cut values on corner panel (for mean). -/
def cpΦ (B : Branch) : Tag j ℝ :=
  fun i n => (w.cp v i n).φ t ∘ v.cutPt i B

/-- Phase gap (use at mean). -/
def gap (B : Branch) : Tag j ℝ :=
  epΦ v w t B - cpΦ v w t B

end World

namespace Track
open World

variable (s : Track j) (w : ℋ (World j)) (z : Tick)

/-- Positive order with all lower ticks solved.
When `pin` is enabled, when doing a primal tick we require that there is
literally no variation data yet. This lets us use literal echoes
(test a corner at echo zero, repeat throughout). -/
structure Session : Prop extends Canvas s w where
  step_pos : 0 < z.n
  lower (t : Tick) (_ : t < z) : s.Runs w t
  primal (_ : s.pin = true) (_ : z.δ = false) : Ev (w.primal = w)

/-- Trench invariant in place; codes set. -/
structure Paved : Prop extends Session s w z where
  reads : Ev (World.Reads s.r w z)
  dug : World.Dug s.K w z

/-- Open nodes (`Shell`); **not** yet requiring any exterior equations
`Wave` or `Eik`, mean equations in nodes, or matching at this tick. -/
structure Tunic : Prop extends Paved s w z, Shell s w z

/-- Regular mean residual in nodes; used to extract the global message. -/
structure Prepared : Prop extends Tunic s w z where
  regular (i : j.Id) (n : ℋ ℤ) :
    Coil.RegularMean (s.v.hub i s.b) s.K (w.coil i n) z

/-- Mean equations solved in both charts. -/
structure Sounded : Prop extends Tunic s w z where
  wave (t : Tone) (_ : t.tick = z) (_ : t.k = 0) : Ev (World.Wave s.v w t)
  mean (i : j.Id) (n : ℋ ℤ) : Coil.Mean (s.v.hub i s.b) (w.coil i n) z

/-- Eikonal solved, including matching. -/
structure Lit : Prop extends Sounded s w z where
  eik (t : Tone) (_ : t.tick = z) : Ev (World.Eik s.v w t)
  phaseSync (t : Tone) (_ : t.tick = z) : Ev (World.PhaseSync s.v w t)

/-- Aperture-zero or quiet-lower-column side condition for finishing. -/
def CanEnd : Prop :=
  ∀ (i : j.Id) (n : ℋ ℤ), Coil.CanFinish (s.v.hub i s.b) (w.coil i n) z

end Track

/-! ### Pin-shift interaction

Information used to compare across edits. In particular across
resonant edits (`Shift`, `Toggled`) in variation steps of even order ≥ 4. -/

namespace World
variable (v)

/-- Macro force in lab coordinates, internally. Value property in both regular charts. -/
structure Message (w : World j) (t : Tone) (f : TenF) : Prop where
  /-- Enough to continue equalities through a node axis. -/
  continuous (x : Pt) (_ : x ∈ interior j.arena) : ContinuousAt (pullTen j.base.phi f) x
  ext : EqOn (pullTen j.base.phi f) (w.extPanel.force j t) v.exterior
  node (i : j.Id) (n : ℤ) :
    EqOn (pullTen j.base.phi f ∘ j.echo n) ((w.cp v i n).force j t) (v.room i)

/-- Comparison after restoration, with or without phase solving.
Regular metric increment as specified by run `r`; singular part unchanged. -/
structure Repair (w d : World j) (t : Tone) (r : Aug.Run c ℝ) : Prop where
  touch : Touch t.tick w d
  metric : EqOn (d.extPanel.g t - w.extPanel.g t) (j.base.linPull r) j.arena
  sing (i : j.Id) (n : ℤ) :
    EqOn (d.snag v i n t) (w.snag v i n t) (v.room i)

end World

/-- Tip array at a given tick. -/
abbrev Horn (j : Job c) := j.Id → ℤ → Tip

/-- Calibrated beam in reference coordinates, on one branch.
`T` in absolute-duration normalization with no extra sign here:
`project` divides by absolute duration. -/
def Job.returned (j : Job c) (i : j.Id) (B : Branch) (T : Trace) (x : Pt) : Ten ℂ :=
  let y := (j.beam i).dec x
  if 0 < B.sgn * (x 0 - y 0) then j.project i y (x 0) (T y) else 0

namespace Panel

/-- Across a Train pin shift, the lower data agree except at side amplitude. -/
structure Swing (N : ℕ) (P Q : Panel) : Prop where
  g (t : Tone) (_ : t.tick < ⟨N, true⟩) : P.g t = Q.g t
  d (t : Tone) (_ : t.tick < ⟨N, true⟩) : P.d t = Q.d t
  φ (t : Tone) (_ : t.tick < ⟨N, true⟩) : P.φ t = Q.φ t
  a (t : Tone) (_ : t.tick < ⟨N, true⟩) (_ : t.tick ≠ ⟨N-1, true⟩) : P.a t = Q.a t

/-- The side-amplitude change at harmonic one is purely outgoing,
from the given outgoing tip data. -/
def Bursts (i : j.Id) (S : Set Pt) (N : ℕ) (P Q : Panel) (A : Tip) : Prop :=
  ∀ t : Tone, t.tick = ⟨N-1, true⟩ → t.k = 1 →
    EqOn (Q.a t - P.a t) (j.returned i .outgoing (A 1)) S

end Panel

namespace World

/-- Across a Train pin shift. At lower ticks, only amplitude
changes on both panels. At the top tick no changes on the exterior
panel, but both snag and node phase can change. -/
structure Shifted (v : j.Venue) (N : ℕ) (w d : World j) (A : Horn j) : Prop where
  window : Window N w d
  same : Parallel w d ⟨N, true⟩
  ext (n : ℤ) : Panel.Swing N (w.ep n) (d.ep n)
  node (i : j.Id) (n : ℤ) : Panel.Swing N (w.cp v i n) (d.cp v i n)
  beamExt (i : j.Id) (n : ℤ) : Panel.Bursts i (v.band i (2*j.w)) N (w.ep n) (d.ep n) (A i n)
  beamNode (i : j.Id) (n : ℤ) :
    Panel.Bursts i (v.beamlet i (2*j.w)) N (w.cp v i n) (d.cp v i n) (A i n)
  early (i : j.Id) (n : ℤ) (_ : n < 0) : A i n = 0

/-- The quiet-start pin analogue. Change of forks
giving a prescribed incoming phase change at cuts. -/
structure Toggled (v : j.Venue) (w d : World j) (t : Tone) (y : Signal j) : Prop where
  window : Window t.n w d
  parallel (z : Tick) : Parallel w d z
  incoming : Tag.Along (d.cpΦ v t .incoming - w.cpΦ v t .incoming) y

end World

namespace Track
open World

/-- Across a Train pin shift with selected input y.
`burst`: intensity law for side-amplitude change.
`jump`: snag and phase asymptotics of the change apply *even*
if we continue editing at variation order `N` and producing open
nodes. Thus we can use them for calibration and also use them
after restoration (incoming limit). -/
structure Shift (s : Track j) (N : ℕ) (w d : ℋ (World j)) (y : ℋ (Signal j))
    (A : ℋ (Horn j)) : Prop where
  shifted : Ev (Shifted s.v N w d A)
  burst (i : j.Id) (n : ℋ ℤ) (_ : Ev (0 ≤ n)) :
    Coil.Burst (s.v.hub i s.b) s.K N (s.v.tip s.u i) (y i n) (A i n)
  jump (u : ℋ (World j)) (_ : Ev (Touch ⟨N, true⟩ d u)) (_ : s.Shell u ⟨N, true⟩)
      (i : j.Id) (n : ℋ ℤ) (_ : Ev (0 ≤ n)) :
    Coil.Jump (s.v.hub i s.b) s.K N (y i n) (w.coil i n) (u.coil i n)

end Track

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
