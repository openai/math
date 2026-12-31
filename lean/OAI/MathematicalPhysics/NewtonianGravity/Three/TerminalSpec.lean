module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Site
public import OAI.MathematicalPhysics.NewtonianGravity.Three.PlaceSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Charts
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Crossing
public import OAI.MathematicalPhysics.NewtonianGravity.FastBox
public import OAI.MathematicalPhysics.NewtonianGravity.CenterVolume
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Fast

/-!
# Terminal specification for the encounter theorem (T)

The terminal connects an apocenter cut to the processor (entrance), or the processor
to an apocenter cut (exit). In both cases the **input variables to the solution**
include the processor base and the labels (orbital and longitude). The longitude label
is a longitude **increment**, measured from the processor frame, including the effect
of the turn along the column. Longitude is read from the ray direction of the isolated
end.

We use the global spin double cover both for the base at the processor and the
base at the apocenter cut. At the cut the base records sticking data and the frame
**of the ray** with the cut spin. We reconstruct the cut state by:

* combining the orbital labels with phase in an isolated cut chart;
* changing frame (from ray to cut);
* using `epochCrossing` for the physical reconstruction. This keeps precisely the
  isolated-cut coordinates: as in T.1, one has to re-solve the binary radius.

The spin convention allows unwrapped longitude labels and the unique lift of the
ray frame.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

namespace FastCenter

-- Optional instance cache for terminal labels (their center-coordinate factor).
-- Use with FastBox and standard structures.
scoped instance (d : ℕ) : FastBox (Center d) := {}

end FastCenter

open Two Final NC Filter
open scoped Topology Real FastCenter FastNormed FastBox FastBoxCLM FastCoord FastCore

set_option maxSynthPendingDepth 3

variable {D : Dim}

namespace RayCut

/-- Cut readings in wave coordinates. Label includes phase. -/
abbrev Pt (D : Dim) := D.Base × HyperLabel D.d

variable (I : D.Idx) (C : HyperChart D.d) (x : D.Inputs × Pt D)

/-- Coordinates used for the inverse chart lookup. -/
def target : Param × HyperLabel D.d :=
  (x.1.α I x.2.1, x.2.2)

def loc : Loc D.d :=
  ((target I x).1, C.coord (target I x))

/-- Crossing coordinates. -/
def args : D.Args :=
  let z := loc I C x
  (x.1, D.yaw (-C.yaw z) x.2.1, (pairsPC _).symm z.2)

/-- Open reading domain; as usual the field parameters can even be zero. -/
def dom : Set (D.Inputs × Pt D) :=
  {y | y.1.Good I y.2.1 ∧ target I y ∈ C.target ∧
    args I C y ∈ (epochCrossing I C.cut).dom}

def point : D.TS := epochPoint I C.cut (args I C x)

/-- Actual centered physical state. -/
def state : D.State := (epochCrossing I C.cut).emb (args I C x)

end RayCut

namespace Terminal

/-- Shift a longitude label. -/
def shift {d : ℕ} (θ : ℝ) (b : HyperLabel d) : HyperLabel d :=
  (b.1, b.2 + θ)

def laps (m : ℤ) : ℝ := 2 * π * m

/-- Physical parameters and (base, labels). -/
abbrev Args (D : Dim) := D.Coords (HyperLabel D.d)

/-- Processor virtual pairs; cut base and phase. -/
abbrev Solution (D : Dim) := D.Z × D.Base × ℝ

end Terminal

/-- Data in T. The branch as a function of the arguments is `term`.
Like the charts themselves, it can depend on index and all settings. -/
structure Terminal (D : Dim) extends TerminalSite D where
  rule : CK.Rule D
  microcode : ℕ
  charts : ℕ → Setting D → D.Charts
  term : Access D.d → ℕ → Setting D → Terminal.Args D → Terminal.Solution D

namespace Terminal

variable (t : Terminal D) (S : Setup D) (k : Knobs)
  (a : Access D.d) (n : ℕ) (s : Setting D)

/-- Reference terminal labels at the installed parameters with this wide placement. -/
def labels (X : Rn D.d) : HyperLabel D.d :=
  let v := t.read a n (t.plant.p, t.rule.full n s a.out, X)
  (v.1.1, s.turn k n a.out + v.2)

/-- Settings condition (good, including installation-specific microcode). -/
abbrev Configured : Prop := s.Ready S k t.microcode n

/-- Window condition on the longitude and orbital labels. Allows approximations to X
and to the matches themselves: the orbit window has a buffer bigger than any fixed
multiple of L^(−7A), and the turn window similarly compared to L^(−A). -/
structure Window (ν r : ℝ) (b : HyperLabel D.d) (X : Rn D.d) : Prop where
  narrow : dist X a.X ≤ ν * t.rad a
  orbit : dist b.1 (t.labels k a n s X).1 ≤ r * scaleL n ^ (-6.8 * k.A)
  turn : ∃ m, |b.2 - (t.labels k a n s X).2 - laps m| ≤ r * scaleL n ^ (-0.999 * k.A)

/-- Variable-width terminal zone in a fixed environment. -/
structure Zone (K : D.Env) (ν r : ℝ) (x : Args D) (X : Rn D.d) : Prop where
  config : t.Configured S k n s
  axis : a.Axis t.plant (s.head.axis a.out)
  near : S.Near t.j K n (r * scaleL n ^ (-6.99 * k.A)) x.1.1 x.1.2 x.2.1
  window : t.Window k a n s ν r x.2.2 X

/-- Terminal zone for the guarantees of T. -/
abbrev Point (K : D.Env) := t.Zone S k a n s K 0.5 1

def dom (K : D.Env) : Set (Args D) :=
  {x | ∃ X, t.Point S k a n s K x X}

def box (x : Args D) : D.Box := (x.2.1, (t.term a n s x).1)

/-- Complete cut readings. -/
def cut (x : Args D) : D.Inputs × RayCut.Pt D :=
  let v := t.term a n s x
  (D.physical n x.1.1 x.1.2, v.2.1, x.2.2.1, v.2.2)

/-- State at the processor. -/
def processor (x : Args D) : D.State :=
  (t.charts n s).emb a.out x.1.1 x.1.2 (t.box a n s x)

/-- State at the apocenter cut. -/
def state (x : Args D) : D.State :=
  RayCut.state S.idx a.chart (t.cut a n s x)

def dz (x : Args D) : HyperLabel D.d →L[ℝ] D.Z :=
  fderiv ℝ (fun b => (t.term a n s (x.1, x.2.1, b)).1) x.2.2

def dPhase (x : Args D) : ℝ :=
  deriv (fun θ => (t.term a n s (x.1, x.2.1, x.2.2.1, θ)).2.2) x.2.2.2

/-- Aperture scale: τ³/(κ L^(1.005A)), κ=L^(.019A). -/
def aperture : ℝ :=
  t.τ n ^ 3 / scaleL n ^ (1.024 * k.A)

/-- Density of standard-pair volume per unit label volume (fixed base). -/
def density (x : Args D) : ℝ :=
  (t.charts n s).S x.1.1 x.1.2 x.2.1 ^ D.d * jac (t.dz a n s x)

/-- The cut base is aligned: frame relation by shortest rotation from the yawed
processor frame to the cut pole (and equality of frames in the plane), with spinor
sheet selected. -/
def Aligned (b : D.Base) (θ : ℝ) (w : D.Base) : Prop :=
  0 < Spinor.dot (Spinor.yaw θ b.2) w.2 ∧
  Symp.canon _ (Spinor.yaw θ b.2) w.2 = 0

/-- Local physical solution. -/
structure Realizes (cost : ℝ) (x : Args D) : Prop where
  cut : t.cut a n s x ∈ RayCut.dom S.idx a.chart
  aligned : Aligned x.2.1 x.2.2.2 (t.term a n s x).2.1
  pass : D.Pass S.idx (x.1.1.mass S.idx) (scaleL n)⁻¹ cost a.out
    (t.processor a n s x) (t.state S a n s x)

/-- Properties at a point. Analytic bounds on buffers in all smooth arguments;
in particular the base-transport error bound applies to the full spinor (spin
and frame, given the longitude label). Nonzero phase derivative implies strict
monotonicity throughout a longitude interval for fixed remaining arguments. -/
structure GoodAt (B : ℝ) (x : Args D) : Prop where
  realizes : ∀ᶠ y in 𝓝 x, t.Realizes S a n s (scaleL n ^ (100 * k.A)) y
  z : ABound (scaleL n ^ (-8 * k.A)) (fun y => (t.term a n s y).1) x
    (scaleL n ^ (-k.A / 8000))
  base : ABound (scaleL n ^ (-8 * k.A))
    (fun y => (t.term a n s y).2.1 - D.yaw y.2.2.2 y.2.1) x
    (scaleL n ^ (-1 + 100 * k.A))
  estimate : ABound (scaleL n ^ (-8 * k.A)) (t.term a n s) x B
  bij : Function.Bijective (t.dz a n s x)
  inv : ‖(t.dz a n s x).inverse‖ ≤ scaleL n ^ (100 * k.A)
  density : t.density a n s x ∈
    Set.Icc (B⁻¹ * t.aperture k n) (B * t.aperture k n)
  phase : |t.dPhase a n s x| ∈
    Set.Icc (B⁻¹ * t.aperture k n) (B * t.aperture k n)

/-- Branch specifications, except cut uniqueness. The uniqueness theorem
will discharge that clause. -/
structure Local (B : ℝ) (J : Set (D.Inputs × RayCut.Pt D))
    (s₀ : Set (Args D)) : Prop where
  point : ∀ x ∈ s₀, t.GoodAt S k a n s B x
  image : ∀ x ∈ s₀, t.cut a n s x ∈ J
  equivariant (g : D.Symmetry) (hg : g.Diag) (x) (hx : x ∈ s₀)
      (hy : g.coords x ∈ s₀) :
    let v := t.term a n s x
    t.term a n s (g.coords x) = (v.1, g.base v.2.1, v.2.2)
  laps (m : ℤ) (x) (hx : x ∈ s₀) :
    let v := t.term a n s x
    t.term a n s (x.1, x.2.1, shift (laps m) x.2.2) =
      (v.1, D.yaw (laps m) v.2.1, v.2.2)
  box_inj {x y} (hx : x ∈ s₀) (hy : y ∈ s₀) (hp : x.1 = y.1)
      (h : t.box a n s x = t.box a n s y) :
    ∃ m, y.2.2 = shift (Terminal.laps m) x.2.2

/-- Properties on the full branch for fixed settings. -/
structure Branch (B : ℝ) (J : Set (D.Inputs × RayCut.Pt D))
    (s₀ : Set (Args D)) : Prop extends t.Local S k a n s B J s₀ where
  cut_inj {x y} (hx : x ∈ s₀) (hy : y ∈ s₀) (hp : x.1 = y.1)
      (h : t.state S a n s x = t.state S a n s y) :
    (t.box a n s y = t.box a n s x ∨ t.box a n s y = D.deckBox (t.box a n s x)) ∧
      ∃ m, y.2.2 = shift (Terminal.laps m) x.2.2

/-- Report the terminal solution (including both processor offset and cut coordinates)
as well as the physical state at the cut in encounter units. -/
def report (x : Args D) : Solution D × D.State :=
  (t.term a n s x, t.state S a n s x)

abbrev ReportJet (D : Dim) :=
  (Solution D × D.State) × (Args D →L[ℝ] Solution D × D.State)

def jet (x : Args D) : ReportJet D :=
  (t.report S a n s x, fderiv ℝ (t.report S a n s) x)

/-- Relation for prediction. The query may use any centering X that works.
For example X can come from the reference words themselves; they can approximate
matched narrow coordinates much less accurately than the prediction requested.
Settings include the header. Predict the jet of the report.
We don't ask to predict on arbitrarily large lifts of a longitude. -/
def Query (K : D.Env) (x : Args D × Rn D.d)
    (y : ReportJet D) : Prop :=
  t.Point S k a n s K x.1 x.2 ∧
  |x.1.2.2.2| ≤ scaleL n ^ 10 ∧
  y = t.jet S a n s x.1

/-- Uniform branch guarantee. -/
def Valid (K : D.Env) : Prop :=
  ∃ B > 0, ∃ J : Set (D.Inputs × RayCut.Pt D), IsCompact J ∧
    J ⊆ RayCut.dom S.idx a.chart ∧ ∀ᶠ n in atTop, ∀ s,
      t.Branch S k a n s B J (t.dom S k a n s K)

structure Works (K : D.Env) : Prop where
  branch : t.Valid S k a K
  predict : Predict (k.lo 21000) (k.hi 21000) 100
    (fun n s => t.Query S k a n s K)
  input : ∀ᶠ n in atTop, ∀ s x y, t.Query S k a n s K x y → ‖x‖ ≤ scaleL n ^ 10

structure Spec : Prop where
  site : t.toTerminalSite.Spec S k
  placement : CK.PlaceSpec k (fun out _ => t.band out) t.rule
  works : ∀ a : Access D.d, a.Valid t.plant →
    ∀ K, Dim.Bounded S.idx K → t.Works S k a K

/-! ## Additional definitions for the uniqueness proof -/

variable (K : D.Env)

def buffer : Set (Args D) :=
  {x | ∃ X, t.Zone S k a n s K 0.75 4 x X}

/-- If two labels have the same orbit component, we can connect them by
varying longitude in a single buffered interval. -/
def Overlap : Prop :=
  ∀ x y X Y, t.Point S k a n s K x X → t.Point S k a n s K y Y →
  y.2.2.1 = x.2.2.1 →
    ∃ m, ∀ θ ∈ Set.uIcc x.2.2.2 (y.2.2.2 + laps m),
      t.Window k a n s 0.75 4 (x.2.2.1, θ) X

def Buffered : Prop :=
  ∀ K, Dim.Bounded S.idx K →
    ∃ B > 0, ∃ J : Set (D.Inputs × RayCut.Pt D), IsCompact J ∧
      J ⊆ RayCut.dom S.idx a.chart ∧ ∀ᶠ n in atTop, ∀ s,
        t.Local S k a n s B J (t.buffer S k a n s K) ∧ t.Overlap S k a n s K

end Terminal
end OAI.MathematicalPhysics.NewtonianGravity.Three
