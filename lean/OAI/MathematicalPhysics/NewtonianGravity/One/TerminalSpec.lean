module

public import OAI.MathematicalPhysics.NewtonianGravity.One.InputSpec
public import OAI.MathematicalPhysics.NewtonianGravity.One.FlightSpec
public import OAI.MathematicalPhysics.NewtonianGravity.One.ImageDefs
public import OAI.MathematicalPhysics.NewtonianGravity.One.Defs

/-!
# Terminal interface (§J.4)

A dispatch connects the processor (its input or output section) to an
apocenter on the same side. Feed a look (orbital labels and longitude
deviation), as well as energy, angular momentum, and seat. Receive

* the virtual coordinates at the processor;
* initial data for §K (true apocenter, physical orientation).

We use a cut-state map on the **processor coordinates**, with virtuals
replacing looks. This gives particularly direct flux identities: no
terminal density factors need to be computed. The connection here is a
short `Stint` in the appropriate direction.

The estimate comparing K launches to straight data is before
propagation: it uses isolated asymptotic values from the launch. For
the actual orbit comparison through many revolutions see Half. We've
prepared §K validity including the cutoff requirement, though of course
not the clearance during propagation. The K constants must depend on
which isolated access is in use (we have asked for the cut sufficiently
far out **as a function of** the bounds there). Hence we include a
discrete badge of finite range per design/test.

We work in micro-neighborhoods, uniform over encounters, panels and
group coordinates; in all smooth data here the panel stays fixed.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One

open Set Filter NC
open Three (Dim)
open scoped RealInnerProductSpace FastNormed FastBox FastVolume

/-- Reset out of a frame; last-coordinate labels are unchanged. -/
def Gr.resetView {D : Dim} {F : Type} (g : Gr D.d) (x : View D F) : View D F :=
  (g.resetEnergy x.1, g.resetFull x.2.1, x.2.2)

abbrev Call (D : Dim) := View D (Look D.d)

/-- K constants. -/
structure Permit where
  j : ℝ
  R : ℝ
  S : ℝ
  C : ℝ
  deriving Inhabited

/-- Data and maps provided for one terminal branch. -/
structure Dispatch (D : Dim) where
  badge : ℕ
  permit : Permit
  work : ℝ
  good : Set (Call D)
  z : Call D → D.Z
  launch : Call D → K.Input D.Ext D.d
  state : View D D.Z → Phase D.Body D.d

instance (D : Dim) : Inhabited (Dispatch D) :=
  ⟨⟨0, default, 0, ∅, 0, 0, 0⟩⟩

variable {D : Dim}

/-- Reference look (zero longitude deviation). -/
def Panel.look (p : Panel D) (s : Side) : Look D.d :=
  ((p.tip s).orbit, 0)

/-- Reference call. -/
def Panel.call (p : Panel D) (s : Side) (g : Gr D.d) : Call D :=
  (0, (0, Seat.center D.p g), p.look s)

def Dispatch.card (d : Dispatch D) (x : Call D) : View D D.Z :=
  (x.1, x.2.1, d.z x)

def Dispatch.dz (d : Dispatch D) (x : Call D) : Look D.d →L[ℝ] D.Z :=
  fderiv ℝ (fun b => d.z (x.1, x.2.1, b)) x.2.2

namespace Problem

/-- Sticking data, split velocity, asymptotic binary ray, binding (minus energy). -/
abbrev Signal (D : Dim) :=
  Y D.Ext D.d × (V D.d × Geographic.Ray D.d) × ℝ

namespace Query

variable {P : Problem} (q : P.Query) (p : Panel P.D) (s : Side)

/-- §K signal at a launch. -/
def signal (u : K.Input P.D.Ext P.D.d) : Signal P.D :=
  let (v, b) := K.far P.t P.m q.site s u.1
  (u.2, (v, b.ray), - b.H (P.t.k P.m))

/-- Spinor with scheduled longitude shift. -/
def shifted (c : Seat P.D.p P.D.d) : Spinor P.D.d :=
  Spinor.yaw (p.angle s) ((q.enc p).w c)

/-- Straight prediction. -/
def image (x : Call P.D) : Signal P.D :=
  let y := (q.enc p).y x.2.1.1 x.2.1.2
  let U := P.t.units P.m q.site y x.1
  let f := P.t.image P.m q.site s q.sign U (q.shifted p s x.2.1.2)
  (y, f x.2.2, Train.bindingOf U x.2.2.speed)

end Query

namespace Terminal

variable {P : Problem}

/-- Pointwise requirements on the good domain. -/
structure SoundAt (q : P.Query) (p : Panel P.D) (s : Side)
    (d : Dispatch P.D) (x : Call P.D) : Prop where
  analytic_z : AnalyticAt ℝ d.z x
  analytic_launch : AnalyticAt ℝ d.launch x
  small : ‖d.z x‖ ≤ q.a ^ (-1 / 8000 : ℝ)
  invertible : (d.dz x).IsInvertible
  cone : K.Cone P.t P.m s (d.launch x).1 d.permit.j d.permit.R
  bounded : ‖(d.launch x).1.1.1‖ < d.permit.S
  apo : ⟪(d.launch x).1.1.2, (d.launch x).1.2.2⟫ = 0
  cut :
    similarity q.V⁻¹
      ((P.t.dock q.site).write (Train.split q.site) P.m q.L⁻¹ (d.launch x)) =
      d.state (d.card x)
  stint : Stint P.m q.V d.work (s == .future)
    ((q.enc p).state (s == .future) x.1 (d.card x).2) (d.state (d.card x))
  state_ok : StateOK (q.enc p) P.m x.1 (fun w => d.state (x.1, w)) (d.card x).2

/-- Requirements at one panel and side. -/
structure Sound (q : P.Query) (p : Panel P.D) (s : Side) (d : Dispatch P.D) : Prop where
  large : 4 * P.layoutCap q.k ≤ d.permit.j
  range : K.Range P.t P.D.d d.permit.j d.permit.R d.permit.S d.permit.C
  open_good : IsOpen d.good
  at_good {x} : x ∈ d.good → SoundAt q p s d x
  unique {x y} (hx : x ∈ d.good) (hy : y ∈ d.good) (he : x.1 = y.1)
      (h : d.state (d.card x) = d.state (d.card y)) :
    d.card x = d.card y
  reset (g : Gr P.D.d) (x : Call P.D) (hg : 0 < g.sigma)
      (hr :
        let ac := g.resetFull x.2.1
        (q.enc p).base ac.1 ac.2 = g.resetBase ((q.enc p).base x.2.1.1 x.2.1.2))
      (hx : x ∈ d.good) (hy : g.resetView x ∈ d.good) :
    d.z (g.resetView x) = d.z x ∧
    d.launch (g.resetView x) = K.moveInput g.sigma g.R (d.launch x)

/-- A micro family of calls. -/
structure Near {α : Type} (l : Filter α) (q : α → P.Query) (p : α → Panel P.D)
    (s : Side) (g : α → Gr P.D.d) (x : α → Call P.D) : Prop where
  query : Tendsto q l P.queries
  panel : ∀ᶠ i in l, p i ∈ range (q i).panel
  gr : ∀ᶠ i in l, g i ∈ Gr.box P.D.d
  tiny : Tiny l (fun i => (q i).a) (fun i => x i - (p i).call s (g i))

/-- Requirements on micro families. -/
structure Bounds {α : Type} (l : Filter α) (q : α → P.Query) (p : α → Panel P.D)
    (s : Side) (d : α → Dispatch P.D) (x : α → Call P.D) : Prop where
  good : ∀ᶠ i in l, x i ∈ (d i).good
  work : Moderate l (fun i => (q i).a) (fun i => (d i).work)
  z : Tame 3 l (fun i => (q i).a) x (fun i => (d i).z)
  launch : Tame 3 l (fun i => (q i).a) x (fun i => (d i).launch)
  iso : ModIso l (fun i => (q i).a) (fun i => (d i).dz (x i))
  error : Tame 3 l (fun i => (q i).a) x
    (fun i x => (q i).signal s ((d i).launch x) - (q i).image (p i) s x)
    (fun i => (q i).L⁻¹)

/-- Specification at fixed side, all encounters. -/
structure Works (s : Side) (d : P.Query → Panel P.D → Dispatch P.D) : Prop where
  sound : ∀ᶠ q in P.queries, ∀ p ∈ range q.panel, Sound q p s (d q p)
  table : ∃ table : P.Outer → ℕ → Permit, ∃ size : P.Outer → ℕ,
    ∀ᶠ q in P.queries, ∀ p ∈ range q.panel,
      (d q p).badge < size q.o ∧ (d q p).permit = table q.o (d q p).badge
  bounds ⦃α : Type⦄ ⦃l : Filter α⦄ ⦃q p g x⦄ :
    Near l q p s g x → Bounds l q p s (fun i => d (q i) (p i)) x
  predict ⦃α : Type⦄ ⦃S : Late P.Outer α⦄ ⦃q p g x⦄ :
    Aware S q p → Near S.l q p s g x → Cheap S x →
    Free S (fun i => (d (q i) (p i)).badge) ∧
    Cheap S (fun i => (d (q i) (p i)).z (x i)) ∧
    Cheap S (fun i => (d (q i) (p i)).launch (x i))
  /-- Replay after replicating local data (for splicing between schedules). -/
  replay ⦃q q' : P.Query⦄ :
    q.o = q'.o → q.site = q'.site → q.n = q'.n → q.flip = q'.flip →
    q.index = q'.index → q.enc = q'.enc → d q = d q'

end Terminal

/-- The chosen dispatch. -/
def Query.dispatch {P : Problem} (q : P.Query) (p : Panel P.D) (s : Side) : Dispatch P.D :=
  select (Terminal.Works s) q p

def Terminals (P : Problem) : Prop :=
  ∀ s, Terminal.Works s (fun (q : P.Query) p => q.dispatch p s)

end Problem
end OAI.MathematicalPhysics.NewtonianGravity.One
