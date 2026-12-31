module

public import OAI.MathematicalPhysics.NewtonianGravity.One.ModeDefs
public import OAI.MathematicalPhysics.NewtonianGravity.One.World
public import OAI.MathematicalPhysics.NewtonianGravity.One.LayoutBasic
public import OAI.MathematicalPhysics.NewtonianGravity.One.Train.SpeedDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Three.TCore

/-!
# Layout data on both halves (Paper I §ZA, §M)

A `Layout` gives straight-flight references for one sequence, already in
physical order and common axes. A `Blueprint` describes a family of such layouts,
before making schedule or placement choices. We organize it around the scalar
transfer operators from central sticking data. This is the interface to
matching (§ZB).

Units are local as always: the reference sticking rows have positions in
flight length units and momenta in velocity units. Times are in departure
flight time units. Velocities are traveler minus station, physical time
orientation, using each end's own velocity unit. No negative-half reversal,
half-axis rotation, or normalization/division of rows remains required of
the layout users.
-/

@[expose] public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.One

open Set Metric Filter

variable {p d r : ℕ}

local notation "M" => Mass (SplitIx p)
local notation "Row" => SiteRow (Fin p)

/-- Straight-flight references for one schedule. -/
structure Layout (p d : ℕ) where
  leg : Edge → Leg p
  site : ℤ → StationIx p
  time : Edge → ℝ
  y : ℤ → Y (Fin p) d

namespace Layout

variable (L : Layout p d) (m : Mass (SplitIx p)) (g : Gain) (e : Edge)

/-- Traveler minus station at either end, in that end's unit. -/
def vel : Side → V d
  | .future => (L.leg e).splitV m (L.time e) (L.y e.src)
  | .past => g.2⁻¹ • (L.leg e).endV (L.time e) (L.y e.src)

end Layout

/-- Scalar sticking row with relative velocity scalar. -/
abbrev TipRow (p : ℕ) := SiteRow (Fin p) × ℝ

variable (p r) in
/-- A family of layouts. The parameters `y v` with `frame y v` give
a pose variation; then we can play at any pose `|u| ≤ 1`, on schedules with
the corresponding theme. For our witness (`Kit.plan`), think of using the
following central rows:

1. `first` (pose independent),
2. `h • (y + u • v)`,
3. (if space) `h² • z y v u`, with `z` affine.

Stick and velocity are obtained by the `full` linear map applied to these.
Its rank-one approximation (`R` times `main`) leaves a residual
`decay • tail`, the source of transverse widths. -/
structure Blueprint where
  leg : Edge → Leg p
  site : ℤ → StationIx p
  time : M → Tape r → Edge → ℝ
  full : M → Tape r → Edge → Side → Row →L[ℝ] TipRow p
  tail : M → Tape r → Edge → Side → Row →L[ℝ] TipRow p
  main : Side → Row →L[ℝ] ℝ
  first : Row
  h : ℕ → ℝ
  decay : Edge → ℝ
  space : Submodule ℝ Row
  frame : Row → Row → Prop
  z : Row → Row → ℝ → Row
  /-- Comparison table. -/
  periodic : Side → Fin (r + 1) → ℕ → Side → TipRow p
  /-- Geometric rate < 1. -/
  rate : ℝ

namespace Blueprint

/-- Assemble sticking and relative velocity data from three rows (two if
planar). The rows are already scaled and in common axes. -/
def assemble (d : ℕ) (x y z : TipRow p) : Y (Fin p) d × V d :=
  let f (i : Fin d) := if i.val = 0 then x else if i.val = 1 then y else z
  (fun i => (f i).1, WithLp.toLp 2 fun i => (f i).2)

variable (B : Blueprint p r)

def R (m : M) (t : Tape r) (e : Edge) (s : Side) : TipRow p :=
  B.full m t e s B.first

/-- Slope in the second coordinate (after division by the central width). -/
def slope (m : M) (t : Tape r) (e : Edge) (s : Side) : Row →L[ℝ] ℝ :=
  (B.R m t e s).2⁻¹ • (ContinuousLinearMap.snd ℝ _ _).comp (B.full m t e s)

def tip (d : ℕ) (m : M) (w : Song r) (y v : Row) (u : ℝ) (e : Edge) (s : Side) :
    Y (Fin p) d × V d :=
  assemble d (B.R m w.tape e s)
    (B.h w.c • B.full m w.tape e s (y + u • v))
    (B.h w.c ^ 2 • B.full m w.tape e s (B.z y v u))

/-- The layout at given masses, schedule, frame and pose. -/
def play (d : ℕ) (m : M) (w : Song r) (y v : Row) (u : ℝ) : Layout p d where
  leg := B.leg
  site := B.site
  time := B.time m w.tape
  y k := (B.tip d m w y v u (edge k) .future).1

theorem nonempty (hp : 0 < p) : Nonempty (Blueprint p r) :=
  ⟨{ leg := fun _ => ⟨⟨0, hp⟩, false⟩
     site := fun _ => none
     time := fun _ _ _ => 0
     full := fun _ _ _ _ => 0
     tail := fun _ _ _ _ => 0
     main := fun _ => 0
     first := 0
     h := fun _ => 0
     decay := fun _ => 0
     space := ⊥
     frame := fun _ _ => False
     z := fun _ _ _ => 0
     periodic := fun _ _ _ _ => 0
     rate := 0 }⟩

/-- End data at collinearity: (`C > 0`) bounded, positive stick energy and
positively oriented relative velocity, with margins. -/
structure Clear (m : M) (i : StationIx p) (s : Side) (C : ℝ) (x : TipRow p) : Prop where
  norm : ‖x‖ ≤ C
  kinetic : C⁻¹ ≤ SiteRow.kinetic (Y.joined m i) x.1
  speed : C⁻¹ ≤ (s.time 1 * Train.sign i) * x.2

/-- Identities required also at nearby masses; see `Uniform`. -/
structure Coherent (m : Mass (SplitIx p)) (T : Theme r) (C : ℝ) : Prop where
  time_pos (t e) : 0 < B.time m t e
  full (t e s) : ‖B.full m t e s‖ ≤ C
  tail (t e s) : ‖B.tail m t e s‖ ≤ C
  decomp (t e s x) : B.full m t e s x =
    B.main e.side x • B.R m t e s + B.decay e • B.tail m t e s x
  clear (t e s) : Clear m (B.site (e.enc s)) s C (B.R m t e s)
  transfer (d : ℕ) {w : Song r} (hw : w.toTheme = T) (y v u e) :
    let L := B.play d m w y v u
    (L.leg e).step m (w.step e) (L.time e) (L.y e.src) = L.y e.dst
  tip (d : ℕ) {w : Song r} (hw : w.toTheme = T) (y v u e s) :
    let L := B.play d m w y v u
    B.tip d m w y v u e s = (L.y (e.enc s), L.vel m (w.step e) e s)

structure Uniform (m : Mass (SplitIx p)) (T : Theme r) (C r₀ : ℝ) : Prop where
  coef : 0 < C
  radius : 0 < r₀
  decay (e) : B.decay e ∈ Icc 0 (C * B.rate ^ e.i)
  coherent {m'} (h : m' ∈ closedBall m r₀) : B.Coherent m' T C
  lip_time {m₁ m₂} (h₁ : m₁ ∈ closedBall m r₀) (h₂ : m₂ ∈ closedBall m r₀) (t e) :
    dist (B.time m₁ t e) (B.time m₂ t e) ≤ C * dist m₁ m₂
  lip_full {m₁ m₂} (h₁ : m₁ ∈ closedBall m r₀) (h₂ : m₂ ∈ closedBall m r₀) (t e s) :
    dist (B.full m₁ t e s) (B.full m₂ t e s) ≤ C * dist m₁ m₂
  lip_tail {m₁ m₂} (h₁ : m₁ ∈ closedBall m r₀) (h₂ : m₂ ∈ closedBall m r₀) (t e s) :
    dist (B.tail m₁ t e s) (B.tail m₂ t e s) ≤ C * dist m₁ m₂
  slope (t e s) : ‖B.slope m t e s‖ ≤ C
  close (t e s) :
    dist (B.R m t e s) (B.periodic e.side (t e.side (e.i / T.K)) e.i s) ≤ C * B.rate ^ e.i
  clear (e : Edge) (a s) :
    Clear m (B.site (e.enc s)) s C (B.periodic e.side a e.i s)

/-- Interface for speed and pole matching, with exponent `ε` controlling
the central width via a lower bound. -/
structure Valid (m : Mass (SplitIx p)) (T : Theme r) (ε : ℝ) : Prop where
  src (e) : (B.leg e).src = B.site e.src
  dst (e) : (B.leg e).dst = B.site e.dst
  site (s : Side) (i) : B.site (s.enc i) = B.site (s.enc (i % T.P))
  periodic (s a i) : B.periodic s a i = B.periodic s a (i % T.P)
  rate : B.rate ∈ Ioo 0 1
  width (c) : B.h c ∈ Icc (((2 : ℝ) ^ (T.l * c)) ^ (-ε)) (B.rate ^ c)
  uniform : ∃ C r₀, B.Uniform m T C r₀
  agree {t t' : Tape r} {e : Edge} (ht : ∀ i ≤ e.i / T.K, t e.side i = t' e.side i) :
    B.full m t e = B.full m t' e
  slopes (f : Side → ℝ) :
    let S := B.slope m fun s _ => T.pal.start s
    ∃ y ∈ B.space, ∀ s, S ⟨s, 0⟩ s y - S ⟨s, 0⟩ s.flip y = f s
  frames {U : Set Row} (ho : IsOpen U) (hu : ∃ y ∈ U, y ∈ B.space) :
    ∃ y ∈ U, ∀ F : Row →L[ℝ] ℝ, (∃ x ∈ B.space, F x ≠ 0) →
      ∃ v, B.frame y v ∧ F v ≠ 0
  affine {y v} (hf : B.frame y v) (u) : B.z y v u =
    B.z y v 0 + u • (B.z y v 1 - B.z y v 0)

end Blueprint

open NC
open OAI.MathematicalPhysics.NewtonianGravity.Three (Dim Knobs hierarchy)

instance : Encode (Leg p) where
  code l := code (l.leaf, l.back)
  inj := by
    intro l l' h
    exact Leg.ext (congrArg Prod.fst (Encode.inj h)) (congrArg Prod.snd (Encode.inj h))

/-!
## Computational specification for layout references

Used in the speed and pole matching, §ZB–ZC. At this stage there is no
sensing or restricted precision; given masses and schedule information,
we express NC computation of the reference data to any polynomial bit
precision. This includes evaluation at nearby masses.
-/

namespace Blueprint

variable (B : Blueprint p r)

/-- Computational interface. -/
structure Predictable (m : Mass (SplitIx p)) (T : Theme r) : Prop where
  first : NCConst B.first
  main (s : Side) : NCConst (B.main s)
  frame {y v} (hf : B.frame y v) : NCConst y ∧ NCConst v ∧
    NCConst (B.z y v 0) ∧ NCConst (B.z y v 1)
  leg {α : Type} {C : Ctx α} {e : α → Edge} (he : Runs .nc C e) :
    Runs .nc C (fun a => B.leg (e a))
  site {α : Type} {C : Ctx α} {k : α → ℤ} (hk : Runs .nc C k) :
    Runs .nc C (fun a => B.site (k a))
  h {α : Type} {C : Ctx α} {c : α → ℕ} (hc : Runs .nc C c) (hp : C.Poly c) :
    RunsR .nc C (fun a => B.h (c a))
  compute : ∃ r₀ : ℝ, 0 < r₀ ∧
    ∀ {α : Type} {C : Ctx α} {m' : α → Mass (SplitIx p)}
      {w : α → Song r} {b : α → ℕ} {e : α → Edge} {s : α → Side},
      RunsR .nc C m' → (∀ᶠ a in C.l, m' a ∈ closedBall m r₀) →
      Song.Known .nc C w b → Runs .nc C e → Runs .nc C s →
      (∀ᶠ a in C.l, (e a).i / T.K ≤ b a) →
      RunsR .nc C (fun a => B.time (m' a) (w a).tape (e a)) ∧
      RunsR .nc C (fun a => B.tail (m' a) (w a).tape (e a) (s a)) ∧
      RunsR .nc C (fun a => B.full (m' a) (w a).tape (e a) (s a))

end Blueprint

/-!
## Selecting the layout blueprints

This sets up `Problem.blueprint`, for use in matching, prediction, and the
layout and flight geometry arguments. At a design, `BlueprintsAt` includes

* the interfaces `Valid`, `Predictable` used for matching;
* the stronger geometry (row independence and compact-test) conditions
  used for the full layout;
* fixed duration tables used much later for the scheduling results;
* infinitesimal control, still on the unreduced scalar transfer matrices.
  This will be projected to the quotient for use in constructing links.

Globally, `Problem.Blueprints` can be achieved given period and central-frame
existence, by picking the common period length and step sizes in the problem;
see `Layout.setup` in `Install`.
-/

namespace Layout

/-- Isotropic rows with bounded-cost duals. In space with only two leaves,
the third row is zero. -/
structure Poised (y : Y (Fin p) d) (b : ℝ) : Prop where
  angular : Y.angular y = 0
  row_zero {i : Fin d} : p ≤ i.val → y i = 0
  dual : ∃ A : Row →L[ℝ] (Fin d → ℝ), ‖A‖ ≤ b ∧
    ∀ i : Fin d, i.val < p → A (y i) = Pi.single i 1

/-- Infinitesimal control on any physical window of length one schedule
block. -/
def Steer (B : Blueprint p r) (m : M) (w : Song r) (C : ℝ) : Prop :=
  ∀ j : ℤ, ∀ X : RowEnd p, X.Hamiltonian →
    ∃ (F : ℕ → RowEnd p) (dt : ℕ → ℝ), F 0 = 0 ∧ F w.K = X ∧
    (∀ i ≤ w.K, (F i).Hamiltonian ∧ ‖F i‖ ≤ C * ‖X‖) ∧
    ∀ i < w.K, let e := edge (j + i)
      (B.leg e).Control m (w.step e) (B.time m w.tape e) (dt i) (F i) (F (i + 1)) ∧
      |dt i| ≤ C * ‖X‖

abbrev TestData (p : ℕ) := ℝ × SiteRow (Fin p) × SiteRow (Fin p)

def testData (B : Blueprint p r) (m : M) (x : Row) (t : Tape r) (e : Edge) : TestData p :=
  (B.time m t e, (B.R m t e .future).1, (B.tail m t e .future x).1)

/-- The first and normalized second row for each physical leg satisfy
the good tests, in compact subsets for fixed pose path. -/
def Clears (B : Blueprint p r) (m : M) (y v : Row) : Prop :=
  ∃ K : Leg p → Set (TestData p),
    (∀ l, IsCompact (K l)) ∧
    (∀ l, ∀ a ∈ K l, l.GoodTest m a.1 a.2.1 a.2.2) ∧
    ∀ u : ℝ, |u| ≤ 1 → ∀ t e, testData B m (y + u • v) t e ∈ K (B.leg e)

/-- Extra conditions. -/
structure Strong (B : Blueprint p r) (d : ℕ) (m : M) (T : Theme r) (η : ℝ) : Prop where
  times : ∃ C : ℝ, 0 < C ∧ ∃ f : Side → ℕ → Fin (r + 1) → ℝ,
    (∀ s i a, f s i a ∈ Icc C⁻¹ C) ∧
    ∀ (w : Song r), w.toTheme = T → ∀ e, B.time m w.tape e =
      f e.side (e.i % w.K) (w.entry e)
  control : ∃ C : ℝ, ∀ (w : Song r), w.toTheme = T → Steer B m w C

  width (w : Song r) (hw : w.toTheme = T) (e : Edge) (s : Side) :
    w.L (e.enc s) ^ (-(η / 4)) ≤ B.h w.c * B.decay e
  clears {y v} : B.frame y v → Clears B m y v
  poised {y v} : B.frame y v → ∃ C : ℝ, ∀ w : Song r, w.toTheme = T →
    ∀ u : ℝ, |u| ≤ 1 → ∀ i, Poised ((B.play d m w y v u).y i) (C * w.L i ^ η)

  visits (s : Side) (i : StationIx p) : ∃ᶠ n in atTop, B.site (s.enc n) = i

end Layout

namespace Problem

variable (P : Problem)

abbrev sep := P.t.sep P.m
abbrev κ := P.t.k P.m

/-- Layout contracts at one design. -/
structure BlueprintsAt (k : Knobs) (B : Blueprint P.D.p P.r) : Prop where
  valid : B.Valid (P.t.sep P.m) (P.theme k) k.s
  predictable : B.Predictable (P.t.sep P.m) (P.theme k)
  strong : Layout.Strong B P.D.d (P.t.sep P.m) (P.theme k) k.η

def blueprint (k : Knobs) : Blueprint P.D.p P.r :=
  letI : Nonempty (Blueprint P.D.p P.r) :=
    Blueprint.nonempty (lt_of_lt_of_le (by decide) P.hp)
  select (P.BlueprintsAt k)

def Blueprints : Prop :=
  ∀ᶠ k in hierarchy, P.BlueprintsAt k (P.blueprint k)

end Problem

/-!
## Coarse bounds chosen in advance

In choosing the access parameters it is useful to already have bounds
on some upcoming layout data. After choosing a pose path,
these bounds will hold uniformly for sufficiently large central index. The
bound itself (`Problem.layoutCap`) does not depend on the pose path.
-/

namespace Layout

section
variable (L : Layout p d)

def winding (m : Mass (SplitIx p)) (k : ℝ) (e : Edge) : ℝ :=
  (L.leg e).winding m k 0 (L.time e) (L.y e.src)

def ownWind (m : Mass (SplitIx p)) (k : ℝ) (g : Gain) (e : Edge) : Side → ℝ
  | .future => L.winding m k e
  | .past => L.winding m k e / g.ratio

def ownTime (g : Gain) (e : Edge) : Side → ℝ
  | .future => L.time e
  | .past => L.time e / g.time

end

/-- Bounds at either end in its own units. -/
structure Capped {ι : Type} (T : Train ι (Fin p)) (m : Mass ι) (C : ℝ)
    (i : StationIx p) (y : Y (Fin p) d) (v : V d) (t ω : ℝ) : Prop where
  norm : ‖y‖ ≤ C
  gap {j j'} : j ≠ j' → C⁻¹ ≤ ‖Y.gap j y - Y.gap j' y‖
  mass : (T.units m i y 0).mass ∈ Icc C⁻¹ C
  speed : (T.units m i y 0).speed ∈ Icc C⁻¹ C
  vel : ‖v‖ ∈ Icc C⁻¹ C
  time : t ∈ Icc C⁻¹ C
  wind : ω ∈ Icc C⁻¹ C

variable {P : Problem} {k : Knobs}

/-- A play of the blueprint, without committing to any pose choices. -/
structure Shot (P : Problem) (k : Knobs) where
  y : SiteRow P.D.Ext
  v : SiteRow P.D.Ext
  s : ℝ
  w : Song P.r

def Shot.L (x : Shot P k) :=
  (P.blueprint k).play P.D.d P.sep x.w x.y x.v x.s

def Shot.bounded (C : ℝ) (x : Shot P k) : Prop :=
  ∀ e : Edge, ∀ s : Side, ∀ g ∈ Gr.box P.D.d,
    Capped P.t P.m C (x.L.site (e.enc s)) (g.act (x.L.y (e.enc s)))
      (g.sigma • g.Q (x.L.vel P.sep (x.w.step e) e s))
      (g.timeFactor * x.L.ownTime (x.w.step e) e s)
      (g.zeta * x.L.ownWind P.sep P.κ (x.w.step e) e s)

open Topology in
/-- Going collinear via the two small central rows. -/
def shots (P : Problem) (k : Knobs) : Filter (Shot P k) :=
  let B := P.blueprint k
  comap (fun x => (B.h x.w.c • (x.y + x.s • x.v),
      B.h x.w.c ^ 2 • B.z x.y x.v x.s)) (𝓝 (0, 0)) ⊓
    𝓟 {x | x.w.toTheme = P.theme k}

end Layout

namespace Problem

variable (P : Problem)

def CapWorks (k : Knobs) (C : ℝ) : Prop :=
  ∀ᶠ x in Layout.shots P k, x.bounded C

/-- Bound, at least one by construction. -/
def layoutCap (k : Knobs) : ℝ :=
  (select fun C : Ici (1 : ℝ) => P.CapWorks k C : Ici (1 : ℝ))

theorem one_le_layoutCap (k : Knobs) : 1 ≤ P.layoutCap k :=
  (select fun C : Ici (1 : ℝ) => P.CapWorks k C).property

theorem layoutCap_pos (k : Knobs) : 0 < P.layoutCap k :=
  lt_of_lt_of_le zero_lt_one (P.one_le_layoutCap k)

end Problem

/-!
## Discrete geometric hints for measurement

For CF decoding, we need the ordering of the sites and, in space,
sign information about their transverse velocities. We assign it from
the collinear and divided second rows (at pose parameter zero). The
geometry estimates will ensure it is correct at the actual poses.
This file also specifies that one can compute this hint without mass
measurements, which is needed as the hint goes into the settings.
-/

namespace Layout

/-- Second-coordinate relative velocity after subtracting the multiple
of the relative position cancelling the first coordinate. On actual
rows this gets multiplied by the transverse width. -/
def residual (m : Mass (StationIx p)) (i : StationIx p)
    (R T : SiteRow (Fin p)) (j : Fin p) : ℝ :=
  SiteRow.relVel m i j T -
    (SiteRow.relVel m i j R / SiteRow.relPos i j R) * SiteRow.relPos i j T

def permHint (cmp : Fin p → Fin p → Prop) : Equiv.Perm (Fin p) :=
  select fun e => ∀ i j, i < j → cmp (e i) (e j)

/-- Hint from the two leading rows. `m` is for the joined sites.
`flip` indicates inversion of all vectors (for twist cancellation). -/
def orderHint (D : Dim) (m : Mass (StationIx D.p)) (i : StationIx D.p)
    (R T : SiteRow D.Ext) (flip : Bool) : D.Order where
  perm := permHint (fun j k => |SiteRow.relPos i k R| < |SiteRow.relPos i j R|)
  signs := fun j => flip ^^ decide (0 < residual m i R T j)

end Layout

namespace Problem

variable (P : Problem)

/-- The geometric hint. It uses the pose-center row; agreement at the
actual pose follows by continuity along the pose path. -/
def hint (k : Knobs) (y : SiteRow P.D.Ext) (flip : Bool) (w : Song P.r)
    (i : ℤ) : P.D.Order :=
  let B := P.blueprint k
  let m := P.t.sep P.m
  Layout.orderHint P.D (Y.joined m (B.site i)) (B.site i)
    (B.R m w.tape (edge i) .future).1
    (B.tail m w.tape (edge i) .future y).1 flip

/-- Hint prediction given the schedule prefix. Once the design, pose
path etc. are fixed, this does not require the sensed masses or the
actual pose parameter. -/
def HintsAt (k : Knobs) : Prop :=
  ∀ {y v}, (P.blueprint k).frame y v →
  ∀ [Encode P.D.Order] {α : Type} {C : Ctx α} {w : α → Song P.r}
    {i : α → ℤ} {b : α → ℕ} {f : α → Bool},
    Song.Known .nc C w b → Runs .nc C i → Runs .nc C f →
    (∀ᶠ a in C.l, (edge (i a)).i / (P.theme k).K ≤ b a) →
    Runs .nc C (fun a => P.hint k y (f a) (w a) (i a))

def Hints : Prop :=
  ∀ᶠ k in hierarchy, P.HintsAt k

end Problem

end OAI.MathematicalPhysics.NewtonianGravity.One
