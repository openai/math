module

public import OAI.Analysis.AsymptoticField.Signature.Sig.Panel
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Sail
import OAI.Analysis.AsymptoticField.NI
import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.Analysis.AsymptoticField.Ultrametric
import OAI.Analysis.AsymptoticField.AnalyticDisc.RigBall


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Hyperfinite
open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Signature
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Tip

open Analysis.AsymptoticField Set

section
open Filter Metric
open scoped Topology BoundedContinuousFunction

variable [Scale]

/-- Single guide height bounds; `m` horizontal unit, `R` rate, `A` amplitude. -/
structure Level (m R A : ℝ) (f : AsymptoticVector2 → 𝓡) : Prop where
  ni : NearlyInternal f
  rig x : RigOn f (ball x R⁻¹)
  radial : Radial f
  bound x : ‖f x‖ ≤ A
  osc x : ‖f x - f 0‖ ≤ m * A

variable {m R A : ℝ} {f : AsymptoticVector2 → 𝓡}

namespace Level

theorem reg (h : Level m R A f) (hr : 0 < R) : Regular f :=
  regular_of_rigOn_ball (inv_pos.mpr hr) h.ni h.rig

theorem jet (h : Level m R A f) (hr : 0 < R) (x) :
    JetBound {v | ‖v‖ ≤ R⁻¹} f x A :=
  cjet_of_rigOn_ball (inv_pos.mpr hr) (h.rig _) (h.ni.mono (subset_univ _))
    (fun _ _ => h.bound _)

theorem rate (h : Level m R A f) (hr : 0 < R) {r} (hle : R ≤ r) :
    Level m r A f :=
  { h with rig := fun x => (h.rig x).mono (ball_subset_ball (inv_anti₀ hr hle)) }

theorem mono (h : Level m R A f) (hm : 0 ≤ m) {B} (hle : A ≤ B) :
    Level m R B f :=
  { h with
    bound := fun x => (h.bound x).trans hle
    osc := fun x => (h.osc x).trans (mul_le_mul_of_nonneg_left hle hm) }

theorem one (ni : NearlyInternal f) (rig : ∀ x, RigOn f (ball x R⁻¹))
    (radial : Radial f) (bound : ∀ x, ‖f x‖ ≤ A) :
    Level 1 R A f :=
  ⟨ni, rig, radial, bound, fun x => by simpa using um_sub (bound x) (bound 0)⟩

theorem actuator (h : Level 1 R 1 f) (hr : 0 < R) : Actuator R f :=
  ⟨h.reg hr, h.radial, h.jet hr⟩

theorem _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Actuator.level
    (h : Actuator R f) (hr : 0 < R) :
    Level 1 R 1 f :=
  one h.reg.ni (fun _ => rigOn_ball_of_cjet (inv_pos.mpr hr)
    (h.reg.mono (subset_univ _)) (fun _ _ => h.jet _)) h.radial
    (fun x => (h.jet x).norm)

theorem zero (hm : 0 ≤ m) (ha : 0 ≤ A) : Level m R A 0 where
  ni := NearlyInternalOn.const _
  rig _ := RigOn.const _
  radial _ _ _ := rfl
  bound _ := by simpa
  osc _ := by simpa using (mul_nonneg hm ha)

theorem add (h : Level m R A f) {g} (k : Level m R A g) :
    Level m R A (f + g) where
  ni := h.ni.add k.ni
  rig x := (h.rig x).add (k.rig x)
  radial x y e := by simp only [Pi.add_apply, h.radial x y e, k.radial x y e]
  bound x := um_add (h.bound x) (k.bound x)
  osc x := by
    rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm]
    exact um_add (h.osc x) (k.osc x)

theorem smul (h : Level m R A f) (a : 𝓡) : Level m R (‖a‖ * A) (a • f) where
  ni := (NearlyInternalOn.const a).smul h.ni
  rig x := (RigOn.const a).smul (h.rig x)
  radial x y e := by simp only [Pi.smul_apply, h.radial x y e]
  bound x := by
    rw [Pi.smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left (h.bound x) (norm_nonneg _)
  osc x := by
    rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, mul_left_comm, norm_smul]
    exact mul_le_mul_of_nonneg_left (h.osc x) (norm_nonneg _)

theorem neg (h : Level m R A f) : Level m R A (-f) := by simpa using h.smul (-1)

theorem sub (h : Level m R A f) {g} (k : Level m R A g) :
    Level m R A (f - g) :=
  sub_eq_add_neg f g ▸ h.add k.neg

theorem limit {u : ℕ → AsymptoticVector2 → 𝓡} (hu : ∀ n, Level m R A (u n))
    (he : TendstoUniformlyOn u f atTop univ) :
    Level m R A f := by
  have pt (x) : Tendsto (fun n => u n x) atTop (𝓝 (f x)) :=
    he.tendsto_at (mem_univ x)
  exact {
    ni := niOn_of_tendstoUniformlyOn (fun n => (hu n).ni) he
    rig := fun x => RigOn.of_tendsto (fun n => (hu n).rig x) (fun y _ => pt y)
    radial := fun x y e =>
      tendsto_nhds_unique (pt x) ((pt y).congr fun n => (hu n).radial y x e.symm)
    bound := fun x => le_of_tendsto' (pt x).norm (fun n => (hu n).bound x)
    osc := fun x => le_of_tendsto' ((pt x).sub (pt 0)).norm (fun n => (hu n).osc x)
  }

theorem box (hm : 0 ≤ m) (ha : 0 ≤ A) : Sig.BoxOn univ (Level m R A) where
  zero := zero hm ha
  add _ _ h k := h.add k
  smul _ _ h k := (k.smul _).mono hm (mul_le_of_le_one_left ha h)
  bound := ⟨A, fun _ h x _ => h.bound x⟩
  closed _ _ := limit

end Level

namespace Height

/-- Height disk. Both guide components have level bounds. -/
def Fits (m R A : ℝ) (h : Height) : Prop := ∀ b, Level m R A (h b)

/-- Pointwise analytic family of heights. -/
def Plot (h : 𝓡 → Height) : Prop := ∀ b x, Disc fun z => h z b x

/-- Testing points for heights in the disk/plot calculus. -/
def panel : Sig.Panel Height :=
  .family univ (fun _ => .field univ 𝓡)

namespace Fits

variable {h k : Height}

theorem zero (hm : 0 ≤ m) (ha : 0 ≤ A) : Fits m R A 0 :=
  fun _ => Level.zero hm ha

theorem add (hh : Fits m R A h) (hk : Fits m R A k) : Fits m R A (h + k) :=
  fun b => (hh b).add (hk b)

theorem sub (hh : Fits m R A h) (hk : Fits m R A k) : Fits m R A (h - k) :=
  fun b => (hh b).sub (hk b)

theorem smul (hh : Fits m R A h) (a : 𝓡) : Fits m R (‖a‖ * A) (a • h) :=
  fun b => (hh b).smul a

theorem rate (hh : Fits m R A h) (hr : 0 < R) {r} (hle : R ≤ r) :
    Fits m r A h :=
  fun b => (hh b).rate hr hle

theorem mono (hh : Fits m R A h) (hm : 0 ≤ m) {B} (hle : A ≤ B) :
    Fits m R B h :=
  fun b => (hh b).mono hm hle

theorem box (hm : 0 ≤ m) (ha : 0 ≤ A) : panel.Box (Fits m R A) := by
  unfold Fits panel
  simpa using ((Level.box (R := R) hm ha).panel.family (univ : Set Bool))

end Fits

theorem plot_iff {h : 𝓡 → Height} : panel.plot h ↔ Plot h :=
  ⟨fun p b x => p ⟨⟨b, trivial⟩, x, trivial⟩, fun p i => p i.1.val i.2.val⟩

end Height

/-! ## User-facing control box (bounded continuous functions) -/

open BoundedContinuousFunction

theorem actuator_box (hr : 0 < R) : IsBox {f : AsymptoticVector2 →ᵇ 𝓡 | Actuator R f} := by
  have e : {f : AsymptoticVector2 →ᵇ 𝓡 | Actuator R f} =
    {f : AsymptoticVector2 →ᵇ 𝓡 | Level 1 R 1 f} :=
    Set.ext fun _ => ⟨fun h => Actuator.level h hr, fun h => Level.actuator h hr⟩
  rw [e]
  have box := Level.box (R := R) zero_le_one zero_le_one
  exact {
    zero := box.zero
    add := fun _ _ h k => box.add h k
    smul := fun _ _ h k => box.smul h k
    isBounded := isBounded_closedBall.subset (t := closedBall 0 1) (fun f h => by
      simpa using (norm_le (f := f) zero_le_one).mpr (Level.bound h))
    isClosed := IsSeqClosed.isClosed (fun u v hu he =>
      Level.limit hu ((tendsto_iff_tendstoUniformly.mp he).tendstoUniformlyOn))
  }

omit [Scale] in
theorem ctrlAPI : CtrlAPI where
  box := IsBox.pi' fun _ => IsBox.pi' fun _ => actuator_box (Real.exp_pos _)

end

/-!
## Single-step bridge

A5 stitching. We will pass between steps using a `Knot`: data in a reset
frame, and height fields specifying this frame (an extension of two
guided graphs). The step solver evolves in a more general frame; the
bridge takes care of choosing the reset so the change of coordinates
is gentle in the marked boxes, even in their short directions.

There are two kinds of steps. In a regular stretch the bridge is
modeled by all-range linear propagators from the nominal geometry,
for both data and height. In trim steps the change in height is modeled
by the explicit actuator. In either case the errors are globally small
in our disks.
-/

open Step Function

section

section
variable {I J X Y Z : Type} {I₀ J₀ X₀ Y₀ Z₀ : ℕ → Type}
  [Model I I₀] [Model J J₀] [Model X X₀] [Model Y Y₀] [Model Z Z₀]

/-- Joint near-internality of a family. -/
abbrev Many (U : Set J) (f : J → X → Y) : Prop :=
  NearlyInternalOn (uncurry f) (U ×ˢ univ)

namespace Many

variable {U : Set J} {V : Set I} {f : J → X → Y}

theorem diag (h : Many U f) {i : I → J} (hi : NearlyInternalOn i V) (hm : MapsTo i V U)
    {x : I → X} (hx : NearlyInternalOn x V) :
    NearlyInternalOn (fun t => f (i t) (x t)) V :=
  h.comp (hi.prod hx) fun _ ht => ⟨hm ht, trivial⟩

theorem slice (h : Many U f) {j : J} (hj : j ∈ U) : NearlyInternal (f j) :=
  h.diag (.const _) (fun _ _ => hj) .id

theorem along (h : Many U f) {i : I → J} (hi : NearlyInternalOn i V) (hm : MapsTo i V U) :
    Many V (f ∘ i) :=
  h.diag (hi.comp NearlyInternalOn.id.fst (fun _ ht => ht.1))
    (fun _ ht => hm ht.1) NearlyInternalOn.id.snd

theorem chain (h : Many U f) {g : J → Z → X} (k : Many U g) :
    Many U (fun j => f j ∘ g j) :=
  h.diag NearlyInternalOn.id.fst (fun _ ht => ht.1) k

theorem param {a : J → Y} (h : NearlyInternalOn a U) : Many U (fun j (_ : X) => a j) :=
  h.comp NearlyInternalOn.id.fst (fun _ ht => ht.1)

theorem fixed {a : X → Y} (h : NearlyInternal a) : Many U (fun _ => a) :=
  h.comp NearlyInternalOn.id.snd (fun _ _ => trivial)

theorem arg : Many U (fun _ => (@id X)) :=
  NearlyInternalOn.id.snd

end Many

variable [Scale]

abbrev Height.Bulk (U : Set J) (h : J → Height) : Prop :=
  ∀ b : Bool, Many U (fun j => h j b)

end

variable [Scale]

/-- Pulse for one tier of trim. -/
structure Pulse where
  a : 𝓡
  w : Height

namespace Pulse

/-- Modeled height increment for this pulse. -/
def effect (p : Pulse) : Height := p.a ^ 2 • p.w

/-- Same pulse modulo sign of amplitude and idle actuators. -/
def Alike (p q : Pulse) : Prop :=
  p = q ∨ (p.a = 0 ∧ q.a = 0) ∨ p = ⟨-q.a, q.w⟩

structure Plot (p : 𝓡 → Pulse) : Prop where
  a : Disc (fun z => (p z).a)
  w : Height.Plot (fun z => (p z).w)

variable [Params]

/-- Playing through at most the first j tiers. -/
structure Suits (j : ℕ) (i : Tier) (p : Pulse) : Prop where
  amp : ‖p.a‖ ≤ de (-0.86)
  fits : Height.Fits 1 (freq i) 1 p.w
  idle : j ≤ i → p.a = 0

end Pulse

/-- Context of one trim step. -/
structure Slot where
  i : Tier
  s : Shape
  program : 𝓡 → Height → PrescribedStep
  dur : 𝓡

def Slot.trek (t : Slot) (p : Pulse) := t.program p.a p.w

structure Slot.Good [Params] (t : Slot) : Prop where
  shape : t.s.Good
  m : t.s.m = 1
  program : PrescribedStep.TrimProgram t.s.radius (freq t.i) t.program
  dur : ‖t.dur‖ = 1

/-- Unknown at a seam. State in frame plus heights determining that frame. -/
abbrev Knot := Data × Height

namespace Knot

structure Plot (x : 𝓡 → Knot) : Prop where
  data : Data.Plot (fun z => (x z).1)
  height : Height.Plot (fun z => (x z).2)

structure Bulk {J : Type} {J₀ : ℕ → Type} [Model J J₀]
    (S : Set J) (x : J → Knot) : Prop where
  data : Many S (fun j => (x j).1)
  height : Height.Bulk S (fun j => (x j).2)

end Knot

/-- Result of one step on knots: actual input to step solver and outgoing knot. -/
structure Crossing where
  route : Route
  stop : Knot

structure Crossing.Plot (y : 𝓡 → Crossing) : Prop where
  route : Route.Plot (fun z => (y z).route)
  stop : Knot.Plot (fun z => (y z).stop)

/-- Context for a whole regular stretch (`up` means vertical; `dur` per step). -/
structure Course where
  up : Bool
  g : Seg
  s : Hyper ℕ → Shape
  f : Hyper ℕ → PrescribedStep
  dur : 𝓡

namespace Course

abbrev n (c : Course) := c.g.n
abbrev steps (c : Course) := Iio c.n
abbrev nodes (c : Course) := Iic c.n

/-- All-range nominal transport of data. -/
def pass (c : Course) (i j : Hyper ℕ) (d : Data) : Data := d ∘ c.g.back i j

/-- All-range nominal transport of height. -/
def lift (c : Course) (i j : Hyper ℕ) (h : Height) : Height :=
  fun b x => c.g.q i j b x * h b (c.g.p i j b x)

/-- Single-step nominal transport of a knot. -/
def nom (c : Course) (i : Hyper ℕ) (x : Knot) : Knot :=
  (c.pass i (i + 1) x.1, c.lift i (i + 1) x.2)

structure Good [Params] (c : Course) : Prop where
  horiz : c.up = false → c.g.Horizontal
  vert : c.up = true → c.g.Vertical
  shape : c.g.Carries c.s
  plays : c.g.Plays c.f
  dur : ‖c.dur‖ = 1

end Course

/-- Reading off physical data of a knot (`world`); crossing operators from a knot
at given stress (`stride` for regular stretches, `stroke` for trim). -/
class KnotCrossingOperators where
  world : Shape → Knot → Data
  stride : Course → Hyper ℕ → 𝓡 → Knot → Crossing
  stroke : Slot → Pulse → 𝓡 → Knot → Crossing

export KnotCrossingOperators (world stride stroke)

variable [Params]

/-- Stress range for the solve. -/
def InRange (σ : 𝓡) := ‖σ‖ ≤ de (-100000)

/-- Allowed rate budget for heights in stitching. -/
def HRate (R : ℝ) := freq 0 ≤ R ∧ R ≤ maxRate

/-- Data estimates required at seams. -/
structure Data.Secure (s : Shape) (d : Data) : Prop where
  splits : d.Splits s
  guard : d.Guard

/-- Height disk in regular stretches. -/
abbrev hSlim := de (-1.76)
/-- Also allowing trim actuator heights. -/
abbrev hBroad := de (-1.68)

/-- Strict gain scalar for the regular step. -/
abbrev bonus := ds (-0.01)

namespace Knot

structure Fits (s : Shape) (R A : ℝ) (x : Knot) : Prop where
  secure : x.1.Secure s
  height : Height.Fits ‖s.m‖ R A x.2

abbrev Fine (s : Shape) (R : ℝ) := Fits s R hSlim
abbrev Broad (s : Shape) (R : ℝ) := Fits s R hBroad

/-- Error disk, used for impulses. -/
def Disk (s : Shape) (R : ℝ) (x : Knot) :=
  Data.Err s x.1 ∧ Height.Fits ‖s.m‖ R hSlim x.2

end Knot

variable [Solver] [KnotCrossingOperators]

/-- Passing one regular step. -/
structure Stride (R : ℝ) (c : Course) (i : Hyper ℕ) (σ : 𝓡)
    (x : Knot) (y : Crossing) : Prop where
  hop : Voyage.Hop 1 (c.f i) c.dur σ (world (c.s i) x) (world (c.s (i + 1)) y.stop) y.route
  error : Knot.Disk (c.s (i + 1)) R (bonus⁻¹ • (y.stop - c.nom i x))

/-- Passing one trim step. -/
structure Stroke (R : ℝ) (t : Slot) (p : Pulse) (σ : 𝓡)
    (x : Knot) (y : Crossing) : Prop where
  hop : Voyage.Hop (PrescribedStep.trimRate (freq t.i)) (t.trek p) t.dur σ
    (world t.s x) (world t.s y.stop) y.route
  broad : Knot.Broad t.s R y.stop
  error : Height.Fits 1 R hSlim (y.stop.2 - x.2 - p.effect)

/-- Gap no longer small on the marked region (terminal shape). -/
def OpenGap (s : Shape) : Prop := ∀ x, s.mark x → ‖K x‖ = 1

/-- Specifications of crossing operators. Includes landing (return from frame
to physical when gap is open). -/
class BridgeOK : Prop where
  plain (s : Shape) (d : Data) : world s (d, 0) = d
  land {s R x} : Shape.Good s → OpenGap s → HRate R →
    Knot.Fine s R x → (world s x).Secure s
  plot_land {s R x} : Shape.Good s → OpenGap s → HRate R →
    (∀ z, ‖z‖ < 1 → Knot.Fine s R (x z)) → Knot.Plot x → Data.Plot (world s ∘ x)
  strides {c i σ R x} : Course.Good c → i < c.n → InRange σ → HRate R →
    Knot.Fine (c.s i) R x → Stride R c i σ x (stride c i σ x)
  bulk_stride {c σ R x} : Course.Good c → InRange σ → HRate R →
    (∀ i, i < c.n → Knot.Fine (c.s i) R (x i)) → Knot.Bulk c.steps x →
    Route.Bulk c.steps (fun i => (stride c i σ (x i)).route) ∧
    Knot.Bulk c.steps (fun i => (stride c i σ (x i)).stop)
  plot_stride {c i σ R x} : Course.Good c → i < c.n → HRate R →
    (∀ z, ‖z‖ < 1 → InRange (σ z) ∧ Knot.Fine (c.s i) R (x z)) →
    Disc σ → Knot.Plot x → Crossing.Plot (fun z => stride c i (σ z) (x z))
  strokes {t p σ j x} : Slot.Good t → InRange σ → j ≤ numTiers →
    Pulse.Suits j t.i p → Knot.Broad t.s (freq j) x → Stroke (freq j) t p σ x (stroke t p σ x)
  alike {t p q σ j x} : Slot.Good t → InRange σ → j ≤ numTiers →
    Pulse.Suits j t.i p → Pulse.Suits j t.i q → Knot.Broad t.s (freq j) x → p.Alike q →
    (stroke t p σ x).stop = (stroke t q σ x).stop
  plot_stroke {t p σ j x} : Slot.Good t → j ≤ numTiers →
    (∀ z, ‖z‖ < 1 → InRange (σ z) ∧ Pulse.Suits j t.i (p z) ∧
      Knot.Broad t.s (freq j) (x z)) →
    Pulse.Plot p → Disc σ → Knot.Plot x →
    Crossing.Plot (fun z => stroke t (p z) (σ z) (x z))

end

/-!
## Through the stretches

`SpansOK`: Plotted solves along either stretch. For the vertical stretch
we impose a terminal height for the main solve, but allow prescribing
the initial height in a tiny neighborhood of the resulting one.
-/

variable [Scale]

/-- Outcome of one regular stretch. -/
structure Reach where
  routes : Hyper ℕ → Route
  start : Knot
  stop : Knot

structure Reach.Plot (c : Course) (y : 𝓡 → Reach) : Prop where
  routes : ∀ i, i < c.n → Route.Plot (fun z => (y z).routes i)
  start : Knot.Plot (fun z => (y z).start)
  stop : Knot.Plot (fun z => (y z).stop)

/-- Solvers for a whole stretch and for a tiny height adjustment. -/
class Spans where
  stretch : Course → 𝓡 → Data → Reach
  adjust : Course → 𝓡 → Data → Height → Reach

export Spans (stretch adjust)

variable [Params] [Solver]

/-- Allowed height adjustment disk. -/
abbrev Tiny (R : ℝ) := Height.Fits 1 R (de (-390))

section Span

variable [KnotCrossingOperators] [Spans]

structure Reach.Success (R : ℝ) (c : Course) (σ : 𝓡) (d : Data) (y : Reach) : Prop where
  initial : y.start.1 = d
  start : Knot.Fine (c.s 0) R y.start
  stop : Knot.Fine (c.s c.n) R y.stop
  leg : Voyage.Leg c.g c.f c.dur σ (world (c.s 0) y.start) (world (c.s c.n) y.stop) y.routes

/-- Specifications of stretch solvers. Zero initial height if horizontal,
terminal if vertical; a tiny change at entry to a vertical stretch can be
propagated without imposing the terminal condition. -/
class SpansOK : Prop where
  stretches {R c σ d} : Course.Good c → InRange σ → HRate R → Data.Secure (c.s 0) d →
    (stretch c σ d).Success R c σ d ∧
    (c.up = false → (stretch c σ d).start.2 = 0) ∧
    (c.up = true → (stretch c σ d).stop.2 = 0)
  plot_stretch {R c σ d} : Course.Good c → HRate R →
    (∀ z, ‖z‖ < 1 → InRange (σ z) ∧ Data.Secure (c.s 0) (d z)) →
    Disc σ → Data.Plot d → Reach.Plot c (fun z => stretch c (σ z) (d z))
  adjusts {R c σ d h} : Course.Good c → c.up = true → InRange σ → HRate R →
    Data.Secure (c.s 0) d → Tiny R h →
    (adjust c σ d h).Success R c σ d ∧
      (adjust c σ d h).start.2 = (stretch c σ d).start.2 + h
  plot_adjust {R c σ d h} : Course.Good c → c.up = true → HRate R →
    (∀ z, ‖z‖ < 1 → InRange (σ z) ∧ Data.Secure (c.s 0) (d z) ∧ Tiny R (h z)) →
    Disc σ → Data.Plot d → Height.Plot h →
    Reach.Plot c (fun z => adjust c (σ z) (d z) (h z))

end Span

end HarmonicTransfer.Tip

end

end OAI.MathematicalPhysics.NavierStokes
