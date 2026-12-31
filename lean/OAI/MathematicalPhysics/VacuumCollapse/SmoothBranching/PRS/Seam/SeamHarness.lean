module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam.Shore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam.Finish.Finish
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam.Rig

/-!
# Seam control harness

PRS I.D. A paired cap solver will use raw input paths, with selector,
seam controls and bulk unknown χ (on each side). This is the interface
for building just the seam traces for both sides, from these inputs.
They already satisfy algebraic and temporal constraints which will
enable propagation of the Einstein equations. We use `Harness.API`
also to vary the seam traces in mode probes.

* `Run` packages initial data for one trip; `Frame` extends this with
  parameters (some are only used in other parts of the solver).
* `Port` is the seam data for one side.
* A `Harness` has a port for each side and each trial path.
  It also chooses tests (lenses) on the inputs.
* For mode probes these tests have to work for a secant fan when the
  **effective** inputs of one side are close to satisfying the
  associated linear relation in the limit. This includes seam
  injections as effective control directions.
* `Harness.API`: given a frame, build the harness.

Using the separate lenses, we will get good mode tests for effective
inputs, not just raw input probes. It is important that the effective
injection in the limit may be an arbitrary *continuous* profile
on the populated bands (vanishing at their edges), even though
the seam traces for actual paths are regular.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff FastInstances

open Ultra

open Sphere Pace Finish
open scoped BoundedContinuousFunction

structure Run where
  test : Pair.Test
  G : ℝ → Pair
  n : ℕ
  T : ℝ
  inner : Bool
  ξ : ℝ → ℝ
  trip : Trip test G n T inner ξ

namespace Run

def shore (R : Run) (i : Bool) (a : ℝ) : Shore :=
  ⟨R.G (R.ξ a), i, R.trip.stair.valid _⟩

end Run

structure Frame extends Run where
  deck : Deck
  D : ℝ
  c : ℝ
  c_pos : 0 < c
  cheap : c ≤ 0.01
  arc : Bool → ℝ → C(deck.J, ℝ)

instance Deck.space (d : Deck) : CompactSpace d.J :=
  isCompact_iff_compactSpace.mp d.compact

instance Deck.nonempty (d : Deck) : Nonempty d.J := ⟨0, d.zero_mem⟩

/-! ### Optional additional instance shortcuts with FastInstances -/

namespace Swift
open scoped FastInstances.Normed

section

variable (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℂ A] [NormedAddCommGroup B]
  [NormedSpace ℂ B]
@[reducible] scoped instance (priority := 1001) : NormedSpace ℝ ℂ := by
  infer_instance
@[reducible] scoped instance (priority := 1001) : NormedSpace ℂ ℂ := by
  infer_instance
@[reducible] scoped instance (priority := 1001) : NormedSpace ℂ (A × B) := by
  infer_instance
@[reducible] scoped instance (priority := 1001) : Module ℂ A := by
  infer_instance
@[reducible] scoped instance (priority := 1001) : SMul ℂ A := by
  infer_instance

end

variable (d : Deck) (r : Radial) (x : ℝ)

@[reducible] scoped instance (priority := 1001) : NormedAddCommGroup C(d.J, ℝ) := by
  infer_instance
@[reducible] scoped instance (priority := 1001) : NormedSpace ℝ C(d.J, ℝ) := by
  infer_instance

@[reducible] scoped instance (priority := 1001) : NormedAddCommGroup C(d.J, ℂ) := by
  infer_instance
@[reducible] scoped instance (priority := 1001) : NormedSpace ℝ C(d.J, ℂ) := by
  infer_instance
@[reducible] scoped instance (priority := 1001) : NormedSpace ℂ C(d.J, ℂ) := by
  infer_instance

@[reducible] scoped instance (priority := 1001) : NormedAddCommGroup (ℕ →ᵇ ℝ) := by
  infer_instance
@[reducible] scoped instance (priority := 1001) : NormedSpace ℝ (ℕ →ᵇ ℝ) := by
  infer_instance

@[reducible] scoped instance (priority := 1001) : NormedAddCommGroup (ℕ →ᵇ ℂ) := by
  infer_instance
@[reducible] scoped instance (priority := 1001) : NormedSpace ℝ (ℕ →ᵇ ℂ) := by
  infer_instance
@[reducible] scoped instance (priority := 1001) : NormedSpace ℂ (ℕ →ᵇ ℂ) := by
  infer_instance

@[reducible] scoped instance (priority := 1001) : NormedAddCommGroup ↥(Mode.slots r x) := by
  infer_instance
@[reducible] scoped instance (priority := 1001) : NormedSpace ℝ ↥(Mode.slots r x) := by
  infer_instance
@[reducible] scoped instance (priority := 1001) : NormedSpace ℂ ↥(Mode.slots r x) := by
  infer_instance

end Swift

open scoped FastInstances.Normed Swift

namespace Frame
variable (F : Frame)

/-! ## Paths and probes -/

abbrev X := (ℝ × ℝ) × (ℕ →ᵇ ℝ)
abbrev Sheet : Type := C(F.deck.J, ℝ)
abbrev Y := F.Sheet × F.Sheet

abbrev Path := ℝ → Point X F.Y

def base : Base (Point X F.Y) where
  point a := (a,0,F.arc false a,F.arc true a)
  c := F.c

abbrev scene := F.base.scene

def read₁ (i : Bool) (y : F.Y) : F.Sheet :=
  match i with
  | false => y.1
  | true => y.2

def bulk (i : Bool) (x : F.Path) (s : ℝ) : F.Sheet := F.read₁ i (x s).2.2

abbrev XC := (ℂ × ℂ) × (ℕ →ᵇ ℂ)
abbrev Leaf : Type := C(F.deck.J, ℂ)
abbrev YC := F.Leaf × F.Leaf

abbrev Z := XC × F.YC

def controls : View X XC :=
  (View.scalar.prod View.scalar).prod (View.scalar.bounded ℕ)

def page : View F.Sheet F.Leaf :=
  View.scalar.contMap _

def book : View F.Y F.YC :=
  F.page.prod F.page

def view : View (X × F.Y) F.Z :=
  controls.prod F.book

def oscRead : F.Z →L[ℝ] Point X F.Y :=
  (0 : F.Z →L[ℝ] ℝ).prod F.view.rp

end Frame

structure ChannelMode (F : Frame) where
  i : Bool
  a : ℝ
  lam : ℂ
  mem : a ∈ Icc (-1) 1
  right : 0 ≤ lam.re

namespace ChannelMode
variable {F : Frame} (m : ChannelMode F)

def bench : Bench F.base m.a m.lam F.Z :=
  Bench.make F.base m.mem m.right F.oscRead

def shore : Shore := F.shore m.i m.a

abbrev Ctrl : Type := (ℂ × ℂ) × ↥(Mode.slots (m.shore.p.rad m.i) m.shore.m)
abbrev Eff := F.Leaf × m.Ctrl

abbrev Map := Frame.XC →ₗ[ℂ] m.Ctrl

def proj (r : m.Map) : F.Z →ₗ[ℂ] m.Eff :=
  ((if m.i then LinearMap.snd ℂ F.Leaf F.Leaf else LinearMap.fst ℂ F.Leaf F.Leaf).comp
    (LinearMap.snd ℂ Frame.XC F.YC)).prod (r.comp (LinearMap.fst ..))

end ChannelMode

/-! ## Seam data and constraints -/

structure Port where
  q : ℝ → ℝ
  k : ℝ → ℝ
  R : ℝ → ℝ
  l : ℝ → ℝ
  P : ℝ → ℝ
  feed : ℝ × ℝ → ℝ

namespace Port
variable (b : Port)

def D (s : ℝ) : ℝ := b.R s ^ 2 * Radial.moment (-2) (fun z => b.feed (s,z))
def C (s : ℝ) : ℝ := b.R s ^ 2 * Radial.moment 0 (fun z => b.feed (s,z))
def U (s : ℝ) : ℝ := b.R s ^ 2 * Radial.moment 2 (fun z => b.feed (s,z))
def A (s : ℝ) : ℝ := 2 * b.l s * b.P s
def B (s : ℝ) : ℝ := (1 - 2*b.A s - b.C s)/2

def gas (p : ℝ × ℝ) : ℝ := b.feed (p.1,√p.2) / (√p.2)^2

structure Regular (n : ℕ) : Prop where
  pos : ∀ s, 0 < b.q s
  q : BoundedJet n b.q
  k : BoundedJet n b.k
  R : BoundedJet n b.R
  l : BoundedJet n b.l
  P : BoundedJet n b.P
  feed : ContDiff ℝ 1 b.feed
  gas : BoundedJet n b.gas
  nonneg : ∀ s z, 0 < z → 0 ≤ b.feed (s,z)
  dR : ∀ s, HasDerivAt b.R ((b.P s - 1 + b.q s * b.l s) * b.R s) s
  dl : ∀ s, HasDerivAt b.l
    (b.k s * b.l s - b.B s - b.q s * (b.l s ^ 2 - b.D s)) s
  dP : ∀ s, HasDerivAt b.P
    (-b.k s * b.P s - b.P s ^ 2 + b.U s/4 - b.q s * b.B s) s

structure Match (c : Port) (s : ℝ) : Prop where
  q : c.q s = b.q s
  R : c.R s = b.R s
  k : b.k s + c.k s = -deriv b.q s / b.q s
  l : c.l s = b.P s / b.q s
  feed : ∀ z, 0 < z → c.feed (s,2*b.q s/z) = b.feed (s,z)

structure Same (c : Port) (s : ℝ) : Prop where
  q : b.q s = c.q s
  k : b.k s = c.k s
  R : b.R s = c.R s
  l : b.l s = c.l s
  P : b.P s = c.P s
  feed : ∀ z, b.feed (s,z) = c.feed (s,z)

end Port

structure Harness (F : Frame) where
  port : Bool → F.Path → Port
  eye : Bool → Lens F.scene

namespace Harness
variable {F : Frame} (H : Harness F)

/-- The mode seam secant for f at fixed normalized momentum.
Written here at the observation time only. -/
def Response (m : ChannelMode F) (r : m.Map) : Prop :=
  ∀ z : Hy F.Z, ∀ e : m.Eff, m.proj r z ⇢ e →
    let T := m.shore
    let p : Hy Port := H.port m.i (m.bench.probe z)
    sec (m.bench.d z) (p.R 0) 1 ⇢ e.2.1.1.re ∧
    sec (m.bench.d z) (p.P 0) (T.r.P 0) ⇢ e.2.1.2.re ∧
    ∀ v, 0 < v →
      sec (m.bench.d z)
        (p.feed (0,v * (√(2*p.q 0) / √(2*T.r.q 0)))) (T.r.f 0 v) ⇢
          T.o * (e.2.2.val v).re

structure Works : Prop where
  regular : ∀ (i : Bool), ∀ x : Hy F.Path, F.scene.good x →
    Ev ((H.port i x).Regular (F.n+3) ∧ ∀ s, (H.port i x).Match (H.port (!i) x) s)
  empty : F.inner = false → ∀ (i : Bool), ∀ x : Hy F.Path, F.scene.good x →
    Ev (∀ s, (x s).1 = -1 → ∀ z, 0 < z → (H.port i x).feed (s,z) = 0)
  agree : ∀ (i : Bool), ∀ x y : Hy F.Path, F.scene.good x → F.scene.good y →
    Ev (∀ s, (∀ t, s ≤ t → (x t).1 = (y t).1 ∧ (x t).2.1 = (y t).2.1) →
      (H.port i x).Same (H.port i y) s)
  raw : ∀ i (P : Panel F.scene), F.base.raw.Fits P → (H.eye i).Fits P
  bulk : ∀ i, (H.eye i).Plays (F.bulk i) (F.arc i)
  q : ∀ i, (H.eye i).Plays (fun x => (H.port i x).q) (fun a => (F.shore i a).r.q 0)
  k : ∀ i, (H.eye i).Plays (fun x => (H.port i x).k) (fun a => (F.shore i a).r.k 0)
  R : ∀ i, (H.eye i).Glows (fun x => (H.port i x).R) (fun _ => 1)
  l : ∀ i, (H.eye i).Glows (fun x => (H.port i x).l) (fun a => (F.shore i a).r.l 0)
  P : ∀ i, (H.eye i).Glows (fun x => (H.port i x).P) (fun a => (F.shore i a).r.P 0)
  profile : ∀ i, ∀ ⦃x : Hy F.Path⦄ ⦃s : Hy ℝ⦄ ⦃a⦄, F.scene.Mark x s a →
    ∀ t z, 0 < z →
      At 1 (fun p => (H.port i x).feed (s+p.1,p.2)) (fun p => (F.shore i a).r.f 0 p.2) (t,z)
  marked : ∀ i, ∀ ⦃x : Hy F.Path⦄ ⦃s : Hy ℝ⦄ ⦃a⦄, F.scene.Mark x s a →
    ∀ z : Hy ℝ, Ev (0 < z) → Ev ((H.port i x).feed (s,z) ≠ 0) →
      ∃ w, z ⇢ w ∧ 0 < w ∧ |w^2/2 - (F.shore i a).r.q 0| ≤ 2*w
  feed : ∀ i, ∀ ⦃P : Panel F.scene⦄, (H.eye i).Fits P →
    ∀ (u z : Hy (Tri → ℝ)) (t w : ℝ),
      (∀ j : Tri, u j ⇢ t) → (∀ j : Tri, z j ⇢ w) → 0 < w →
        P.Lit ((F.shore i P.a).r.f 0 w)
          (fun j b => (H.port i (P.u j b)).feed (P.s j + u j,z j))
  display : ∀ m : ChannelMode F, ∃ r : m.Map,
    Display m.bench (H.eye m.i) (m.proj r) ∧ H.Response m r

class API : Prop where
  make (F : Frame) : ∃ H : Harness F, H.Works

end Harness

/-! ## Path data at the seam -/

namespace Run
variable (R : Run) (i : Bool)

lemma m : ContDiff ℝ ∞ (fun t => (R.shore i t).m) :=
  contDiff_iff_contDiffAt.mpr fun t =>
    ((R.trip.stair.smooth _).m i).comp t R.trip.smooth.contDiffAt

lemma h : ContDiff ℝ ∞ (fun t => (R.shore i t).h) := by
  have hc : ContDiff ℝ ∞ (fun t => (R.G (R.ξ t)).c i) :=
    contDiff_iff_contDiffAt.mpr fun t =>
      ((R.trip.stair.smooth _).c i).comp t R.trip.smooth.contDiffAt
  exact (R.m i).sub hc

lemma regular (t : ℝ) (n : ℕ) :
    Radial.RegularAt n (fun b => (R.G b).rad i) (R.ξ t) (0 + (R.shore i t).m) :=
  ((R.trip.stair.smooth _).low _ i _
    ((R.shore i t).y_dom (R.shore i t).zero_mem)).regular (R.shore i t).q_seam.ne'

private lemma site :
    ContDiff ℝ ∞ (fun t => (R.ξ t,0 + (R.shore i t).m)) :=
  R.trip.smooth.prodMk (contDiff_const.add (R.m i))

lemma q : ContDiff ℝ ∞ (fun t => (R.shore i t).r.q 0) :=
  contDiff_infty.mpr fun n => contDiff_iff_contDiffAt.mpr fun t => by
    have h := (R.regular i t n).q.comp t (contDiff_infty.mp (R.site i) n).contDiffAt
    exact h

lemma k : ContDiff ℝ ∞ (fun t => (R.shore i t).r.k 0) :=
  contDiff_infty.mpr fun n => contDiff_iff_contDiffAt.mpr fun t => by
    have h := (R.regular i t n).k.comp t (contDiff_infty.mp (R.site i) n).contDiffAt
    exact h

lemma l : ContDiff ℝ ∞ (fun t => (R.shore i t).r.l 0) :=
  contDiff_infty.mpr fun n => contDiff_iff_contDiffAt.mpr fun t => by
    have h := (R.regular i t n).l.comp t (contDiff_infty.mp (R.site i) n).contDiffAt
    exact h

lemma P : ContDiff ℝ ∞ (fun t => (R.shore i t).r.P 0) :=
  contDiff_const.sub ((R.q i).mul (R.l i))

lemma o : ContDiff ℝ ∞ (fun t => (R.shore i t).o) := by
  have e (t) : (R.shore i t).o = ((R.G (R.ξ t)).rad i).R (0 + (R.shore i t).m) := by
    rw [zero_add]
    rfl
  simp only [e]
  exact contDiff_infty.mpr fun n => contDiff_iff_contDiffAt.mpr fun t => by
    have h := (R.regular i t n).R.comp t (contDiff_infty.mp (R.site i) n).contDiffAt
    exact h

lemma f : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (R.shore i p.1).r.f 0 p.2) := by
  simp only [Shore.f]
  refine ((R.o i).comp contDiff_fst).mul ?_
  have hc := (R.site i).comp (contDiff_fst (F := ℝ))
  have c := hc.fst.prodMk (hc.snd.prodMk contDiff_snd)
  exact contDiff_infty.mpr fun n => contDiff_iff_contDiffAt.mpr fun p => by
    have h := ((R.regular i p.1 n).f p.2).comp p (contDiff_infty.mp c n).contDiffAt
    exact h

end Run

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam
