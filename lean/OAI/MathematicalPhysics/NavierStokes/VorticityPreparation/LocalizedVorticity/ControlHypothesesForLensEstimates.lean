module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Lens.Frame
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.PacketScoreEstimates
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.PotentialSynthesis.Statement

/-! # A prescription rig

To make the lens estimates independent of the particular control synthesis,
we specify only what is needed of the latter. Namely we feed bounded-cost
compact commands into a device; this supplies motions suitable for the paying
convention, with *exact endpoints*. -/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.IncompressibleFlow.VolumePreserving OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set Metric

namespace VorticityPreparation.LocalizedVorticity.Lens
open Analysis.AsymptoticField

/-- One local setup:
`seat` is both the allowed radius of command support and
the limit of possible damage at endpoints; `work` covers also the
in-motion images of that seat. Lenses themselves use smaller radii:
`scope` and `aperture`. -/
structure Rig where
  cmd : Motion → Motion
  scope : ℝ
  /-- Room to spare around the scope. Strength of required margin
  is independent of scope exponent. -/
  margin : ℝ
  /-- An independent speed parameter for pacing downstream instruction libraries. -/
  speed : ℝ
  seat : ℝ
  work : ℝ
  support : ℝ
  pay : ControlBudget

namespace Rig

abbrev aperture (r : Rig) := r.scope * r.margin

def side (r : Rig) := sideSupp (closedBall 0 r.support)

/-- An unperiodized unit-time motion with a schedule, tracking joint velocity cost. -/
def Seal (r : Rig) (Q : ℝ) (F : Motion) : Prop :=
  (r.pay.bid Q).Event 0 1 F

/-- The task: given a unit motion supported in the seat, the rig
returns a paid unit motion, tame and exactly reaching its endpoint.
One can run many such commands one after another and even form
large loops this way, retaining payment and exact node agreements;
of course the composed motion itself need not be tame. -/
structure Does (r : Rig) (input cost : ℝ) : Prop where
  act {F : Motion} : F.IsMove → F.SupportedIn (closedBall 0 r.seat) → F.Bound input →
    r.Seal cost (r.cmd F) ∧ (r.cmd F).Bound cost ∧ (r.cmd F) 1 = F 1

structure Good (r : Rig) (p : Cell) : Prop where
  seat_min : 1 ≤ r.seat
  work_min : r.seat ≤ r.work
  support_min : r.work ≤ r.support
  seat : r.pay.seat = closedBall 0 r.seat
  room : 100 * r.support ≤ p.L
  length : r.pay.L = p.L
  pay : r.pay.Good
  badge : ∀ x ∈ p.badge, ∀ k, r.work < ‖x + perShift p.L k‖
  cover : r.pay.S ⊆ closedBall 0 r.support
  pose {f g} : r.pay.pose f g → MapsTo f (closedBall 0 r.seat) (closedBall 0 r.work)

open ControlBudget
variable {r : Rig} {p : Cell} {F : Motion} {P Q : ℝ}

/-- Change the class of ambient fields that may drive the rig. Its commands,
region of operation and costs are unchanged. -/
def withFields (r : Rig) (A : Set (R3 → R3)) : Rig :=
  { r with pay := r.pay.withFields A }

/-- The rig still meets the cell specifications if the new field class contains
zero and is closed under scalar multiplication. -/
theorem Good.withFields (h : r.Good p) {A : Set (R3 → R3)} (zero : 0 ∈ A)
    (scale : ∀ a : ℝ, MapsTo (a • ·) A A) : (r.withFields A).Good p :=
  { h with pay := h.pay.withFields zero scale }

/-- Any command that realizes a motion still does so, at the same cost,
when the class of allowed fields is enlarged. -/
theorem Does.withFields (h : r.Does P Q) {A : Set (R3 → R3)} (sub : r.pay.A ⊆ A) :
    (r.withFields A).Does P Q where
  act move support bound := by
    obtain ⟨ev, cost, endpoint⟩ := h.act move support bound
    exact ⟨(ControlBudget.covers_withFields (p := r.pay.bid Q) sub).event ev, cost, endpoint⟩

theorem Seal.one_le (h : r.Seal P F) : 1 ≤ P := Event.one_le h

theorem Seal.vel (h : r.Seal P F) : F.VelBound P := Event.vel h

theorem Seal.move (h : r.Seal P F) : F.IsMove := h.toIsMove

theorem Good.supp (hr : r.Good p) (h : r.Seal P F) :
    F.SupportedIn (closedBall 0 r.support) :=
  h.supp.mono hr.cover

/-- The labels in the seat have the same *set* of images under
the real and the exterior motion (by bijectivity). Hence even
these images stay within the work radius. -/
theorem Good.reach (hr : r.Good p) (h : r.Seal P F) (t : ℝ) :
    MapsTo (F t) (closedBall 0 r.seat) (closedBall 0 r.work) := by
  obtain ⟨U, u, e⟩ := h.tether
  intro x hx
  rw [← U.apply_symm_apply t (F t x)]
  apply hr.pose (u.pose t)
  by_contra hy
  have g := e t (U.symm t (F t x)) (by change _ ∉ r.pay.seat; rwa [hr.seat])
  rw [U.apply_symm_apply] at g
  exact hy (by rwa [(F.bijective t).injective g])

theorem Seal.mono (hr : r.Good p) (h : r.Seal P F) (le : P ≤ Q) : r.Seal Q F :=
  (hr.pay.raise le).event h

theorem Good.refl (hr : r.Good p) : r.Seal 1 Motion.refl :=
  Event.refl (hr.pay.bid le_rfl) zero_le_one

theorem Seal.reverse (hr : r.Good p) (h : r.Seal P F) : r.Seal P F.reverse :=
  Event.reverse (hr.pay.bid h.one_le) h

/-- Place the seal at final price. -/
theorem Seal.slot {a b : ℝ} (hr : r.Good p) (h : r.Seal P F)
    (le : P ≤ r.pay.P) (dt : P ≤ (b - a) * r.pay.P) :
    r.pay.Event a b (F.slot a b) :=
  h.cash hr.pay le dt

theorem Seal.chain {T : ℕ → ℝ} {f : ℕ → Motion} {n} (hr : r.Good p)
    (hP : 1 ≤ P) (hQ : 1 ≤ Q) (h0 : 0 ≤ T 0) (hn : T n ≤ 1)
    (ht : ∀ j < n, Q⁻¹ ≤ T (j + 1) - T j) (h : ∀ j < n, r.Seal P (f j)) :
    r.Seal (P * Q) (Motion.chain T f n) := by
  have bid := hr.pay.bid (one_le_mul_of_one_le_of_one_le hP hQ)
  have aux (m) (hm : m ≤ n) :
      (r.pay.bid (P * Q)).Event (T 0) (T m) (Motion.chain T f m) := by
    induction m with
    | zero => exact .refl bid le_rfl
    | succ m ih =>
      have dq := inv_pos.mpr (one_pos.trans_le hQ)
      refine (ih (Nat.le_of_succ_le hm)).seq
        (Event.slot hr.pay (h m hm) hQ (sub_pos.mp (dq.trans_le (ht m hm))) ?_)
      simpa using inv_anti₀ dq (ht m hm)
  exact (aux n le_rfl).pad bid h0 hn

end Rig

/-- The scales used when constructing lenses.
`g` budgets the geometric user inputs (aperture, pitch, ...); `s` budgets
an excursion and its optical marker; `b` budgets the resulting schedule.
-/
structure RigScale [Scale] (p : RepresentativeSequence Cell)
    (r : RepresentativeSequence Rig) (g s b : ℝ) : Prop
    extends StrokeScale p where
  pos : 0 < g
  opt : 10 ^ 12 * g ≤ s
  final : 10 ^ 18 * s ≤ b
  gap : Ev i, scalePower (10 ^ 12 * b) i ≤ (p i).E
  main : Ev i, 1 ≤ (p i).N ∧ (p i).N ≤ scalePower g i
  cell : Ev i, ((p i).V ^ ((2 : ℝ) / 3) * (p i).h / (p i).E) ∈
    Icc (scalePower (-g) i) (scalePower g i)
  good : Ev i, (r i).Good (p i)
  seat : Ev i, 1 ≤ (r i).scope ∧ (r i).scope ≤ scalePower g i ∧
    1 ≤ (r i).margin ∧ (r i).margin ≤ (r i).scope ∧
    (r i).scope * (r i).margin ^ 9 ≤ (r i).seat
  margin : Grows fun i => (r i).margin
  pay : Ev i, (r i).pay.P = scalePower b i
  does : Ev i, (r i).Does (scalePower (100 * g) i) (scalePower (s / 10 ^ 6) i)

end VorticityPreparation.LocalizedVorticity.Lens

/-! ## Scales for assembling arithmetic

Positions in a working pocket of radius `R`, nested in the buffered
region of the motion rig. `N` and `R` grow at rate at most `a`.
Statements supply a constant, and hold if the geometric exponent
`g` is at least this constant times `a`. The freedom in `g` allows
for instance for the cell motions to have high spatial frequencies.
-/

namespace VorticityPreparation.LocalizedVorticity
open Analysis.AsymptoticField Lens

structure PocketScale [Scale] (p : RepresentativeSequence Cell)
    (r : RepresentativeSequence Rig) (R : RepresentativeSequence ℝ) (a g s b : ℝ) : Prop
    extends RigScale p r g s b where
  width : 0 < a
  base : Ev i, (p i).N ≤ scalePower a i
  power_le_N : Grows fun i => (p i).N
  radius : Ev i, R i ∈ Set.Icc 1 (scalePower a i)
  within : Ev i, (r i).margin * R i ≤ (r i).scope
  speed : Ev i, (r i).speed ∈ Set.Icc 1 (scalePower a i)

def ForPockets (P : Cell → Rig → ℝ → Prop) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ [Scale] ⦃p r R a g s b⦄,
    PocketScale p r R a g s b → C * a ≤ g → Ev i, P (p i) (r i) (R i)

end VorticityPreparation.LocalizedVorticity

/-! ## Running rigs at a synthesis station

A single station can serve many operations. Each operation may set up
a rig in translated coordinates, using a local round seat. After the
operation we can translate back (possibly enlarging the seat). The
common cost includes protection of remote labels. In fixed station
coordinates we have a radial estimate and an exterior twist.
-/

namespace VorticityPreparation.LocalizedVorticity

def MotionSchedule.shifted (s : MotionSchedule) (c : R3) : MotionSchedule :=
  { s with H := fun t x => s.H t (x - c) }

namespace Lens
open PotentialSynthesis

/-- One synthesis device. It serves commands supported in radius
`r`; issues pulses harmonic in radius `W` and supported in radius
`8*W`. Our budget measures tether tameness in space more tightly
than in time: although synthesis pulses can be very rapid, we need
only pay the lower cost for spatial poses. -/
structure Station where
  device : Device
  L : ℝ
  P : ℝ
  spatial : ℝ
  r : ℝ
  W : ℝ
  N : ℝ
  H : ℝ
  cost : ℝ

namespace Station
variable (s : Station)

/-- Spatial guarantees on a tether at the station. -/
structure Snapshot (f g : R3 → R3) : Prop where
  radial (x) : |‖f x‖ - ‖x‖| ≤ s.H⁻¹
  twist : ∃ k, |k| ≤ s.device.L ∧
    ∀ x, ‖x‖ ∈ Icc (2 * s.r) s.W → dist (f x) (PotentialSynthesis.twist k x) ≤ s.H⁻¹
  fwd : ∀ k x, JetBoundAt k 2 s.spatial⁻¹ (fun y => f y - y) x s.spatial
  bwd : ∀ k x, JetBoundAt k 2 s.spatial⁻¹ (fun y => g y - y) x s.spatial

/-- Keep the cost, support and label protection of the station. Test whether a
field belongs to `fields` in coordinates centered at `c`. -/
def budgetFor (fields : Set (R3 → R3)) (c : R3) (A : Set R3) : ControlBudget where
  L := s.L
  P := s.P
  ε := s.P * s.device.ε
  β := envelope
  S := {x | ‖x + c‖ ≤ 8 * s.W}
  A := {u | (fun x => u (x - c)) ∈ fields}
  seat := A
  pose f g := s.Snapshot (fun x => f (x - c) + c) (fun y => g (y - c) + c)

/-- In coordinates centered at `c`, protect labels outside `A`. On the workspace the
instantaneous field is a scalar multiple of one of the four basic instruments. -/
def budget (c : R3) (A : Set R3) : ControlBudget :=
  s.budgetFor (BasicOn (ball 0 s.W)) c A

/-- Reserve enough for the radial image estimate, in local coordinates. -/
def room (c : R3) (seat : ℝ) := seat + 2 * ‖c‖ + 1

def rig (c : R3) (seat work scope margin speed : ℝ) : Rig where
  cmd F := (s.device.refMotion (F.shifted c)).shifted (-c)
  scope := scope
  margin := margin
  speed := speed
  seat := seat
  work := work
  support := 10 * s.W
  pay := s.budget c (closedBall 0 seat)

/-- Numerical criterion at a station. -/
structure Funded (d : ℕ) : Prop where
  good : s.device.Good d s.r s.W s.N s.H
  scales : 1 ≤ s.r ∧ s.r ≤ s.W ∧ 1 ≤ s.N ∧ max s.N s.W ≤ s.H
  degree : d ≠ 0
  joint : 8 * (s.device.L * s.H ^ d) ^ 3 ≤ s.cost
  space : 2 * (s.device.L * (max s.N s.W) ^ d) ^ 3 ≤ s.spatial
  pulse : 1 ≤ s.P
  fits : 100 * (10 * s.W) ≤ s.L

/-- Ready to run. -/
def Good : Prop := ∃ d, s.Funded d

end Station

/-! ## Booth

`Booth` is a concrete common budget; varying the seat allows
deployment under local or schedule-wide tether guarantees. A booth
may graciously accept pulses from a station, or from a different
replay device dressed by rotation and dilation.
-/

/-- Budget serving a region of radius `r` with support radius
`W`. Less demanding than a station: no twist or spatial snapshot
requirement. -/
structure Booth where
  L : ℝ
  P : ℝ
  ε : ℝ
  H : ℝ
  r : ℝ
  W : ℝ

namespace Booth

def budget (b : Booth) (seat : ℝ) : ControlBudget where
  L := b.L
  P := b.P
  ε := b.ε
  β := envelope
  S := closedBall 0 b.W
  A := HarmOn (ball 0 b.r)
  seat := closedBall 0 seat
  pose f _ := ∀ x, |‖f x‖ - ‖x‖| ≤ b.H⁻¹

structure Good (b : Booth) : Prop where
  one_le : 1 ≤ b.P
  nonneg : 0 ≤ b.ε
  high : 0 < b.H
  rad : 0 < b.r
  supp : 0 < b.W

/-- This booth can accept payments at the station (in centered
coordinates, for any seat radius): explicit cover criterion. -/
structure Admits (b : Booth) (s : Station) : Prop where
  length : s.L = b.L
  cost : s.P ≤ b.P
  error : s.P * s.device.ε ≤ b.ε
  radial : 0 < b.H ∧ b.H ≤ s.H
  harmonic : b.r ≤ s.W
  support : 8 * s.W ≤ b.W

/-- Dressed replay of a unit device event, leaving rest on the outer thirds. -/
def dress (F : Motion) (O : Axes) (r a b : ℝ) : Motion :=
  (((F.conjOrtho O).dilate r).reparam (fun t => 3 * t - 1)
    ((contDiff_const.mul contDiff_id).sub contDiff_const)).slot a b

theorem dress_apply (F : Motion) (O : Axes) {r : ℝ} (hr : 0 < r) (a b t x) :
    dress F O r a b t x =
      r • O (F (3 * ((t - a) / (b - a)) - 1) (O.symm (r⁻¹ • x))) := by
  rw [dress, Motion.slot_apply, Motion.reparam_apply, Motion.dilate_apply _ hr.ne']
  rfl

theorem velocity_dress (F : Motion) (O : Axes) {r : ℝ} (hr : 0 < r) (a b t x) :
    (dress F O r a b).velocity t x =
      (3 / (b - a)) • r • O (F.velocity (3 * ((t - a) / (b - a)) - 1) (O.symm (r⁻¹ • x))) := by
  rw [dress, Motion.velocity_slot, Motion.velocity_reparam,
    Motion.velocity_dilate _ hr.ne', Motion.velocity_conjOrtho]
  have h (u : ℝ) : deriv (fun s => 3 * s - 1) u = 3 := by
    simp
  rw [h, smul_smul, show 1 / (b - a) * 3 = 3 / (b - a) by ring]

end Booth

/-! Shorthand namespace for working with booth events.
See `StationProof` for supply lemmas. -/

namespace EventAPI

export ControlBudget.Event (refl seq reverse tether)
export Rig.Seal (slot)

end EventAPI

end Lens
end VorticityPreparation.LocalizedVorticity

end

end OAI.MathematicalPhysics.NavierStokes
