module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat.Plane.DAPI
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat.Plane.DHyperbolic
import Mathlib.Algebra.Ring.Periodic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VPrice

/-!
# Coding the dynamics

Proofs for the interface:

* States and transitions (via beta coding)
* Scores and forcing
* Synchronization (using triples)
* Local reduction to states
* Two-step specification (starting synchronization)
* Assembly
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat.Plane

set_option autoImplicit false

noncomputable section
open scoped StableAttractors.Price StableAttractors.VPrice

open Set
local notation "J" => Icc (0:ℝ) 1

/-! ## States, digits and transitions.

The lattice (1,1) shift lets us recenter the expanding label in a
standard interval, by reading one beta digit per step. The beta coding needs
only **two** standard intervals here: the expansion of one has remainder
`1-r`, and so does the expansion of this remainder!

A state is a distribution on a regular arc covering a standard label
interval. The distribution is encoded in the parametrization (implicitly:
uniform parameter). Also we remember an accumulated score function
along the arc.
-/

inductive Shape
  | long | short

namespace Shape

def span : Shape → ℝ
  | long => 1
  | short => 1 - r

def size : Shape → ℕ
  | long => 1002
  | short => 1001

variable (s : Shape)

lemma length : s.span ∈ Icc (9/10) 1 := by
  cases s <;> rw [span] <;> price only [r_pos, r_lt]

lemma many : s.size ∈ Icc 1001 1002 := by
  cases s <;> rw [size] <;> price only

lemma expand : beta * s.span = s.size - r := by
  cases s <;> rw [span, size] <;> price only [beta_add_r, beta_mul_r]

def next (i : ℕ) : Shape :=
  if i+1 = s.size then short else long

/-- Label of a digit boundary. Clamps at the last endpoint. -/
def knot (i : ℕ) : ℝ := min s.span ((i:ℝ) / beta)

lemma knot_mem (i : ℕ) : s.knot i ∈ Icc 0 s.span := by
  unfold knot
  price only [s.length, beta_pos]

lemma knot_first : s.knot 0 = 0 := by
  unfold knot
  price only [s.length]

lemma knot_last : s.knot s.size = s.span := by
  unfold knot
  price only [s.expand, r_pos, beta_pos]

lemma knot_left {i : ℕ} (hi : i < s.size) : beta * s.knot i = i := by
  unfold knot
  price only [s.expand, hi, r_lt_one, beta_pos]

lemma knot_right {i : ℕ} (hi : i < s.size) :
    beta * s.knot (i+1) = i + (s.next i).span := by
  unfold next
  split
  next h =>
    rw [h, s.knot_last, s.expand, span]
    price only [h]
  next h =>
    rw [s.knot_left (lt_of_le_of_ne hi h), span]
    price only

lemma knot_lt {i : ℕ} (hi : i < s.size) : s.knot i < s.knot (i+1) := by
  price only [s.knot_left hi, s.knot_right hi, beta_pos, (s.next i).length]

end Shape

/-- Data for the whole machine. -/
structure Book where
  τ : Trap
  m : Drive Pt
  C : ℝ
  period : ℕ
  period_pos : 0 < period
  periodic : ∀ n, m (n + period) = m n
  ref : Reference τ m C

/-- Chart origin in label space. This places digit `i` into marker `i+50`,
so the digits near either endpoint give arcs with extra lane clearance. -/
def origin := 50 / (beta - 1)

lemma origin_eq : beta * origin = 50 + origin := by
  unfold origin
  price only [beta_bounds]

lemma origin_bounds : origin ∈ Icc 0 (1/10) := by
  unfold origin
  price only [beta_bounds]

namespace Arc
variable {τ : Trap} (c : Arc τ) {d : Drive Pt}

def code (d : Drive Pt) (t : ℝ) := c.label d t - origin

lemma code_strict (h : Fitted τ d) : StrictMonoOn (c.code d) J :=
  fun _ ha _ hb lt => sub_lt_sub_right (c.label_strict h ha hb lt) _

lemma code_ivt (h : Fitted τ d) {u : ℝ} (hu : u ∈ Icc (c.code d 0) (c.code d 1)) :
    ∃ t ∈ J, c.code d t = u :=
  intermediate_value_Icc zero_le_one
    ((c.label_continuous h).sub continuousOn_const) hu

lemma code_near (h : Fitted τ d) {t : ℝ} (ht : t ∈ J) :
    |c.code d t + origin - c.x t| ≤ τ.δ / 100 := by
  rw [code, sub_add_cancel]
  exact c.label_near h ht

end Arc

structure State (b : Book) where
  phase : ℕ
  shape : Shape
  arc : Arc b.τ
  past : ℝ → ℝ
  regular : arc.Regular b.C
  lo : arc.code (b.m.drop phase) 0 = 0
  hi : arc.code (b.m.drop phase) 1 = shape.span
  band {t} : t ∈ J → |(arc.z t).2| ≤ 2000
  lips {t u} : t ∈ J → u ∈ J → |past t - past u| ≤ b.C * |arc.x t - arc.x u|

def resetBy (i : ℕ) : Pt := (-(i+50:ℝ), -(i+50:ℝ))

lemma reset_lattice (i : ℕ) : Lattice (resetBy i) :=
  ⟨-(i+50:ℤ), 0, by simp [shift_apply, resetBy]⟩

namespace State

variable {b : Book} (s : State b) {t u : ℝ}

abbrev size := s.shape.size
abbrev d := b.m.drop s.phase
abbrev label := s.arc.code s.d

lemma same_drive (s' : State b) (h : s.phase % b.period = s'.phase % b.period) :
    s.d = s'.d := by
  funext n
  have mod := Function.Periodic.map_mod_nat b.periodic
  unfold d Drive.drop
  rw [← mod (s.phase + n), ← mod (s'.phase + n),
    Nat.add_mod, h, ← Nat.add_mod]

lemma ref : Reference b.τ s.d b.C := b.ref.drop s.phase

lemma strict : StrictMonoOn s.label J := s.arc.code_strict s.ref.fitted

lemma bounds (ht : t ∈ J) : s.label t ∈ J := by
  price! only [s.strict.monotoneOn leftJ ht ht.1, s.strict.monotoneOn ht rightJ ht.2,
    s.lo, s.hi, s.shape.length]

lemma box (ht : t ∈ J) : s.arc.x t ∈ Icc (-2) 2 := by
  price! only [s.bounds ht, origin_bounds, s.arc.code_near s.ref.fitted ht, b.τ.small]

lemma length : s.arc.x 1 - s.arc.x 0 ∈ Icc (1/2) 2 := by
  price! only [s.lo, s.hi, s.shape.length, b.τ.small,
    s.arc.code_near s.ref.fitted leftJ, s.arc.code_near s.ref.fitted rightJ]

/-! The digit partition. -/

lemma finds (i : ℕ) : ∃ t ∈ J, s.label t = s.shape.knot i :=
  s.arc.code_ivt s.ref.fitted (by rw [s.lo, s.hi]; exact s.shape.knot_mem i)

def cut (i : ℕ) := (s.finds i).choose

lemma cut_mem (i : ℕ) : s.cut i ∈ J := (s.finds i).choose_spec.1
lemma label_cut (i : ℕ) : s.label (s.cut i) = s.shape.knot i := (s.finds i).choose_spec.2

lemma cut_first : s.cut 0 = 0 := by
  refine s.strict.injOn (s.cut_mem _) leftJ ?_
  rw [s.label_cut, s.shape.knot_first]
  exact s.lo.symm

lemma cut_last : s.cut s.size = 1 := by
  refine s.strict.injOn (s.cut_mem _) rightJ ?_
  rw [s.label_cut, s.shape.knot_last]
  exact s.hi.symm

variable {i : ℕ}

lemma cut_lt (hi : i < s.size) : s.cut i < s.cut (i+1) := by
  rw [← s.strict.lt_iff_lt (s.cut_mem _) (s.cut_mem _), s.label_cut, s.label_cut]
  exact s.shape.knot_lt hi

def win (hi : i < s.size) : Window :=
  ⟨_, _, s.cut_mem _, s.cut_mem _, s.cut_lt hi⟩

lemma win_zero (hi : i < s.size) : (s.win hi).into 0 = s.cut i := (s.win hi).zero

lemma win_one (hi : i < s.size) : (s.win hi).into 1 = s.cut (i+1) := (s.win hi).one

/-! Child state: first we construct its arc. -/

def pushed := s.arc.step (s.ref.fitted 0)

def subarc (hi : i < s.size) :=
  (s.pushed.translate (reset_lattice i)).part (s.win hi)

lemma subarc_z (hi : i < s.size) (t : ℝ) : (s.subarc hi).z t =
    (s.d 0).go (s.arc.z ((s.win hi).into t)) + resetBy i := rfl

lemma label_subarc (hi : i < s.size) (ht : t ∈ J) :
    (s.subarc hi).code (b.m.drop (s.phase + 1)) t =
      beta * s.label ((s.win hi).into t) + -(i:ℝ) := by
  unfold label Arc.code Arc.label
  rw [subarc_z, drop_add]
  have h := s.arc.mem ((s.win hi).mem ht)
  rw [(s.ref.drop 1).H_shift ((s.ref.fitted 0).mem h) (reset_lattice _), s.ref.fitted.step h]
  dsimp only [resetBy]
  price only [origin_eq]

lemma band_subarc (hi : i < s.size) (ht : t ∈ J) :
    ((s.subarc hi).z t).2 ∈ Icc (-(i+50:ℝ) - 4) (-(i+50:ℝ) + 4) := by
  rw [subarc_z, Prod.snd_add]
  dsimp only [resetBy]
  have h := (s.win hi).mem ht
  price only [s.band h, (s.ref.fitted 0).vert _ (s.arc.mem h), r_pos, r_lt]

def fee (t : ℝ) := (s.d 0).cost (s.arc.z t)

lemma fee_bound (ht : t ∈ J) : |s.fee t| ≤ b.C :=
  (s.ref.turn 0).cost_bound _ (s.arc.mem ht)

/-- Update of the accumulated cost. Still Lipschitz with respect
to the new horizontal position, thanks to expansion. -/
def paid (t : ℝ) := s.past t + s.fee t

lemma paid_lips (ht : t ∈ J) (hu : u ∈ J) :
    |s.paid t - s.paid u| ≤ b.C * |s.pushed.x t - s.pushed.x u| := by
  have lip := (s.ref.turn 0).cost_lip _ (s.arc.mem ht) _ (s.arc.mem hu)
  rw [s.arc.dist_eq ht hu] at lip
  unfold paid fee pushed
  price! only [b.ref.one, lip, s.lips ht hu, (s.arc.grows (s.ref.fitted 0) ht hu).1]

lemma subarc_width (hi : i < s.size) (t u : ℝ) :
    (s.subarc hi).x t - (s.subarc hi).x u =
      s.pushed.x ((s.win hi).into t) - s.pushed.x ((s.win hi).into u) :=
  add_sub_add_right_eq_sub _ _ _

def child (hi : i < s.size) : State b where
  phase := s.phase + 1
  shape := s.shape.next i
  arc := s.subarc hi
  past t := s.paid ((s.win hi).into t)
  regular :=
    ((s.regular.step (s.ref.turn 0)).translate (reset_lattice i)).part (s.win hi)
  lo := by
    rw [s.label_subarc hi leftJ, s.win_zero,
        s.label_cut, s.shape.knot_left hi, add_neg_cancel]
  hi := by
    rw [s.label_subarc hi rightJ, s.win_one,
        s.label_cut, s.shape.knot_right hi]
    price only
  band ht := by price! only [s.band_subarc hi ht, hi, s.shape.many]
  lips ht hu := by
    rw [s.subarc_width hi]
    exact s.paid_lips ((s.win hi).mem ht) ((s.win hi).mem hu)

lemma d_child (hi : i < s.size) : (s.child hi).d = s.d.drop 1 :=
  drop_add b.m s.phase 1

lemma shape_child (hi : i < s.size) : (s.child hi).shape = s.shape.next i := rfl

lemma z_child (hi : i < s.size) (t : ℝ) : (s.child hi).arc.z t =
    (s.d 0).go (s.arc.z ((s.win hi).into t)) + resetBy i := rfl

lemma label_child (hi : i < s.size) (ht : t ∈ J) :
    (s.child hi).label t = beta * s.label ((s.win hi).into t) + -(i:ℝ) :=
  s.label_subarc hi ht

lemma past_child (hi : i < s.size) (t : ℝ) :
    (s.child hi).past t = s.past ((s.win hi).into t) + s.fee ((s.win hi).into t) := rfl

lemma marker_child (hi : i < s.size) (ht : t ∈ J) :
    (s.child hi).arc.z t ∈ marker (i+50) :=
  ⟨(s.child hi).box ht, s.band_subarc hi ht⟩

lemma low : 0 < s.size := by price! only [s.shape.many]

lemma low_marker (ht : t ∈ J) : (s.child s.low).arc.z t ∈ marker 50 := by
  simpa only [Nat.cast_zero, zero_add] using s.marker_child s.low ht

lemma grows (hi : i < s.size) (ht : t ∈ J) (hu : u ∈ J) (lt : t < u) :
    let Δ := s.arc.x ((s.win hi).into u) - s.arc.x ((s.win hi).into t)
    (s.child hi).arc.x u - (s.child hi).arc.x t ∈ Icc (1000 * Δ) (1003 * Δ) := by
  dsimp only
  have eq : (s.child hi).arc.x u - (s.child hi).arc.x t = _ := s.subarc_width hi u t
  rw [eq]
  have lt' := (s.win hi).strict lt
  have a := (s.win hi).mem ht
  have b := (s.win hi).mem hu
  rw [← abs_of_pos (sub_pos.mpr (s.arc.strict a b lt')),
    ← abs_of_pos (sub_pos.mpr (s.pushed.strict a b lt'))]
  exact s.arc.grows (s.ref.fitted 0) b a

/-! Machine data. -/

def score := s.past 0

def obs (n : ℕ) (t : ℝ) := s.d.total n (s.arc.z t)

def read (n : ℕ) (t : ℝ) := s.past t + s.obs n t

def step : Branch (State b) where
  size := s.size
  cut := s.cut
  first := s.cut_first
  last := s.cut_last
  gap _ := s.cut_lt
  child i := if hi : i < s.size then s.child hi else s

lemma step_child (hi : i < s.size) : s.step.child i = s.child hi :=
  dite_eq_left hi

lemma step_width (i : ℕ) : s.step.width i = s.cut (i+1) - s.cut i := rfl

lemma child_score (hi : i < s.size) :
    (s.step.child i).score = s.past (s.cut i) + s.fee (s.cut i) := by
  rw [s.step_child hi, score, past_child, s.win_zero]

end State

/-! ## Scores and forcing.

The branch weights are bounded away from 0 and 1; this is immediate from
distortion since every child has macroscopic width.

By equivariance the total costs from successive states are related
exactly (no coboundary errors). In particular the marker digits
0 and 100 let us force separated scores in the machine.
-/

namespace State

variable {b : Book} (s : State b) {t u : ℝ} {i : ℕ}

lemma weight_lower (hi : i < s.size) :
    1 / (5000 * Real.exp (2*b.C)) ≤ s.step.width i := by
  have exp := s.grows hi leftJ rightJ zero_lt_one
  rw [s.win_zero, s.win_one] at exp
  rw [step_width]
  have dist := s.regular.stretch s.length.2 (s.cut_mem _) (s.cut_mem _) (s.cut_lt hi).le
  price only [dist, exp, (s.child hi).length, Real.exp_pos (2*b.C)]

lemma widths (b : Book) :
    ∃ p : ℝ, 0 < p ∧ ∀ (s : State b) (i : ℕ), i < s.size → s.step.width i ∈ Icc p (1-p) := by
  refine ⟨_, ?_, fun s i hi => ⟨s.weight_lower hi, ?_⟩⟩
  · price only [Real.exp_pos (2*b.C)]
  · -- Compare an adjacent weight.
    cases i with
    | zero =>
      have bound := s.weight_lower (i := 1) (by price! only [s.shape.many])
      rw [step_width] at bound ⊢
      price! only [bound, s.cut_mem 2, s.cut_mem 0]
    | succ j =>
      have bound := s.weight_lower (Nat.lt_of_succ_lt hi)
      rw [step_width] at bound ⊢
      price! only [bound, s.cut_mem j, s.cut_mem (j+2)]

lemma phase_step (i : ℕ) (hi : i < s.size) :
    (s.step.child i).phase % b.period = (s.phase + 1) % b.period := by
  rw [s.step_child hi]
  rfl

lemma osc (ht : t ∈ J) (hu : u ∈ J) :
    |s.past t - s.past u| ≤ 4 * b.C := by
  price only [s.lips ht hu, s.box ht, s.box hu, b.ref.one]

lemma score_step (b : Book) :
    ∃ K, ∀ (s : State b) (i : ℕ), i < s.size → |(s.step.child i).score - s.score| ≤ K := by
  refine ⟨5 * b.C, fun s i hi => ?_⟩
  rw [s.child_score hi, score]
  price only [s.osc (s.cut_mem i) leftJ, s.fee_bound (s.cut_mem i)]

lemma obs_zero (t : ℝ) : s.obs 0 t = 0 := s.d.total_zero _

lemma obs_child (hi : i < s.size) (ht : t ∈ J) (n : ℕ) :
    s.obs (n+1) ((s.win hi).into t) =
      s.fee ((s.win hi).into t) + (s.child hi).obs n t := by
  have mem := (s.ref.fitted 0).mem (s.arc.mem ((s.win hi).mem ht))
  rw [obs, obs, Nat.add_comm, Drive.total_add, z_child, d_child,
    (s.ref.drop 1).total_shift mem (reset_lattice i),
    Drive.total_succ, Drive.total_zero, zero_add]
  rfl

lemma read_zero (b : Book) :
    ∃ K, ∀ (s : State b) (t : ℝ), t ∈ J → |s.read 0 t - s.score| ≤ K := by
  refine ⟨4 * b.C, fun s t ht => ?_⟩
  rw [read, obs_zero, add_zero]
  exact s.osc ht leftJ

lemma read_succ (i : ℕ) (hi : i < s.size) (n : ℕ) (t : ℝ) (ht : t ∈ J) :
    s.read (n+1) (s.step.into i t) = (s.step.child i).read n t := by
  rw [s.step_child hi, read, read, past_child, add_assoc, ← s.obs_child hi ht]
  rfl

/-! Repeated marker digits force a gap.

Starting from any two states of the same phase, we can force a gap on
every term *after* the initial one. -/

lemma high : 100 < s.size := by price! only [s.shape.many]

lemma high_marker (ht : t ∈ J) : (s.child s.high).arc.z t ∈ marker 150 := by
  simpa only [Nat.cast_ofNat, show (100:ℝ)+50 = 150 by price only] using s.marker_child s.high ht

lemma gap (r : State b) (same : s.d = r.d)
    (mt : s.arc.z t ∈ marker 150) (mu : r.arc.z u ∈ marker 50) :
    1/2 ≤ s.fee t - r.fee u := by
  rw [fee, fee, same]
  exact (r.ref.turn 0).gap _ mu _ mt

lemma obs_one (t : ℝ) : s.obs 1 t = s.fee t := by
  rw [obs, Drive.total_succ, Drive.total_zero, zero_add]
  rfl

lemma force_tail (r : State b) (same : s.d = r.d) (n : ℕ) :
    ∃ t ∈ J, ∃ u ∈ J, s.fee t - r.fee u + (1/2:ℝ) * n ≤ s.obs (n+1) t - r.obs (n+1) u := by
  induction n generalizing s r with
  | zero =>
    exact ⟨0, leftJ, 0, leftJ, by rw [obs_one, obs_one]; price only⟩
  | succ n ih =>
    have next : (s.child s.high).d = (r.child r.low).d := by rw [d_child, d_child, same]
    obtain ⟨t,ht,u,hu,bound⟩ := ih _ _ next
    have fee := gap _ _ next (s.high_marker ht) (r.low_marker hu)
    refine ⟨_, (s.win s.high).mem ht, _, (r.win r.low).mem hu, ?_⟩
    rw [s.obs_child _ ht, r.obs_child _ hu]
    price only [fee, bound]

lemma force (b : Book) :
    ∃ K : ℝ, ∀ (s : State b) (n : ℕ),
      ∃ t ∈ J, ∃ u ∈ J, (1/2:ℝ)*n - K ≤ s.read n t - s.read n u := by
  refine ⟨1/2 + 6*b.C, fun s n => ?_⟩
  cases n with
  | zero => exact ⟨0,leftJ,0,leftJ, by price only [b.ref.one]⟩
  | succ n =>
    obtain ⟨t,ht,u,hu,h⟩ := s.force_tail s rfl n
    refine ⟨t,ht,u,hu, ?_⟩
    rw [read, read]
    price only [h, s.fee_bound ht, s.fee_bound hu, s.osc ht hu]

end State

/-! ## Synchronization.

Pair points of equal labels. We'll later start synchronization with a
vertical lane condition, ensuring paired points lie on the same stable
fiber. Here we maintain synchronization by using the same digits;
we get exponentially close arcs with the same next digit set.

We need more: exponentially close **digit probabilities** (parameter
fractions) and score increments. To get these we maintain synchronization
bounds for triples. In each arc take a left, middle and right point, paired
across the two arcs by label. We compare:

* the parameter fraction of middle in [left,right];
* the accumulated score difference from left to middle.

Let L be the sum across the two arcs of horizontal widths from left to
right, and R = 0.9^age. The requirement is that **if L ≥ R²**, both
comparisons have error ≤ const R √L. It is automatic at the transition
scale L ≈ R²: use short-scale regularity (distortion estimate), and
paired-point proximity of order R⁴! Hence also at age zero. To maintain it
on larger scales, just use the requirement on the parent triple. Indeed
L of the parent is comparable but much smaller, and the parameter fraction
is unaffected by affine reparametrization.

Finally the digit cuts correspond to triples at the scale L ≈ 1.
-/

namespace State

variable {b : Book} {n i : ℕ} {s s' : State b} {t t' : ℝ}

def rate (n : ℕ) : ℝ := (9/10)^n

lemma speed (n : ℕ) : rate n ∈ Ioc 0 1 :=
  ⟨pow_pos (by price only) n, pow_le_one₀ (by price only) (by price only)⟩

lemma slower (n : ℕ) : rate (n+1) = rate n * (9/10) := pow_succ _ _

/-! ### Proximity of paired points -/

structure Pair (s s' : State b) (t t' : ℝ) : Prop where
  left : t ∈ J
  right : t' ∈ J
  eq : s.label t = s'.label t'

lemma Pair.up {hi : i < s.size} {hi' : i < s'.size}
    (p : Pair (s.child hi) (s'.child hi') t t') :
    Pair s s' ((s.win hi).into t) ((s'.win hi').into t') := by
  refine ⟨(s.win hi).mem p.left, (s'.win hi').mem p.right, ?_⟩
  have h := p.eq
  rw [s.label_child hi p.left, s'.label_child hi' p.right] at h
  price only [h, beta_pos]

structure Aligned (n : ℕ) (s s' : State b) : Prop where
  same : s.d = s'.d
  shape : s.shape = s'.shape
  near {t t' : ℝ} (p : Pair s s' t t') (k : ℕ) :
    dist (s.d.orbit k (s.arc.z t)) (s'.d.orbit k (s'.arc.z t')) ≤
      10 * rate n ^ 4 * (1/2)^k

namespace Aligned
variable (h : Aligned n s s')
include h

lemma size : s.size = s'.size := congrArg Shape.size h.shape

lemma valid (hi : i < s.size) : i < s'.size := h.size ▸ hi

lemma close (p : Pair s s' t t') :
    dist (s.arc.z t) (s'.arc.z t') ≤ 10 * rate n ^ 4 := by
  simpa only [Drive.orbit_zero, pow_zero, mul_one] using h.near p 0

lemma x (p : Pair s s' t t') :
    |s.arc.x t - s'.arc.x t'| ≤ 10 * rate n ^ 4 := by
  unfold Arc.x
  vprice only [h.close p]

lemma fee (p : Pair s s' t t') :
    |s.fee t - s'.fee t'| ≤ b.C * (10 * rate n ^ 4) := by
  rw [State.fee, State.fee, ← h.same]
  exact ((s.ref.turn 0).cost_lip _ (s.arc.mem p.left) _ (s'.arc.mem p.right)).trans
    (mul_le_mul_of_nonneg_left (h.close p) (zero_le_one.trans b.ref.one))

omit h in
lemma orbit (s : State b) (hi : i < s.size) (ht : t ∈ J) (k : ℕ) :
    (s.child hi).d.orbit k ((s.child hi).arc.z t) =
      s.d.orbit (1+k) (s.arc.z ((s.win hi).into t)) + moved k (resetBy i) := by
  rw [d_child, z_child, Drive.orbit_add]
  exact (s.ref.drop 1).orbit_shift
    ((s.ref.fitted 0).mem (s.arc.mem ((s.win hi).mem ht))) (reset_lattice _) k

lemma child (hi : i < s.size) :
    Aligned (n+1) (s.child hi) (s'.child (h.valid hi)) where
  same := by rw [d_child, d_child, h.same]
  shape := by rw [shape_child, shape_child, h.shape]
  near p k := by
    rw [orbit _ _ p.left, orbit _ _ p.right, dist_add_right]
    refine (h.near p.up (1+k)).trans ?_
    rw [slower, pow_add, pow_one]
    price only [pow_nonneg (by price only : (0:ℝ) ≤ 1/2) k]

end Aligned

/-! ### Triples and synchronization -/

variable {w w' : Window}

/-- Relevant triple in two arcs. Fractions `t`, `t'` are the observation
of interest. -/
structure Triple (s s' : State b) (w w' : Window) (t t' : ℝ) : Prop where
  left : Pair s s' w.a w'.a
  right : Pair s s' w.b w'.b
  valid : t ∈ J
  valid' : t' ∈ J
  mid : Pair s s' (w.into t) (w'.into t')

def chord (s : State b) (w : Window) := s.arc.x w.b - s.arc.x w.a

def change (s : State b) (w : Window) (t : ℝ) := s.past (w.into t) - s.past w.a

def error (s s' : State b) (w w' : Window) (t t' : ℝ) :=
  |t - t'| + |s.change w t - s'.change w' t'|

def tolerance (b : Book) (n : ℕ) (L : ℝ) :=
  10000 * b.C * (rate n * Real.sqrt L)

/-- Synchronization at a given age. -/
structure Sync (n : ℕ) (s s' : State b) : Prop extends Aligned n s s' where
  bound {w w' : Window} {t t' : ℝ} : Triple s s' w w' t t' → rate n ^ 2 ≤ s.chord w + s'.chord w' →
    error s s' w w' t t' ≤ tolerance b n (s.chord w + s'.chord w')

lemma chord_pos (s : State b) (w : Window) : 0 < s.chord w :=
  sub_pos.mpr (s.arc.strict w.left w.right w.lt)

lemma change_le (s : State b) (w : Window) (ht : t ∈ J) :
    |s.change w t| ≤ b.C * s.chord w := by
  have middle := w.middle ht
  unfold change chord
  price only [s.lips (w.mem ht) w.left, b.ref.one,
    s.arc.strict.monotoneOn w.left (w.mem ht) middle.1,
    s.arc.strict.monotoneOn (w.mem ht) w.right middle.2]

/-! ### Automatic control at the transition scale

Multiplying a parameter fraction by its chord gives the left-to-middle
displacement with error quadratic in chord length. Comparing across
the two arcs therefore costs O(L² + R⁴). -/

lemma quadratic (h : Aligned n s s') (p : Triple s s' w w' t t') :
    |t * s.chord w - t' * s'.chord w'| ≤
      b.C * s.chord w ^ 2 + b.C * s'.chord w' ^ 2 + 20 * rate n ^ 4 := by
  unfold chord
  price only [s.regular.distortion w p.valid, s'.regular.distortion w' p.valid',
    h.x p.left, h.x p.mid]

lemma fraction_bound {C R x y L : ℝ} (c : 1 ≤ C) (px : 0 < x) (py : 0 < y)
    (l : L = x+y) (ht : t ∈ J) (ht' : t' ∈ J) (low : R^2 ≤ L)
    (near : |x-y| ≤ 20 * R^4)
    (quad : |t*x - t'*y| ≤ C*x^2 + C*y^2 + 20 * R^4) :
    |t-t'| ≤ 90 * C * L := by
  have near' : |x-y| ≤ 20 * C * L^2 := by price only [low, near, c]
  have quad' : |t*x - t'*y| ≤ 21 * C * L^2 := by price only [low, quad, c, px, py, l]
  have pos : 0 < L := l.symm ▸ add_pos px py
  price only [l, pos, ht, ht', near', quad']

lemma fractions (h : Aligned n s s') (p : Triple s s' w w' t t')
    (lower : rate n ^ 2 ≤ s.chord w + s'.chord w') :
    |t - t'| ≤ 90 * b.C * (s.chord w + s'.chord w') := by
  have near : |s.chord w - s'.chord w'| ≤ 20 * rate n ^ 4 := by
    unfold chord
    price only [h.x p.left, h.x p.right]
  exact fraction_bound b.ref.one (s.chord_pos w) (s'.chord_pos w') rfl p.valid p.valid'
    lower near (quadratic h p)

lemma small_le (b : Book) {L : ℝ} (pos : 0 < L) (upper : L ≤ 2000 * rate n ^ 2) :
    100 * b.C * L ≤ tolerance b n L := by
  unfold tolerance
  have root : Real.sqrt L ≤ 100 * rate n :=
    Real.sqrt_le_iff.mpr (by price only [upper, (speed n).1])
  price only [root, Real.sq_sqrt pos.le, Real.sqrt_nonneg L, b.ref.one]

lemma Aligned.small (h : Aligned n s s') (p : Triple s s' w w' t t')
    (lower : rate n ^ 2 ≤ s.chord w + s'.chord w')
    (upper : s.chord w + s'.chord w' ≤ 2000 * rate n ^ 2) :
    error s s' w w' t t' ≤ tolerance b n (s.chord w + s'.chord w') := by
  have pos := add_pos (s.chord_pos w) (s'.chord_pos w')
  apply le_trans _ (small_le b pos upper)
  unfold error
  price only [fractions h p lower, s.change_le w p.valid, s'.change_le w' p.valid', pos, b.ref.one]

lemma Aligned.start (h : Aligned 0 s s') : Sync 0 s s' := by
  refine ⟨h, fun {w w' _ _} p lower => h.small p lower ?_⟩
  rw [rate, pow_zero]
  unfold chord
  price only [s.box w.left, s.box w.right, s'.box w'.left, s'.box w'.right]

/-! ### Maintaining synchronization -/

lemma Triple.up {hi : i < s.size} {hi' : i < s'.size}
    (p : Triple (s.child hi) (s'.child hi') w w' t t') :
    Triple s s' ((s.win hi).nest w) ((s'.win hi').nest w') t t' := by
  refine ⟨p.left.up, p.right.up, p.valid, p.valid', ?_⟩
  rw [Window.nest_into, Window.nest_into]
  exact p.mid.up

lemma change_child (s : State b) (hi : i < s.size) (w : Window) (t : ℝ) :
    (s.child hi).change w t =
      s.change ((s.win hi).nest w) t +
      (s.fee ((s.win hi).into (w.into t)) - s.fee ((s.win hi).into w.a)) := by
  rw [change, past_child, past_child, change, Window.nest_into]
  exact add_sub_add_comm _ _ _ _

-- The only new error is from one step's costs. Paired points pay nearly
-- the same thing.

lemma error_child (h : Aligned n s s') {hi : i < s.size} {hi' : i < s'.size}
    (p : Triple (s.child hi) (s'.child hi') w w' t t') :
    error (s.child hi) (s'.child hi') w w' t t' ≤
      error s s' ((s.win hi).nest w) ((s'.win hi').nest w') t t' + 20 * b.C * rate n ^ 4 := by
  unfold error
  rw [change_child, change_child]
  price only [h.fee p.left.up, h.fee p.mid.up]

-- This error fits in the extra tolerance due to increasing the chord scale.

lemma tolerance_step (b : Book) {L M : ℝ}
    (lower : rate n ^ 2 ≤ L) (grow : 1000 * L ≤ M) :
    tolerance b n L + 20 * b.C * rate n ^ 4 ≤ tolerance b (n+1) M := by
  have l := (sq_nonneg _).trans lower
  have m : 0 ≤ M := by price only [grow, l]
  have small := (Real.le_sqrt (speed n).1.le l).mpr lower
  have big : 2 * Real.sqrt L ≤ Real.sqrt M :=
    (Real.le_sqrt (mul_nonneg zero_le_two (Real.sqrt_nonneg L)) m).mpr
      (by price only [Real.sq_sqrt l, l, grow])
  unfold tolerance
  rw [slower]
  price only [small, big, speed n, b.ref.one]

lemma chord_grows (s : State b) (hi : i < s.size) (w : Window) :
    (s.child hi).chord w ∈ Icc (1000 * s.chord ((s.win hi).nest w))
                                  (1003 * s.chord ((s.win hi).nest w)) :=
  s.grows hi w.left w.right w.lt

lemma Sync.step (h : Sync n s s') (hi : i < s.size) :
    Sync (n+1) (s.child hi) (s'.child (h.valid hi)) := by
  have hi' := h.valid hi
  have aligned := h.toAligned.child hi
  refine ⟨aligned, ?_⟩
  intro w w' t t' p lower
  have g := s.chord_grows hi w
  have g' := s'.chord_grows hi' w'
  rcases le_or_gt (rate n ^ 2)
      (s.chord ((s.win hi).nest w) + s'.chord ((s'.win hi').nest w')) with tested|short
  · exact (error_child h.toAligned p).trans
      ((add_le_add_left (h.bound p.up tested) _).trans
        (tolerance_step b tested (by price! only [g.1, g'.1])))
  · apply aligned.small p lower
    rw [slower]
    price! only [short, g.2, g'.2]

lemma Sync.branch (h : Sync n s s') (i : ℕ) (hi : i < s.size) :
    Sync (n+1) (s.step.child i) (s'.step.child i) := by
  rw [s.step_child hi, s'.step_child (h.valid hi)]
  exact h.step hi

/-! ### Errors at the macroscopic scale -/

lemma tolerance_max (b : Book) (n : ℕ) {L : ℝ} (le : L ≤ 4) :
    tolerance b n L ≤ 20000 * b.C * rate n := by
  have sq : Real.sqrt L ≤ 2 := Real.sqrt_le_iff.mpr (by price only [le])
  unfold tolerance
  price only [sq, b.ref.one, speed n]

lemma Sync.full (h : Sync n s s') (p : Pair s s' t t') :
    |t - t'| + |(s.past t - s.past 0) - (s'.past t' - s'.past 0)| ≤
      20000 * b.C * rate n := by
  have lo := s.lo.trans s'.lo.symm
  have hi := s.hi.trans ((congrArg Shape.span h.shape).trans s'.hi.symm)
  have triple : Triple s s' Window.full Window.full t t' := by
    refine ⟨⟨leftJ,leftJ,lo⟩, ⟨rightJ,rightJ,hi⟩, p.left, p.right, ?_⟩
    rwa [Window.full_into, Window.full_into]
  have range : s.chord Window.full + s'.chord Window.full ∈ Icc (rate n ^ 2) 4 := by
    dsimp only [chord, Window.full]
    price only [s.length, s'.length, speed n]
  have bound := (h.bound triple range.1).trans (tolerance_max b n range.2)
  rw [error, change, change, Window.full_into, Window.full_into] at bound
  exact bound

lemma Sync.cut (h : Sync n s s') (i : ℕ) : Pair s s' (s.cut i) (s'.cut i) := by
  refine ⟨s.cut_mem _, s'.cut_mem _, ?_⟩
  rw [s.label_cut, s'.label_cut, h.shape]

lemma fade (b : Book) :
    ∃ C θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ n (s s' : State b), Sync n s s' →
      ∀ i < s.size,
      |s.step.width i - s'.step.width i| ≤ C * θ ^ n ∧
      |((s.step.child i).score - s.score) - ((s'.step.child i).score - s'.score)| ≤ C * θ ^ n := by
  refine ⟨40000 * b.C, 9/10, by price only, by price only, ?_⟩
  intro n s s' h i hi
  have full := h.full (h.cut i)
  rw [← rate]
  constructor
  · rw [step_width, step_width]
    price only [full, h.full (h.cut (i+1))]
  · rw [s.child_score hi, s'.child_score (h.valid hi), score, score]
    price only [full, h.fee (h.cut i), speed n, b.ref.one]

end State

/-! ## Local reduction to states.

For any regular arc, around any interior parameter its total-cost
observation is captured by a state, up to bounded errors. Indeed we can
run the arc forward and shift it so the label at the marked parameter
is interior to the standard interval and the whole standard interval
is covered.
-/

namespace Book

/-- The observation is captured by a state near parameter `u`:
up to bounded errors on some subarc containing `u`. -/
def Covered (b : Book) (u : ℝ) (obs : ℕ → ℝ → ℝ) : Prop :=
  ∃ (s : State b) (w : Window), u ∈ Ioo w.a w.b ∧
    ∃ K : ℝ, ∀ n, ∀ t ∈ J, |obs n (w.into t) - s.read n t| ≤ K

variable {b : Book} {u : ℝ}

lemma transfer {f g : ℕ → ℝ → ℝ} (c : Covered b u f) (B : ℝ)
    (h : ∀ n, ∀ t ∈ J, |g n t - f n t| ≤ B) :
    Covered b u g := by
  obtain ⟨s,w,hu,K,hK⟩ := c
  refine ⟨s,w,hu,K+B, fun n t ht => ?_⟩
  price only [h n _ (w.mem ht), hK n t ht]

variable (b) (p : ℕ) {c : Arc b.τ}

local notation "d" => b.m.drop p

def costs (b : Book) (p : ℕ) (c : Arc b.τ) (n : ℕ) (t : ℝ) :=
  (b.m.drop p).total n (c.z t)

-- If one position is centrally located, the whole standard interval
-- satisfies the state's vertical bound.

lemma band (hu : u ∈ J) (mid : c.code d u ∈ Ioo (0:ℝ) 1)
    (vert : |(c.z u).2| ≤ 1500)
    {t : ℝ} (ht : t ∈ J) (inside : c.code d t ∈ J) :
    |(c.z t).2| ≤ 2000 := by
  have fits := (b.ref.drop p).fitted
  have small : dist (c.z t) (c.z u) ≤ 2 := by
    rw [c.dist_eq ht hu]
    price only [mid, inside, c.code_near fits ht, c.code_near fits hu, b.τ.small]
  vprice only [vert, small]

lemma standard (rc : c.Regular b.C) (hu : u ∈ J)
    (mid : c.code d u ∈ Ioo (0:ℝ) 1) (vert : |(c.z u).2| ≤ 1500)
    (lo : c.code d 0 ≤ 0) (hi : 1 ≤ c.code d 1) :
    Covered b u (costs b p c) := by
  have fits := (b.ref.drop p).fitted
  have mono := c.code_strict fits
  obtain ⟨l,hl,left⟩ := c.code_ivt fits ⟨lo,zero_le_one.trans hi⟩
  obtain ⟨r,hr,right⟩ := c.code_ivt fits ⟨lo.trans zero_le_one,hi⟩
  have before := (mono.lt_iff_lt hl hu).mp (left.trans_lt mid.1)
  have after := (mono.lt_iff_lt hu hr).mp (mid.2.trans_eq right.symm)
  let w : Window := ⟨l,r,hl,hr,before.trans after⟩
  let s : State b := {
    phase := p
    shape := .long
    arc := c.part w
    past := fun _ => 0
    regular := rc.part w
    lo := (congrArg (c.code d) w.zero).trans left
    hi := (congrArg (c.code d) w.one).trans right
    band ht := band b p hu mid vert (w.mem ht)
      ⟨left.ge.trans (mono.monotoneOn hl (w.mem ht) (w.middle ht).1),
       (mono.monotoneOn (w.mem ht) hr (w.middle ht).2).trans right.le⟩
    lips _ _ := by price only [b.ref.one]
  }
  refine ⟨s,w,⟨before,after⟩,0, fun n t _ => ?_⟩
  change |s.obs n t - (0 + s.obs n t)| ≤ 0
  price only

-- Recenter labels and vertical coordinates simultaneously.

lemma adjust (x y : ℝ) :
    ∃ q : Pt, Lattice q ∧ x + q.1 ∈ Ioo (0:ℝ) 1 ∧ |y + q.2| ≤ 1500 := by
  -- First shift by copies of the second generator to control x-y;
  -- then by (1,1) to place x.
  have pos : 0 < (beta-r)/2 := by price only [beta_bounds, r_lt]
  obtain ⟨n,hn⟩ := (existsUnique_add_zsmul_mem_Ico pos (x-y) 0).exists
  obtain ⟨m,hm⟩ := (existsUnique_add_zsmul_mem_Ico zero_lt_one
    (x + n * ((beta-1)/2)) 0).exists
  rw [zsmul_eq_mul] at hn hm
  rcases hm.1.eq_or_lt with seam|good
  · -- Cross an exact seam by the near-half lattice shift.
    refine ⟨_, ⟨m-500,n+1,rfl⟩, ?_⟩
    rw [shift_apply]
    dsimp only
    price only [seam, hn, beta_bounds, r_pos, r_lt]
  · refine ⟨_, ⟨m,n,rfl⟩, ?_⟩
    rw [shift_apply]
    dsimp only
    price only [good, hm, hn, beta_bounds, r_pos]

lemma wide (rc : c.Regular b.C) (hu : u ∈ J)
    (width :
      1 ≤ c.code d u - c.code d 0 ∧
      1 ≤ c.code d 1 - c.code d u) :
    Covered b u (costs b p c) := by
  have ref := b.ref.drop p
  obtain ⟨q,hq,mid,vert⟩ := adjust (c.code d u) (c.z u).2
  have eq {t : ℝ} (ht : t ∈ J) :
      (c.translate hq).code d t = c.code d t + q.1 := by
    change H _ (_ + q) - origin = H _ _ - origin + _
    rw [ref.H_shift (c.mem ht) hq]
    price only
  have main := standard b p (rc.translate hq) hu
    (by rwa [eq hu]) vert
    (by price only [eq leftJ, mid, width])
    (by price only [eq rightJ, mid, width])
  refine transfer main 0 (fun n t ht => ?_)
  change |(b.m.drop p).total n (c.z t) - (b.m.drop p).total n (c.z t + q)| ≤ 0
  rw [ref.total_shift (c.mem ht) hq]
  price only

-- A finite time shift costs a bounded error.

lemma delay (k n : ℕ) {t : ℝ} (ht : t ∈ J) :
    |costs b p c n t - costs b (p+k) (c.run (b.ref.drop p).fitted k) n t| ≤ 2*b.C*k := by
  rw [costs, costs, Arc.run_z, drop_add]
  have ref := b.ref.drop p
  have eq := (d).total_add k n (c.z t)
  rw [Nat.add_comm, Drive.total_add] at eq
  price only [eq, ref.total_bound (c.mem ht) k,
    (ref.drop n).total_bound (ref.fitted.mem n (c.mem ht)) k]

lemma cover (rc : c.Regular b.C) (hu : u ∈ Ioo (0:ℝ) 1) :
    Covered b u (costs b p c) := by
  have ref := b.ref.drop p
  have uj := Ioo_subset_Icc_self hu
  have mono := c.label_strict ref.fitted
  -- After enough steps the arc has one unit of label margin
  -- on each side of the marked parameter.
  obtain ⟨k,big⟩ := pow_unbounded_of_one_lt
    (max (1 / (c.label d u - c.label d 0)) (1 / (c.label d 1 - c.label d u))) beta_gt
  refine transfer (wide b (p+k) (rc.run ref k) uj ?_) _ (fun n _ ht => delay b p k n ht)
  unfold Arc.code
  rw [drop_add, c.run_label ref.fitted k uj, c.run_label ref.fitted k leftJ,
      c.run_label ref.fitted k rightJ]
  price! only [big, mono leftJ uj hu.1, mono uj rightJ hu.2]

lemma inhabited (b : Book) : Nonempty (State b) := by
  -- Use any regular arc.
  have rc := Arc.line_regular (τ := b.τ) b.ref.one 0 1 (-50) zero_lt_one
    (fun _ ht => b.τ.marker₁ ⟨by dsimp only; price only [ht], by dsimp only; price only⟩)
  obtain ⟨s, _⟩ := cover b 0 rc (show (1/2:ℝ) ∈ Ioo (0:ℝ) 1 by price only)
  exact ⟨s⟩

end Book

/-! ## Two-step specification

Given a target two-step route, choose the first digit in the partner
so its child has matching shape and height placed in a safe lane.
Then take the same second digit.
-/

/-- Find a partner digit with the same outcome shape and prescribed
vertical displacement (up to lane tolerance). -/
lemma Shape.partner {τ : Trap}
    {i : ℕ} {a : Shape} (hi : i < a.size) (b : Shape)
    (f : ℝ → Pt) (cont : ContinuousOn f J)
    (mono : MonotoneOn (fun t => (f t).1) J)
    (narrow : ∀ t ∈ J, ∀ u ∈ J, |(f t).1 - (f u).1| ≤ 1/100)
    (maps : MapsTo f J (marker (i+50)))
    (inside : ∀ t ∈ J, τ.Inside (f t)) :
    ∃ i' < b.size, a.next i = b.next i' ∧
      ∃ l ∈ Icc (-17:ℝ) 0, ∃ r ∈ Icc (0:ℝ) 17,
        (i:ℝ) - i' ∈ Icc (l+8) (r-8) ∧ Lane τ.S τ.δ f l r := by
  have ok : (i:ℝ) ∈ Icc (0:ℝ) 1001 := by price only [a.many, hi]
  have same (i' : ℕ) (h : i+1 = a.size ↔ i'+1 = b.size) : a.next i = b.next i' := by
    simp only [Shape.next, h]
  rcases τ.lanes _ ⟨τ.pos.le, τ.small⟩ _ ok f cont mono narrow maps inside
    with lane | ⟨mid, lane|lane⟩
  · by_cases last : i+1 = a.size
    · refine ⟨b.size-1, ?_, same _ (iff_of_true last ?_), -17, ?_, 17, ?_, ?_, lane⟩
      all_goals price only [last, a.many, b.many]
    · refine ⟨i-1, ?_, same _ (iff_of_false ?_ ?_), -17, ?_, 17, ?_, ?_, lane⟩
      all_goals price only [last, hi, a.many, b.many]
  · refine ⟨i-9, ?_, same _ (iff_of_false ?_ ?_), 0, ?_, 17, ?_, ?_, lane⟩
    all_goals price only [mid, a.many, b.many]
  · refine ⟨i+9, ?_, same _ (iff_of_false ?_ ?_), -17, ?_, 0, ?_, ?_, lane⟩
    all_goals price only [mid, a.many, b.many]

namespace State

variable {b : Book} (s s' : State b) {i j : ℕ}

/-- The portion sent to a given child. -/
def strip (hi : i < s.size) := s.arc.part (s.win hi)

lemma narrow (hi : i < s.size) (t : ℝ) (ht : t ∈ J) (u : ℝ) (hu : u ∈ J) :
    |(s.strip hi).x t - (s.strip hi).x u| ≤ 1/100 := by
  have g := s.grows hi leftJ rightJ zero_lt_one
  change _ ∈ Icc (1000 * ((s.strip hi).x 1 - (s.strip hi).x 0)) _ at g
  have mono := (s.strip hi).strict.monotoneOn
  price! only [(s.child hi).length, g.1,
    mono leftJ ht ht.1, mono ht rightJ ht.2, mono leftJ hu hu.1, mono hu rightJ hu.2]

lemma inside_child (hi : i < s.size) {t : ℝ} (ht : t ∈ J) :
    b.τ.Inside ((s.child hi).arc.z t) := by
  have inside := (s.ref.fitted 0).maps _ (s.arc.mem ((s.win hi).mem ht))
  rw [s.z_child hi]
  intro p hp
  rw [Metric.mem_closedBall, ← dist_sub_right _ _ (resetBy i), add_sub_cancel_right] at hp
  simpa only [sub_add_cancel] using b.τ.translate (inside hp) (reset_lattice i)

lemma align (hd : s.d = s'.d) (shape : s.shape = s'.shape)
    (hj : j < s.size) (hj' : j < s'.size)
    {l r : ℝ} (hl : l ∈ Icc (-17) 0) (hr : r ∈ Icc 0 17)
    (lane : Lane b.τ.S b.τ.δ (s.strip hj).z l r)
    (offset : ∀ t ∈ J, ∀ t' ∈ J, (s'.arc.z t').2 - (s.arc.z t).2 ∈ Icc l r) :
    Aligned 0 (s.child hj) (s'.child hj') where
  same := by rw [d_child, d_child, hd]
  shape := by rw [shape_child, shape_child, shape]
  near {t t'} p k := by
    have eq := p.up.eq
    rw [label, label, Arc.code, Arc.code, sub_left_inj, ← hd] at eq
    have dy := offset _ p.up.left _ p.up.right

    rw [Aligned.orbit _ _ p.left, Aligned.orbit _ _ p.right, dist_add_right, ← hd]
    refine (s.ref.fitted.lane_decay (s.arc.mem p.up.left) (s'.arc.mem p.up.right)
      eq (lane t p.left) ⟨hl.2,hr.1⟩ dy (1+k)).trans ?_
    rw [rate, pow_add, pow_one, pow_zero, one_pow, mul_one]
    price only [hl, hr, dy, pow_nonneg (by price only : (0:ℝ) ≤ 1/2) k]

lemma imitate (h : s.phase % b.period = s'.phase % b.period) :
    ∀ i < s.size, ∀ j < (s.step.child i).size,
      ∃ i' < s'.size, ∃ j' < (s'.step.child i').size,
        Sync 0 ((s.step.child i).step.child j) ((s'.step.child i').step.child j') := by
  intro i hi
  rw [s.step_child hi]
  intro j hj
  -- Look just at the strip in the first child taking digit j.
  let strip := (s.child hi).strip hj
  obtain ⟨i',hi',shape,l,hl,r,hr,shift,lane⟩ :=
    Shape.partner hi s'.shape strip.z strip.continuous strip.strict.monotoneOn
      ((s.child hi).narrow hj)
      (fun _ ht => s.marker_child hi (((s.child hi).win hj).mem ht))
      (fun _ ht => s.inside_child hi (((s.child hi).win hj).mem ht))
  change (s.child hi).shape = (s'.child hi').shape at shape
  have hj' : j < (s'.child hi').size := by
    rw [size, ← shape]
    exact hj

  refine ⟨i',hi',?_⟩
  rw [s'.step_child hi']
  refine ⟨j,hj',?_⟩
  rw [step_child _ hj, step_child _ hj']
  exact (align _ _ (by rw [d_child, d_child, s.same_drive s' h])
    shape hj hj' hl hr lane (fun _ ht _ ht' => by
      price only [shift, (s.marker_child hi ht).2, (s'.marker_child hi' ht').2])).start

end State

/-! ## Assembly: plane dynamics gives a machine.
-/

public theorem shadow : Shadow :=
  fun _ _ h _ hz _ hw => Fitted.shadow h hz hw

def machine (b : Book) : Machine where
  state := State b
  inhabited := b.inhabited
  step := State.step
  score := State.score
  read := State.read
  period := b.period
  period_pos := b.period_pos
  phase := State.phase
  phase_step := State.phase_step
  sync := State.Sync
  imitate := State.imitate
  size_eq h := h.size
  sync_child := State.Sync.branch
  widths := State.widths b
  score_step := State.score_step b
  fade := State.fade b
  read_zero := State.read_zero b
  read_succ := State.read_succ
  force := State.force b

lemma localChart (b : Book) (d : Drive Pt) (p : ℕ)
    (h : Close b.τ d b.m p) (z : Pt) (hz : b.τ.Inside z) :
    ∃ s : State b, Chart d z s.read := by
  obtain ⟨error, summable, turn⟩ := h
  have ref := b.ref.drop p
  have cp : Coupled b.τ d (b.m.drop p) error := ⟨ref.fitted, summable, turn⟩
  obtain ⟨arc, reg, u, hu, chart⟩ := cp.route ref hz
  obtain ⟨s, w, hw, K, bound⟩ := b.cover p reg hu
  exact ⟨s, (chart w hw).transfer K bound⟩

public theorem dynamics : Dynamics := by
  rintro τ m ⟨C,hC,turn⟩ ⟨k,pos,per⟩
  let b : Book := ⟨τ,m,C,k,pos,per,hC,turn⟩
  exact ⟨machine b, localChart b⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat.Plane
