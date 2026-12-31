module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CG.Padding
import OAI.MathematicalPhysics.NewtonianGravity.NC.CommonArith
import OAI.MathematicalPhysics.NewtonianGravity.Three.Cal.Model.Weight
import OAI.MathematicalPhysics.NewtonianGravity.Three.KnobTac
import OAI.MathematicalPhysics.NewtonianGravity.Three.SettingNC

/-!
# Compiling through a tower

Here we assemble the protected ticks and frames up through a digital
tower. We also account for degrees, sparsity, weights, counts and errors
against the common hierarchy of choices.

For compatibility with prediction proofs, rather than recursing to
compile a single tower here, we show how to maintain through a layer the
property of having a calibrated deck. Later we also require that we
predict the deck cheaply. That proof performs induction when compiling
a *family* of towers (varying late parameters).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CG
open Asymptotics Filter NC Cal Mech Mask
open scoped FastCore

variable {D : Dim} {k : Knobs}

/-! ## Computation parameters -/

/-- Weight exponent for same-emission discrepancies at layer j. -/
def discrepancy (j : ℕ) : ℝ := -0.0005 * j

/-- Accuracy for physical errors. -/
def aim (k : Knobs) : ℝ := -k.hi 11500

def order (k : Knobs) := k.ord 11600

def height (t d : ℕ) := d + t + 1

/-- Degree growth through j layers at BCH truncation order t. -/
def growth (t d : ℕ) : ℕ → ℕ
  | 0 => d
  | j + 1 =>
    let d' := growth t d j
    t * (height t d' * 3 + d')

def degree (k : Knobs) := growth (order k) (k.ord 12500)

def depth (k : Knobs) (j : ℕ) := height (order k) (degree k j)

def reachGrowth (a t x : ℕ) : ℕ → ℕ
  | 0 => x
  | j + 1 =>
    let r := reachGrowth a t x j
    r + t * (a + bridgeSpread a r)

/-- Below the top, width of sparse support terms is at most this times k.K. -/
def spread (D : Dim) (k : Knobs) :=
  reachGrowth (arity (Cmd D.d)) (order k) (k.ord 28300)

structure Fit (D : Dim) (k : Knobs) : Prop where
  gap : discrepancy (layers k) ≤ aim k
  room (j) : Room (depth k j) (order k) (degree k j) (aim k)
  deg : degree k (layers k + 1) ≤ k.ord 14000
  sparse : spread D k (layers k) ≤ k.ord 29000
  count : k.pad / 2 + k.lo 36000 < k.A * 0.00001
  tick : -k.tick ≤ k.A * aim k
  letter : k.A * (0.00001 + aim k) ≤ -k.letter

private theorem room : ∀ᶠ k in hierarchy, ∀ j, Room (depth k j) (order k) (degree k j) (aim k) := by
  have tail : ∀ᶠ k in hierarchy,
      -0.0007 * ((order k + 1 : ℕ) : ℝ) ≤ aim k ∧ light - 0.001 * order k ≤ aim k := by
    unfold aim order
    push_cast
    knobs
  filter_upwards [tail] with k h j
  refine ⟨neg_le_neg (k.one_le_hi _), h.1, fun d hd => le_trans ?_ h.2⟩
  refine sub_le_sub le_rfl (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ?_) (by norm_num))
  unfold depth height
  omega

theorem fit (D : Dim) : ∀ᶠ k in hierarchy, Fit D k := by
  have quant : ∀ᶠ k in hierarchy,
      discrepancy (layers k) ≤ aim k ∧
      k.pad / 2 + k.lo 36000 < k.A * 0.00001 ∧
      -k.tick ≤ k.A * aim k ∧ k.A * (0.00001 + aim k) ≤ -k.letter := by
    unfold discrepancy layers aim
    knobs
  have size : ∀ᶠ k in hierarchy,
      degree k (layers k + 1) ≤ k.ord 14000 ∧
      spread D k (layers k) ≤ k.ord 29000 := by knobs
  filter_upwards [room, quant, size] with k r q s
  exact ⟨q.1, r, s.1, s.2, q.2.1, q.2.2.1, q.2.2.2⟩

private theorem spread_mono (D : Dim) (k : Knobs) : Monotone (spread D k) := by
  refine monotone_nat_of_le_succ fun _ => Nat.le_add_right _ _

private theorem width_step (D : Dim) {j} (hj : j + 1 < layers k) :
    let a := deps (Cmd D.d) k (j + 1)
    order k * (a + bridgeSpread a (spread D k j * k.K)) ≤ spread D k (j + 1) * k.K := by
  rw [deps, ite_eq_left hj]
  intro a
  have hk : 0 < k.K := k.ord_pos _
  refine le_trans ?_ (Nat.mul_le_mul_right k.K (Nat.le_add_left _ _))
  rw [mul_assoc, add_mul]
  refine Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.le_mul_of_pos_right a hk) ?_)
  rw [bridgeSpread, bridgeSpread, mul_assoc _ (_ + 1) k.K,
    add_mul _ 1 k.K, one_mul]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add le_rfl hk)

/-- Data for compiling a single tower. -/
structure Rig (D : Dim) (k : Knobs) where
  ι : Type
  C : Ctx ι
  fit : Fit D k
  R : ι → Recurrent (Cmd D.d)
  c : ι → Controller (Cmd D.d)
  input : Input C k Cmd.hatch R
  output : Output C k Cmd.blank Cmd.hatch c
  M : Model D C.l
  accurate : M.Accurate C k
  b : Bottom D C.l (machine k C.n c)
  good : b.Good C k M
  width : ι → ℕ
  front : ι → Front
  tower : Tower C k symbols (machine k C.n c) (layers k)
    (topMachine D k.segments R width) front
  finale : ∀ᶠ i in C.l,
    ⌈k.mem * C.n i⌉₊ ≤ k.segments * width i ∧
    let j := (c i).journal
    (front i).len = j.len ∧
    (front i).encode (0, 0) = j.snap 0 ∧
    (front i).encode (0, (R i).fwd 0) = j.snap j.len

theorem short_rate {ι : Type} {l : Filter ι} {n w : ι → ℕ}
    (h : ∀ᶠ i in l, Mask.Short k (n i) (w i)) :
    RateBound l n (k.lo 36000) (fun i => (w i).size) :=
  (RateBound.ceil_mul (k.lo_pos _).le).mono
    (h.mono fun _ hi => Nat.cast_le.mp (le_trans hi (Nat.le_ceil _)))

private theorem big {ι : Type} {l : Filter ι} {x y : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) (h : x ≤ᶠ[l] y) : x =O[l] y := by
  refine isBigO_iff.mpr ⟨1, h.mono fun i hi => ?_⟩
  rw [one_mul, Real.norm_of_nonneg (hx i)]
  exact hi.trans (Real.le_norm_self _)

private theorem scale_mono {ι : Type} {l : Filter ι} {n : ι → ℕ} {a b : ℝ} (h : a ≤ b) :
    (fun i => scaleL (n i) ^ a) =O[l] (fun i => scaleL (n i) ^ b) :=
  big (fun _ => Real.rpow_nonneg (scaleL.pos _).le _)
    (Eventually.of_forall fun _ => Real.rpow_le_rpow_of_exponent_le (scaleL.one_le _) h)

namespace Rig
variable (r : Rig D k)

abbrev B := machine k r.C.n r.c
abbrev η := k.eta ∘ r.C.n
abbrev q := k.qPhys ∘ r.C.n
abbrev flank := k.flank ∘ r.C.n

theorem bounded : r.η =O[r.C.l] (1 : r.ι → ℝ) :=
  big (fun _ => (grain_pos ..).le) (Eventually.of_forall fun _ => grain_le_one ..)

def kit (j : ℕ) : Kit D r.C.l where
  M := r.M
  η := r.η
  bounded := r.bounded
  depth := depth k j
  trunc := order k
  dep_pos := Nat.zero_lt_succ _
  pos := k.ord_pos _

private theorem weight (p : ℝ) :
    r.M.w p = fun i => scaleL (r.C.n i) ^ (k.A * p) := by
  unfold Scale.w
  rw [r.accurate.X]
  exact funext fun _ => (Real.rpow_mul (scaleL.pos _).le _ _).symm

theorem ground : Ground r.M r.η r.q (aim k) r.b :=
  .of_good r.good r.bounded (by rw [r.weight]; exact scale_mono r.fit.tick)

theorem error {m} (h : Few r.M m) :
    bill m (r.M.w (aim k)) =O[r.C.l] (fun i => scaleL (r.C.n i) ^ (-k.letter)) := by
  refine (h.mul_w le_rfl).trans ?_
  rw [r.weight]
  exact scale_mono r.fit.letter

private theorem few {m : r.ι → ℕ}
    (h : RateBound r.C.l r.C.n (k.pad / 2 + k.lo 36000) (fun i => (m i).size)) :
    Few r.M m := by
  rw [Few, r.weight]
  exact big (fun _ => Nat.cast_nonneg _)
    ((h.eventually_lt_exp r.accurate.tends r.fit.count).mono fun _ hi => hi.le)

theorem few_short {m} (h : ∀ᶠ i in r.C.l, Mask.Short k (r.C.n i) (m i)) :
    Few r.M m :=
  r.few ((short_rate h).of_le (le_add_of_nonneg_left (by positivity)))

theorem few_flank : Few r.M r.flank :=
  r.few (k.rate_flank.of_le (le_add_of_nonneg_right (k.lo_pos _).le))

theorem few_flank_mul {m} (h : ∀ᶠ i in r.C.l, Mask.Short k (r.C.n i) (m i)) :
    Few r.M (r.flank * m) :=
  r.few (k.rate_flank.size_mul (short_rate h))

theorem runs_flank : Runs .nc r.C r.flank :=
  k.runs_flank (by nc) (by nc)

/-! ## Through the tower -/

/-- A partial tower on the same rig. This indirection makes it easy
to induct through stages in *families*. -/
structure Stage (j : ℕ) where
  P : Machine D k.segments r.ι
  f : r.ι → Front
  tower : Tower r.C k symbols r.B j P f

abbrev BaseOK := NodeOK r.C k 0 r.B (fun _ => .id)

def seed (h : r.BaseOK) : r.Stage 0 := ⟨_, _, .nil h⟩

structure Step (j : ℕ) where
  prev : r.Stage j
  Q : Machine D k.segments r.ι
  bridge : r.ι → Bridge
  easy : Bridge.Easy r.C bridge
  ok : ∀ᶠ i in r.C.l, (bridge i).OK symbols (prev.P i) (Q i)
    (privacy k) (deps (Cmd D.d) k (j + 1))
  short : ∀ᶠ i in r.C.l, Mask.Short k (r.C.n i) (bridge i).len
  node : NodeOK r.C k (j + 1) Q (fun i => (prev.f i).via (bridge i))

def top : r.Stage (layers k) := ⟨_, _, r.tower⟩

variable {r} {j : ℕ}

def Step.full (s : r.Step j) : r.Stage (j + 1) :=
  ⟨s.Q, _, .step s.prev.tower _ s.easy s.ok s.short s.node⟩

namespace Stage

theorem seed_surj (s : r.Stage 0) : ∃ h, s = r.seed h := by
  obtain ⟨_, _, t⟩ := s
  cases t with
  | nil h => exact ⟨h, rfl⟩

theorem full_surj (s : r.Stage (j + 1)) : ∃ a : r.Step j, s = a.full := by
  obtain ⟨_, _, t⟩ := s
  cases t with
  | step p b e o h n => exact ⟨⟨⟨_, _, p⟩, _, b, e, o, h, n⟩, rfl⟩

variable (s : r.Stage j)

theorem node : NodeOK r.C k j s.P s.f := by
  obtain ⟨_, _, t⟩ := s
  cases t with
  | nil h => exact h
  | step _ _ _ _ _ h => exact h

def m (i : r.ι) := (s.f i).len

def base (x : r.ι × State) := r.b.arrived (x.1, (s.f x.1).encode x.2)

abbrev ctx := callCtx r.C s.P

/-- A deck satisfying all non-prediction invariants. -/
structure Ready extends Deck r.C.l s.P where
  grade : Grade r.M s.m (degree k j) (discrepancy j) H
  sparse : j < layers k → Local s.P (spread D k j * k.K) H
  rides : Rides r.M r.η r.q r.b.cost (aim k) s.base s.m H F

end Stage

def init (r : Rig D k) (h : r.BaseOK) : (r.seed h).Ready where
  toDeck := bottom r.b
  grade := by
    rw [discrepancy, Nat.cast_zero, mul_zero]
    exact .unit r.good.tick r.good.mark r.good.deg
  sparse _ := r.good.sparse
  rides := r.ground.rides h.ok

namespace Step
variable (s : r.Step j) (d : s.prev.Ready)

def layer : Layer r.C.l s.prev.P s.Q where
  k := r.kit j
  b := s.bridge
  privacy := privacy k
  dep := deps (Cmd D.d) k (j + 1)
  ok := s.ok
  child := s.node.ok
  few := r.few_short s.short
  H := d.H

theorem len : ∀ᶠ i in r.C.l, s.full.m i = (s.layer d).len i * s.prev.m i :=
  (s.layer d).at_root.mono fun _ h => congrArg (· * _) h.len.symm

theorem privacy : Local s.prev.P (privacy k) d.H := by
  have h : j < layers k := s.node.le
  exact (d.sparse h).mono (Nat.mul_le_mul_right _ ((spread_mono _ _ h.le).trans r.fit.sparse))

theorem grade :
    Grade r.M s.full.m (degree k (j + 1)) (discrepancy (j + 1)) (s.layer d).output := by
  refine (s.layer d).advance d.grade (s.privacy d) (s.len d) (r.few_short s.node.short) ?_
  unfold discrepancy
  rw [Nat.cast_succ, mul_add, mul_one, add_sub_assoc]
  exact add_le_add le_rfl (by norm_num)

theorem sparse (hj : j + 1 < layers k) :
    Local s.Q (spread D k (j + 1) * k.K) (s.layer d).output :=
  (s.layer d).local_step (d.sparse s.node.le) (width_step D hj)

def next (B : BCH.Results) : s.full.Ready where
  toDeck := (s.layer d).deck d.F
  grade := s.grade d
  sparse := s.sparse d
  rides := (s.layer d).rides d.grade d.rides B (r.fit.room j) (s.len d)

end Step

/-! ## Producing the simulation -/

variable (r) (d : r.top.Ready)

theorem top_grade : Grade r.M r.top.m (degree k (layers k)) (aim k) d.H :=
  ⟨d.grade.pos, d.grade.few, d.grade.deg, d.grade.beat, fun e =>
    (d.grade.gap e).mono r.fit.gap⟩

def crown : Crown D k.segments r.C.l where
  k := r.kit (layers k)
  degree := degree k (layers k)
  p := aim k
  room := r.fit.room _
  q := r.q
  c := r.b.cost
  R := r.R
  width := r.width
  ok := (r.input.ok.and r.finale).mono fun _ h => h.1 _ h.2.1
  m := r.top.m
  base := r.top.base
  deck := d.toDeck
  grade := r.top_grade d
  rides := d.rides
  w := r.flank
  positive := Eventually.of_forall fun _ => pow_pos (by decide) _
  flank := r.few_flank
  count := r.few_flank_mul r.top.node.short

abbrev journal (i : r.ι) := (r.c i).journal

def cut : Cut (r.crown d) r.b where
  j := r.journal
  ground := r.ground
  ok := r.output.ok.mono fun _ h => h.journal
  len := r.finale.mono fun _ h => h.2.1.symm
  endPort := r.finale.mono fun i h => congrArg (fun x => r.b.arrived (i, x)) h.2.2.2
  startPort := r.finale.mono fun i h => congrArg (fun x => r.b.arrived (i, x)) h.2.2.1

def simulation : Simulation D r.C.l where
  letters := (r.crown d).letters
  word i x := (r.front i).encode (0, x)
  bend i x := d.F.val.rep (i, 0, x)
  enter := (r.cut d).enter
  leave := (r.cut d).leave

private theorem length : ∀ᶠ i in r.C.l,
    (r.crown d).letters.m i = k.frameLen (r.C.n i) * (r.journal i).len := by
  refine (r.cut d).len.mono fun i h => ?_
  change (r.journal i).len = (r.crown d).m i at h
  rw [h, Knobs.frameLen, add_mul, add_mul, one_mul]
  rfl

private theorem easy_length : Runs .nc r.C (r.crown d).letters.m := by
  have h : Runs .nc r.C (fun i => (r.journal i).len) := r.output.easy.journal.len
  refine Runs.congr ?_ ((r.length d).mono fun _ e => e.symm)
  nc

structure Predicts : Prop where
  letters (a v) : GPred r.C (k.lo 24500) (k.hi 24500) (((r.crown d).letters.H a).coeff v)
  enter : GPred r.C (k.lo 24500) (k.hi 24500) (r.cut d).enter.val.toG
  leave : GPred r.C (k.lo 24500) (k.hi 24500) (r.cut d).leave.val.toG

private theorem letters (h : r.Predicts d) : (r.crown d).letters.Good r.C k r.M where
  pos := (r.crown d).pos
  size := (r.crown d).few
  easy := r.easy_length d
  deg a := ((r.crown d).deg_letters a).mono r.fit.deg
  tick a := ((r.crown d).beat_letters a).tick
  mark := ((r.crown d).beat_letters .blank).mark rfl
  pred := h.letters

def Solved : Prop := ∃ s, Simulation.Good r.C k r.M r.R r.c r.b s

private theorem valid {j} {P : Machine D k.segments r.ι} {f}
    (tower : Tower r.C k symbols r.B j P f) :
    ∀ᶠ i in r.C.l, ∀ x, (P i).Valid x → (r.B i).Valid ((f i).encode x) := by
  induction tower with
  | nil => exact Eventually.of_forall fun _ _ => id
  | step _ _ _ ok _ _ ih =>
    filter_upwards [ok, ih] with _ h down x hx
    exact down _ (h.valid 0 (Nat.zero_le _) x hx)

theorem solved (B : BCH.Results) (h : r.Predicts d) : r.Solved := by
  have err := r.error (r.crown d).few
  refine ⟨r.simulation d, {
    letters := r.letters d h
    len := r.length d
    station := by
      intro x fits
      let v : Visit (r.crown d).P (.id r.C.l) := ⟨fun i => (0, x i),
        (fits.and r.finale).mono fun _ h => ⟨Nat.zero_lt_one, h.1.trans h.2.1⟩⟩
      refine ⟨?_, _, (r.crown d).headGauge v, LMap.Rep.reidx v.tend d.F.val.rep_ok⟩
      exact ((r.valid r.tower).and v.valid).mono fun _ h => h.1 _ h.2
    shadows := ?_
    enter := ⟨(r.cut d).gauge_enter, h.enter⟩
    leave := ⟨(r.cut d).gauge_leave, h.leave⟩
    ingress := ((r.cut d).ingress B).mono err
    egress := ((r.cut d).egress B).mono err }⟩
  intro κ u p t a x y run
  have step := (r.crown d).run ⟨p, t⟩ B a (x := x) (y := y)
    ((run.and (t.eventually r.finale)).mono fun _ e => ⟨e.1.1.trans e.2.1, e.1.2⟩)
  exact (Reach.shadows step).mono (err.comp_tendsto t)

end Rig
end OAI.MathematicalPhysics.NewtonianGravity.Three.CG
