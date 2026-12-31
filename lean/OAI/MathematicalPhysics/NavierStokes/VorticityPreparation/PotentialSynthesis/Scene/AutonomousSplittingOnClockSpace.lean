module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.PotentialSynthesis.Scene.Play
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Split.Sharp

/-! # Autonomous splitting on clock-space

Interface for three scheduling tasks in one: sum, bracket and final
target. Uniform estimates for that task and selection of splitting
parameters.
-/

open OAI.Analysis.Calculus.JointSpatial OAI.Analysis.IncompressibleFlow.VolumePreserving
open OAI.Analysis.ODE.CompleteFlow OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.PotentialSynthesis.Scene

open Analysis.AsymptoticField Set Split
open scoped ContDiff FastVector

/-! ## Clock skew-products for time-dependent splittings -/

/-- Clock × space. -/
abbrev Stage := ℝ × R3
abbrev Op := Stage → Stage

def slice (g : Op) (θ : ℝ) : VF := fun x => (g (θ, x)).2

/-- Admissible maps in splitting words. -/
structure Skew (K : Set R3) (b : ℝ) (g : Op) : Prop where
  smooth : ContDiff ℝ ∞ g
  shift (p) : (g p).1 = p.1 + b
  support (θ) : ∀ x ∉ K, slice g θ x = x
  det (θ x) : (fderiv ℝ (slice g θ) x).det = 1

variable {K : Set R3}

namespace Skew

variable {f g : Op} {a b : ℝ}

theorem pair (h : Skew K a f) (θ x) :
    f (θ, x) = (θ + a, slice f θ x) :=
  Prod.ext (h.shift _) rfl

theorem slice_comp (h : Skew K a f) (g : Op) (θ) :
    slice (g ∘ f) θ = slice g (θ + a) ∘ slice f θ := by
  funext x
  rw [slice, Function.comp_apply, h.pair]
  rfl

theorem slice_inverse (h : Skew K a f) (hinv : Function.LeftInverse g f) (θ) :
    Function.LeftInverse (slice g (θ + a)) (slice f θ) := by
  intro x
  change (g (θ + a, slice f θ x)).2 = x
  rw [← h.pair, hinv _]

theorem diff (h : Skew K a f) (θ) : Differentiable ℝ (slice f θ) :=
  (h.smooth.comp (contDiff_const.prodMk contDiff_id)).snd.differentiable (by simp)

theorem id : Skew K 0 id where
  smooth := contDiff_id
  shift p := (add_zero _).symm
  support _ _ _ := rfl
  det _ x := by
    change (fderiv ℝ _root_.id x).det = 1
    rw [fderiv_id]
    exact LinearMap.det_id

theorem trans (h : Skew K a f) (k : Skew K b g) : Skew K (a + b) (g ∘ f) where
  smooth := k.smooth.comp h.smooth
  shift p := by rw [Function.comp_apply, k.shift, h.shift, add_assoc]
  support θ x hx := by
    rw [h.slice_comp, Function.comp_apply, h.support _ x hx, k.support _ x hx]
  det θ x := by
    rw [h.slice_comp, det_fderiv_comp (k.diff _ _) (h.diff _ x), k.det, h.det, mul_one]

end Skew

/-- Autonomous fields with constant clock speed and solenoidal spatial part. -/
structure Drift (K : Set R3) (c : ℝ) (X : Op) : Prop where
  smooth : ContDiff ℝ ∞ X
  speed (p) : (X p).1 = c
  regular (θ) : Regular K (slice X θ)

/-- Letters stationary along the clock (in applications either clock
speed or spatial component is zero). -/
structure Letter (K : Set R3) (c : ℝ) (X : Op) : Prop extends Drift K c X where
  stationary (θ t) : slice X (θ + t * c) = slice X θ

namespace Drift

variable {c : ℝ} {X : Op}

private theorem move (h : Drift K c X) (θ : ℝ) :
    ∃ F : Motion, F 0 = id ∧ F.velocity = (fun t => slice X (θ + t * c)) ∧ F.SupportedIn K :=
  Motion.exists_velocity_supported
    (h.smooth.comp ((contDiff_const.add (contDiff_fst.mul contDiff_const)).prodMk contDiff_snd)).snd
    (fun _ => congrFun (h.regular _).div)
    (h.regular θ).compact (fun _ => (h.regular _).support)

private theorem lift (h : Drift K c X) {θ : ℝ} {F : Motion}
    (hv : F.velocity = (fun t => slice X (θ + t * c))) (x : R3) :
    IsIntegralCurveOn (fun t => (θ + t * c, F t x)) (fun _ => X) univ := by
  intro t _
  have hc : HasDerivAt (fun t => θ + t * c) c t :=
    (((hasDerivAt_id t).mul_const c).const_add θ).congr_deriv (one_mul _)
  apply HasDerivAt.hasDerivWithinAt
  refine (hc.prodMk (F.hasDerivAt t x)).congr_deriv ?_
  rw [hv]
  exact Prod.ext (h.speed _).symm rfl

theorem vc (h : Drift K c X) : CompleteFlow X := by
  apply CompleteVelocity.of_exists (by simp) le_rfl ordConnected_univ
    (cxOn_of_contDiff (h.smooth.comp contDiff_snd))
  intro s _ p
  obtain ⟨F, _, hv, _⟩ := h.move (p.1 - s * c)
  exact ⟨_, h.lift hv (F.symm s p.2), Prod.ext (sub_add_cancel ..) (F.apply_symm_apply ..)⟩

theorem action (h : Drift K c X) {θ : ℝ} {F : Motion}
    (h0 : F 0 = id) (hv : F.velocity = (fun t => slice X (θ + t * c))) (t x) :
    act X t (θ, x) = (θ + t * c, F t x) :=
  h.vc.flow_eq' (mem_univ 0) (mem_univ t) (h.lift hv x) (by simp [h0])

theorem skew (h : Drift K c X) (t) : Skew K (t * c) (act X t) := by
  choose F h0 hv hs using h.move
  have he θ := h.action (h0 θ) (hv θ)
  have e (θ) : slice (act X t) θ = F θ t :=
    funext fun x => congrArg Prod.snd (he θ t x)
  exact
    { smooth := (path_act h.vc).smooth.comp (contDiff_const.prodMk contDiff_id)
      shift := fun ⟨θ, x⟩ => congrArg Prod.fst (he θ t x)
      support := fun θ => by rw [e]; exact hs θ t
      det := fun θ => by rw [e]; exact (F θ).det _ }

end Drift

theorem Letter.action {c : ℝ} {X : Op} (h : Letter K c X) (θ a : ℝ) :
    ∃ F, Auto K (a • slice X θ) F ∧ ∀ t, F t = slice (act X (a * t)) θ := by
  obtain ⟨F, h0, hv, hs⟩ := h.toDrift.move θ
  refine ⟨F.reparam (fun t => a * t) (contDiff_const.mul contDiff_id),
    ⟨?_, ?_, hs.reparam _ _⟩, ?_⟩
  · change F (a * 0) = id
    rwa [mul_zero]
  · intro t
    funext x
    rw [Motion.velocity_reparam, hv]
    simp [h.stationary]
  · exact fun t => funext fun x =>
      congrArg Prod.snd (h.toDrift.action h0 hv (a * t) x).symm

section Word

variable {ι : Type} {X : ι → Op} {c : ι → ℝ} (h : ∀ i, Drift K (c i) (X i))
include h

theorem skew_run (w : Word ι) (z : ℝ) :
    Skew K (z * clock c w) (run X w z) := by
  induction w with
  | nil => rw [run_nil, clock_nil, mul_zero]; exact .id
  | cons a w ih =>
    rw [run_cons, clock_cons, mul_add, ← mul_assoc, mul_comm z a.2]
    exact ((h _).skew _).trans ih

theorem residual_finish (Z : Op) (l : ℕ) (w : Word ι) (z : ℝ) :
    residual X Z l w z ∘ run X w z = act Z (z ^ l) :=
  funext fun p => congrArg (act Z (z ^ l)) (run_left (fun i => (h i).vc) w z p)

/-- For a splitting word with correct clock, the residual path gives a
motion on any clock slice. -/
theorem residual_motion {d : ℝ} {Z : Op} (g : Drift K d Z)
    {l : ℕ} (hl : 0 < l) {w : Word ι} (hc : ∀ z, z * clock c w = z ^ l * d)
    (θ a : ℝ) :
    ∃ F : Motion, F 0 = id ∧ F.SupportedIn K ∧
      (∀ t, F t = slice (residual X Z l w (a * t)) θ) ∧
      (∀ t, F.symm t = slice (residualInv X Z l w (a * t)) θ) := by
  let R := residual X Z l w
  let I := residualInv X Z l w
  have s (z) : Skew K 0 (R z) := by
    have hh := (skew_run h (rev w) z).trans (g.skew (z ^ l))
    rw [clock_rev, mul_neg, hc, neg_add_cancel] at hh
    exact hh
  have s' (z) : Skew K 0 (I z) := by
    have hh := (g.skew (-(z ^ l))).trans (skew_run h w z)
    rw [neg_mul, hc, neg_add_cancel] at hh
    exact hh
  have hx i := (h i).vc
  have left (z) : Function.LeftInverse (I z) (R z) :=
    (g.vc.left _).comp (run_right hx w z)
  have right (z) : Function.LeftInverse (R z) (I z) :=
    (run_left hx w z).comp (g.vc.right _)
  obtain ⟨pr, pi⟩ := path_pair hx g.vc hl w
  have map : ContDiff ℝ ∞ (fun p : ℝ × R3 => (a * p.1, θ, p.2)) :=
    (contDiff_const.mul contDiff_fst).prodMk (contDiff_const.prodMk contDiff_snd)
  let F : Motion := {
    toFun t := slice (R (a * t)) θ
    invFun t := slice (I (a * t)) θ
    left_inv t x := by simpa only [add_zero] using (s _).slice_inverse (left (a * t)) θ x
    right_inv t x := by simpa only [add_zero] using (s' _).slice_inverse (right (a * t)) θ x
    smooth := (pr.smooth.comp map).snd
    smooth_inv := (pi.smooth.comp map).snd
    det t := (s _).det _
  }
  refine ⟨F, ?_, fun _ => (s _).support _, fun _ => rfl, fun _ => rfl⟩
  change slice (residual X Z l w (a * 0)) θ = id
  rw [mul_zero, pr.start]
  rfl

end Word

/-! ## Requests for the splitting mechanism

One interface handling
* sums and brackets, for the reachability engine;
* the time-dependent motion itself, with clock speed one.

Given `Job.OK`, a permitted application of sums or brackets of accessible
letters (with clock), we ask to play the composite motion. For clarity
this is phrased without any quantitative splitting parameters; they
will be chosen when actually playing the job.
-/

structure Job (s : Scene) where
  α : ℕ → Type
  finite : ∀ i, Fintype (α i)
  populated : ∀ i, Nonempty (α i)
  /-- Operation requested. -/
  σ : ∀ i, Spec (α i)
  /-- Letter fields. -/
  X : ∀ i, s.J i → α i → Op
  /-- Composite field. -/
  Z : ∀ i, s.J i → Op
  /-- Clock speeds. -/
  c : ∀ i, α i → ℝ
  d : RepresentativeSequence ℝ
  /-- Trajectory, spatial part at clock zero. -/
  F : s.Paths

attribute [instance] Job.finite Job.populated

/-- Stage maps in batch. -/
abbrev Ops (s : Scene) := ∀ i, s.J i → Op

/-- Graded spatial bounds for clock fields. -/
def Graded (s : Scene) (X : s.Ops) : Prop :=
  ∀ (j : s.Keys) (p : RepresentativeSequence Stage), JGood
    (s.l.weight (fun i => (p i).2)) (fun i => X i (j i)) p

namespace Job

variable {s : Scene} (T : s.Job)

abbrev Labels := ∀ i, T.α i

structure Rules (i : ℕ) : Prop where
  applies (j) : (T.σ i).Applies (T.X i j) (T.Z i j)
  times :
    ((T.σ i).degree = 1 ∧ ∑ l, T.c i l = T.d i) ∨ ((∀ l, T.c i l = 0) ∧ T.d i = 0)
  letter (j l) : Letter (s.support i) (T.c i l) (T.X i j l)
  drift (j) : Drift (s.support i) (T.d i) (T.Z i j)
  init (j) : T.F i j 0 = id
  velocity (j t) : (T.F i j).velocity t = slice (T.Z i j) (t * T.d i)

/-- Admissible splitting job.
In `reachable`, one clock value at a time; importantly common across keys.
`base`: spatial control of desired trajectory slices in both directions. -/
structure OK : Prop where
  rules : Ev i, T.Rules i
  card : Cheap s.l.H (fun i => (Fintype.card (T.α i) : ℝ))
  graded (l : T.Labels) : s.Graded (fun i j => T.X i j (l i))
  gradedZ : s.Graded T.Z
  reachable (l : T.Labels) (θ : RepresentativeSequence ℝ) :
    s.Reach (fun i j => slice (T.X i j (l i)) (θ i))
  base (t : RepresentativeSequence ℝ) :
    (Ev i, t i ∈ Icc (0 : ℝ) 1) → s.BaseMap (fun i j => T.F i j (t i))

variable {T} {i : ℕ}

theorem Rules.action (h : T.Rules i) (j t x) :
    act (T.Z i j) t (0, x) = (t * T.d i, T.F i j t x) := by
  simpa only [zero_add] using (h.drift j).action (θ := 0) (h.init j)
    (funext fun _ => by rw [zero_add, h.velocity]) t x

theorem Rules.advance (h : T.Rules i) (j t u x) :
    slice (act (T.Z i j) (u - t)) (t * T.d i) (T.F i j t x) =
      T.F i j u x := by
  rw [slice, ← h.action, ← Function.comp_apply (f := act (T.Z i j) _),
    act_add (h.drift j).vc, sub_add_cancel, h.action]

theorem Rules.clock_eq (h : T.Rules i) {P A w} (hw : Program (T.σ i) P A w) (z) :
    z * clock (T.c i) w = z ^ (T.σ i).degree * T.d i := by
  rcases h.times with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [hw.clock_eq h₁, h₁, h₂, pow_one]
  · suffices g : ∀ u : Word (T.α i), clock (T.c i) u = 0 by rw [g, h₂, mul_zero, mul_zero]
    intro u
    induction u with
    | nil => exact clock_nil _
    | cons a u ih => rw [clock_cons, h₁, ih, mul_zero, add_zero]

end Job

/-! ## Preparing to play a job: choose splitting parameters and a word -/

variable {s : Scene}

def width (s : Scene) (i n : ℕ) (p : Stage) : ℝ := s.l.mass i p.2 ^ n

theorem snd_near {p q : Stage} {b} (h : dist p q ≤ b) : dist p.2 q.2 ≤ b :=
  le_trans (le_max_right ..) h

/-- For every sufficiently late Scene (see `threshold`), splitting can achieve this accuracy,
which pays for the silent correction. -/
def Late (s : Scene) : Prop :=
  Ev i, ∀ P : ℝ, s.l.H i ≤ P → GoodParam P (P⁻¹ ^ (2 * s.l.p i * 2))

theorem threshold :
    ∃ B : ℕ → ℝ, ∀ s : Scene, (Ev i, B (s.l.p i) ≤ s.l.K i) → Late s := by
  choose B hB using fun p => Filter.eventually_atTop.1 (eventually_goodParam (2 * p * 2))
  refine ⟨B, fun s hs => hs.mono (fun i hi P hP => ?_)⟩
  obtain ⟨h₁, h₂, h₃, _⟩ := s.l.order i
  exact hB _ P (hi.trans (h₁.trans (h₂.trans (h₃.trans hP))))

namespace Job

variable (T : s.Job)

/-- Uniform inputs to splitting, on each unit ball using just the weight at the center. -/
structure Inputs (i n : ℕ) : Prop where
  field (j p l) : Input (s.width i n p) p (T.X i j l)
  goal (j p) : Input (s.width i n p) p (T.Z i j)

variable {T}

/-- One uniform exponent on the weights suffices. -/
theorem OK.inputs (ok : T.OK) : ∃ n, Ev i, T.Inputs i n := by
  let ball := {z : Stage × Stage // dist z.2 z.1 ≤ 1}
  have : Nonempty ball := ⟨⟨(0, 0), (dist_self _).trans_le zero_le_one⟩⟩
  let G i (z : s.J i × T.α i × ball) (n : ℕ) :=
    JB (s.width i n z.2.2.val.1) (T.X i z.1 z.2.1) z.2.2.val.2 ∧
    JB (s.width i n z.2.2.val.1) (T.Z i z.1) z.2.2.val.2
  have hm : ∀ i z, Monotone (G i z) :=
    fun i _ _ _ e h =>
      ⟨h.1.mono_pow (s.l.mass_one i _) e, h.2.mono_pow (s.l.mass_one i _) e⟩
  suffices h : ∃ n, Ev i, ∀ z, G i z n by
    obtain ⟨n, hn⟩ := h
    refine ⟨n, ?_⟩
    filter_upwards [hn, ok.rules] with i hi r
    exact ⟨fun j p l => ⟨(r.letter j l).vc, fun q e => (hi (j, l, ⟨(p, q), e⟩)).1⟩,
      fun j p => ⟨(r.drift j).vc, fun q e => (hi (j, Classical.ofNonempty, ⟨(p, q), e⟩)).2⟩⟩
  apply uniform_exists G hm
  intro z
  let p i := (z i).2.2.val.1
  let q i := (z i).2.2.val.2
  have hw : Cheap (s.l.weight (fun i => (p i).2)) (s.l.weight (fun i => (q i).2)) := by
    apply s.l.weight_trans
    refine (Cheap.const (1 : ℝ)).of_norm_le (holds_of_all fun i => ?_)
    rw [← dist_eq_norm]
    exact snd_near (z i).2.2.property
  exact ((ok.graded (fun i => (z i).2.1) (fun i => (z i).1) q).weaken hw).pair
    ((ok.gradedZ _ q).weaken hw)

variable (T)

structure Budget (i n : ℕ) (P : ℝ) (q : ℕ) (w : Word (T.α i)) : Prop
    extends T.Rules i, T.Inputs i n where
  window (p) : Window P (s.width i n p)
  program : Program (T.σ i) P (P⁻¹ ^ (2 * s.l.p i * 2)) w
  large : s.l.H i ≤ P
  posQ : 0 < q
  duration : (P⁻¹ ^ 64) ^ (T.σ i).degree = (q : ℝ)⁻¹

/-- Data for playing a job.

* n is the uniform exponent on weights in the jet bounds;
* P is an overall cost parameter, also absorbing the corresponding widths;
* q is the step count;
* w is the splitting word, before residual.

Step size 1/q, splitting word parameter P⁻⁶⁴ (square root of step
size in bracket jobs).
-/
structure Plan where
  n : ℕ
  P : RepresentativeSequence ℝ
  q : RepresentativeSequence ℕ
  w : ∀ i, Word (T.α i)
  ok : T.OK
  cheap : Cheap s.l.H P
  count : Cheap s.l.H (fun i => (q i : ℝ))
  budget : Ev i, T.Budget i n (P i) (q i) (w i)

variable {T}

theorem OK.plan (ok : T.OK) (late : Late s) {δ} (hd : s.Tolerance δ) :
    ∃ u : T.Plan, Ev i, (u.P i)⁻¹ ≤ δ i := by
  obtain ⟨n, hn⟩ := ok.inputs
  let card i : ℝ := Fintype.card (T.α i)
  let z i := max (max (s.l.H i) (s.l.H i ^ n)) (max (δ i)⁻¹ (card i))
  let P i := (⌈z i⌉₊ : ℝ)
  let q i := ⌈z i⌉₊ ^ (64 * (T.σ i).degree)
  have hz i : 1 ≤ z i :=
    le_max_of_le_left (le_max_of_le_left (s.l.H.one i))
  have pos i : 0 < z i := one_pos.trans_le (hz i)
  have low i : z i ≤ P i := Nat.le_ceil _
  have zm : Cheap s.l.H z := (s.l.H.cheap.max (s.l.H.cheap_pow n)).max (hd.cheap.max ok.card)
  have cheap : Cheap s.l.H P :=
    (zm.add (Cheap.const (1 : ℝ))).of_le (holds_of_all fun i =>
      ⟨Nat.cast_nonneg _, (Nat.ceil_lt_add_one (pos i).le).le⟩)
  have count : Cheap s.l.H (fun i => (q i : ℝ)) := by
    refine (cheap.pow 128).of_le (holds_of_all fun i => ⟨Nat.cast_nonneg _, ?_⟩)
    rw [Nat.cast_pow]
    apply pow_le_pow_right₀ ((hz i).trans (low i))
    have := (T.σ i).cases_degree
    omega
  simp only [z, max_le_iff] at low
  have hex : Ev i, ∃ w, T.Budget i n (P i) (q i) w := by
    filter_upwards [hn, late, ok.rules] with i hn late rules
    obtain ⟨⟨hp, hw⟩, _, hc⟩ := low i
    obtain ⟨w, prog⟩ := late (P i) hp (T.σ i) hc
    refine ⟨w, rules, hn, ?_, prog, hp, pow_pos (Nat.ceil_pos.mpr (pos i)) _, ?_⟩
    · intro p
      have wt : s.l.mass i p.2 ≤ s.l.H i := min_le_of_left_le (s.l.order i).2.2.1
      have hone := s.l.mass_one i p.2
      exact ⟨prog.toLarge, one_le_pow₀ hone,
        (pow_le_pow_left₀ (zero_le_one.trans hone) wt _).trans hw⟩
    · rw [← pow_mul, inv_pow, Nat.cast_pow]
  obtain ⟨w, hw⟩ := holds_exists_dep.mp hex
  exact ⟨⟨n, P, q, w, ok, cheap, count, hw⟩, hd.pos.mono fun i hi =>
    (inv_anti₀ (inv_pos.mpr hi) (low i).2.1).trans (inv_inv _).le⟩

end Job

end VorticityPreparation.PotentialSynthesis.Scene

end

end OAI.MathematicalPhysics.NavierStokes
