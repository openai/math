module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CKb.Angle
public import OAI.MathematicalPhysics.NewtonianGravity.Three.PathSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Rates
public import OAI.MathematicalPhysics.NewtonianGravity.Analytic
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import OAI.MathematicalPhysics.NewtonianGravity.Growth.Tactic
import OAI.MathematicalPhysics.NewtonianGravity.Spinor.SpinorFrame
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import OAI.MathematicalPhysics.NewtonianGravity.AnalyticInverse
import OAI.MathematicalPhysics.NewtonianGravity.Estimate

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CKb

open Two Final Filter Asymptotics Terminal
open scoped Topology FastNormed FastBox FastBoxCLM FastCenter

@[expose] public section
open NC

variable {D : Dim}

/-- A linear isomorphism with both norms uniformly bounded. -/
structure Regular {ι E F : Type}
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F]
    (l : Filter ι) (m : ι → E →L[ℝ] F) : Prop where
  invertible : ∀ᶠ i in l, (m i).IsInvertible
  bound : m =O[l] (1 : ι → ℝ)
  bound_inv : (fun i => (m i).inverse) =O[l] (1 : ι → ℝ)

/-! ## Device and hypotheses -/

/-- All data and functions determining the terminals. -/
structure Device (D : Dim) extends Kit D where
  paths : Access D.d → Path D

/-- Work with a single access. -/
structure Bench (D : Dim) extends Device D where
  a : Access D.d

namespace Bench

variable (b : Bench D)

def path : Path D := b.paths b.a

structure Good : Prop where
  patch : b.t.PatchSpec b.a b.k
  depth : ∃ C : ℝ, ∀ᶠ n in atTop, b.t.τ n ∈
    Set.Icc (scaleL n ^ (-b.k.b)) (C * scaleL n ^ (-b.k.b))
  mag : ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop,
    b.mag n ∈ Set.Icc (B⁻¹ * scaleL n ^ (1.005 * b.k.A)) (B * scaleL n ^ (1.005 * b.k.A))
  tau_nc {ι : Type} (C : Ctx ι) : RunsR .nc C (fun i => b.t.τ (C.n i))
  mag_nc {ι : Type} (C : Ctx ι) : RunsR .nc C (fun i => b.mag (C.n i))
  place : CK.PlaceSpec b.k (fun out _ => b.t.band out) b.rule
  label : ∃ C : ℝ, ∀ᶠ n in atTop,
    b.t.Conditioned b.a n C (fun x => (b.t.read b.a n x).1)
  axis (i) (h : b.a.Axis b.t.plant i) : ∃ C : ℝ, ∀ᶠ n in atTop,
    b.t.Conditioned b.a n C (b.t.axisRead b.a n i)
  read : ∀ᶠ n in atTop, ∀ x ∈ b.t.patch b.a,
    ABound (scaleL n ^ (-0.001 * b.k.A)) (b.t.read b.a n) x
      (scaleL n ^ (0.001 * b.k.A))
  path : b.path.Spec b.toKit b.a

end Bench

/-- Inputs for one solve on a terminal, including centering hint (field `X`). -/
structure Trial (b : Bench D) where
  n : ℕ
  s : Setting D
  x : Terminal.Args D
  X : Rn D.d

variable {b : Bench D}

/-! ## Second inversion -/

namespace Trial

variable (t : Trial b)

/-- For bounded w, `port` probes a single δ-scale box in root coordinates. -/
def port (w : PC D.d) : Port D :=
  (t.x.1, t.x.2.1, w.1, t.X + b.delta t.n • w.2)

def want : D.Base := D.yaw t.x.2.2.2 t.x.2.1

def read (w) := b.path.read t.n t.s (t.port w)

/-- Normalized orbital and angular residuals. The use of a signal like sine for
the latter avoids needing lifts here (including for prediction). -/
def G (w : PC D.d) : HyperLabel D.d :=
  ((b.delta t.n)⁻¹ • ((t.read w).2.1 - t.x.2.2.1),
   signal t.want (t.read w).1 / b.tilt t.n)

def root : PC D.d := rootNear t.G 0

def answer : Terminal.Solution D :=
  let w := t.root
  (b.path.z b.toKit t.n t.s (t.port w), orient t.want (t.read w).1, (t.read w).2.2)

end Trial

namespace Device
variable (d : Device D)

/-- Arbitrary hint satisfying a buffered window condition, if possible. -/
def hint (a : Access D.d) (n : ℕ) (s : Setting D) (v : HyperLabel D.d) : Rn D.d :=
  let shell : Terminal D := ⟨d.t, d.rule, d.micro, d.ch, 0⟩
  Classical.epsilon (shell.Window d.k a n s 0.75 8 v)

/-- The terminals. -/
def result : Terminal D :=
  ⟨d.t, d.rule, d.micro, d.ch, fun a n s x =>
    Trial.answer (b := ⟨d, a⟩) ⟨n, s, x, d.hint a n s x.2.2⟩⟩

end Device

/-! ## Analysis with normalized perturbations -/

abbrev Variation (D : Dim) := Terminal.Args D × HyperLabel D.d
abbrev Test (D : Dim) := Variation D × PC D.d

namespace Trial
variable (t : Trial b)

abbrev Zone (K : D.Env) (r : ℝ) :=
  b.result.Zone b.S b.k b.a t.n t.s K 0.75 r t.x t.X

def vary (x : Terminal.Args D) : Trial b := { t with x }

def radius : ℝ := scaleL t.n ^ (-7.5 * b.k.A)
def error : ℝ := scaleL t.n ^ (-0.005 * b.k.A)

/-- The perturbation includes both small general variations and variations of just
the labels, in special units. -/
def probe (u : Variation D) : Trial b :=
  t.vary (t.x + t.radius • u.1 +
    (0, 0, b.delta t.n • u.2.1, b.tilt t.n * u.2.2))

def loc : Loc D.d := (b.t.plant.p, b.rule.full t.n t.s b.a.out, t.X)
def label := (b.t.read b.a t.n t.loc).1

end Trial

variable {ι : Type}

/-- Analysis will be along these test families, capturing uniformity. We also use
`[b.k.Strong]` throughout. -/
structure Along (K : D.Env) (l : Filter ι) (t : ι → Trial b) : Prop where
  good : b.Good
  env : Dim.Bounded b.S.idx K
  tendsto : Tendsto (fun i => (t i).n) l atTop
  zone : ∀ᶠ i in l, (t i).Zone K 8

abbrev MatrixRead (D : Dim) := PC D.d →L[ℝ] HyperLabel D.d

/-- Key estimates for the inversion. In the normalized units, both G and the full
label (relative to center and divided by δ) have linear approximations, uniformly
invertible w.r.t. w; and we have high accuracy of the base if G = 0. -/
structure Estimates (l : Filter ι) (t : ι → Trial b) (M N : ι → MatrixRead D) : Prop where
  regM : Regular l M
  regN : Regular l N
  eqn : AEst l 0 1 (fun i (p : Test D) =>
    ((t i).probe p.1).G p.2 - (N i p.2 - p.1.2)) (fun i => (t i).error)
  label : AEst l 0 1 (fun i (p : Test D) =>
    (b.delta (t i).n)⁻¹ • ((((t i).probe p.1).read p.2).2 - (t i).label) - M i p.2)
    (fun i => (t i).error)
  want : AEst l 0 1 (fun i (p : Test D) => ((t i).probe p.1).want) 1
  sharp : ∃ f : ι → Test D → D.Base,
    AEst l 0 1 f (fun i => scaleL (t i).n ^ (-1 + 20 * b.k.A)) ∧
    ∀ᶠ q in OAI.MathematicalPhysics.NewtonianGravity.near l (0 : ι → Test D) 1,
      let u := (t q.1).probe q.2.1
      u.G q.2.2 = 0 → orient u.want (u.read q.2.2).1 - u.want = f q.1 q.2
  compact : ∃ C : Set (D.Base × D.Base), IsCompact C ∧
    (∀ y ∈ C, y.1.2 ≠ 0 ∧ Spinor.dot y.1.2 y.2.2 ≠ 0) ∧
    ∀ᶠ q in OAI.MathematicalPhysics.NewtonianGravity.near l (0 : ι → Test D) 1,
      let u := (t q.1).probe q.2.1
      (u.want, (u.read q.2.2).1) ∈ C

/-! ## Basic tools -/

variable {l : Filter ι}

namespace Regular

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {C : ℝ}

theorem of_bound {m : ι → E →L[ℝ] F} (hd : Module.finrank ℝ E = Module.finrank ℝ F)
    (h : ∀ᶠ i in l, ∀ x, ‖m i x‖ ≤ C * ‖x‖ ∧ ‖x‖ ≤ C * ‖m i x‖) : Regular l m := by
  have hc := le_abs_self C
  have hinv := h.mono fun i hi =>
    inverse_bound_of_lower_bound hd (abs_nonneg C) (A := m i) fun x =>
      (hi x).2.trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
  exact {
    invertible := hinv.mono fun _ h => h.1
    bound := (isBigO_one_iff _).mpr ⟨_, h.mono fun i hi =>
      (m i).opNorm_le_bound (abs_nonneg C) fun x =>
        (hi x).1.trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))⟩
    bound_inv := (isBigO_one_iff _).mpr ⟨_, hinv.mono fun _ h => h.2⟩
  }

end Regular

theorem pos_one (l : Filter ι) : ∀ᶠ i in l, 0 < (1 : ι → ℝ) i :=
  .of_forall fun _ => zero_lt_one

theorem identity (l : Filter ι) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    AEst l 0 1 (fun _ (x : E) => x) 1 :=
  .id (pos_one l) (by growth)

@[simp] theorem Trial.probe_zero (t : Trial b) : t.probe 0 = t := by
  unfold Trial.probe
  exact congrArg t.vary (show t.x + _ + _ = t.x by vector)

namespace Along

variable {K : D.Env} {t : ι → Trial b} (h : Along K l t)

include h

theorem L : Tendsto (fun i => scaleL (t i).n) l atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp h.tendsto

theorem tau : Rates.Weight l (fun i => scaleL (t i).n) (fun i => b.t.τ (t i).n) (-b.k.b) := by
  obtain ⟨C, hC⟩ := h.good.depth
  have h₁ := (h.tendsto.eventually hC).mono fun _ e => e.1
  have h₂ := (h.tendsto.eventually hC).mono fun _ e => e.2
  constructor
  · growth [h.L, h₁]
  · growth [h.L, h₁, h₂]

theorem mag : Rates.Weight l (fun i => scaleL (t i).n)
    (fun i => b.mag (t i).n) (1.005 * b.k.A) := by
  obtain ⟨C, hpos, hC⟩ := h.good.mag
  have h₁ := (h.tendsto.eventually hC).mono fun _ e => e.1
  have h₂ := (h.tendsto.eventually hC).mono fun _ e => e.2
  constructor
  · growth [h.L, hpos, h₁]
  · growth [h.L, hpos, h₁, h₂]

theorem X_bound : (fun i => (t i).X) =O[l] (1 : ι → ℝ) := by
  have h₁ := h.zone.mono fun _ e => e.window.narrow
  growth [h₁]

theorem patch : ∀ᶠ i in l, (t i).loc ∈ interior (b.t.patch b.a) := by
  have hr := h.good.patch.pos
  have hp := h.good.place.close_full _ (half_pos hr)
  filter_upwards [h.tendsto.eventually hp, h.zone] with i pi z
  refine Metric.ball_subset_interior_closedBall ?_
  change dist _ _ < _
  have he := pi _ z.config.fits b.a.out
  rw [Prod.dist_eq, Prod.dist_eq]
  change max (dist b.t.plant.p b.t.plant.p)
    (max (dist (b.rule.full (t i).n (t i).s b.a.out) (b.t.band b.a.out))
      (dist (t i).X b.a.X)) < _
  rw [dist_self, dist_eq_norm_sub]
  have hn : dist (t i).X b.a.X ≤ 0.75 * b.t.rad b.a := z.window.narrow
  est [he, hn, hr]

theorem axis_read :
    ∃ C, ∀ᶠ i in l, b.t.Conditioned b.a (t i).n C
      (b.t.axisRead b.a (t i).n ((t i).s.head.axis b.a.out)) := by
  choose c hc using fun j : {i // b.a.Axis b.t.plant i} => h.good.axis _ j.2
  obtain ⟨C, hC⟩ := Finite.exists_le c
  refine ⟨C, ?_⟩
  filter_upwards [h.zone, h.tendsto.eventually (eventually_all.mpr hc)] with i z hi
  intro x hx hx' y hy hy'
  have p := hi ⟨_, z.axis⟩ x hx hx' y hy hy'
  exact ⟨p.1.trans (mul_le_mul_of_nonneg_right (hC _) dist_nonneg),
    p.2.trans (mul_le_mul_of_nonneg_right (hC _) dist_nonneg)⟩

-- We consistently include this assumption for `rates`, even on simple bounds
-- where the generated proof does not ultimately reference the instance.
set_option linter.unusedSectionVars false
variable [b.k.Strong]

theorem label_bound : (fun i => (t i).label) =O[l] (1 : ι → ℝ) := by
  obtain ⟨B, hB⟩ := h.good.patch.plaque
  obtain ⟨C, hC⟩ := h.good.patch.close
  have hp := h.patch.mono fun _ he => interior_subset he
  have h₁ := hp.mono fun _ he => (hB _ he).norm_le
  have h₂ := ((h.tendsto.eventually hC).and hp).mono fun _ p => (p.1 _ p.2).norm_le
  have ht : (fun i => b.t.τ (t i).n) =O[l] (1 : ι → ℝ) := by rates h.L [h.tau]
  unfold Trial.label
  growth [h₁, h₂, ht]

theorem delta_pos : ∀ᶠ i in l, 0 < b.delta (t i).n := by rates h.L [h.tau, h.mag]

theorem tilt_pos : ∀ᶠ i in l, 0 < b.tilt (t i).n := by rates h.L

theorem base_valid : ∀ᶠ i in l, Path.BaseValid b.toKit K (t i).n (t i).s
    ((t i).x.1, (t i).x.2.1) := by
  have hgap : ∀ᶠ i in l, 8 * scaleL (t i).n ^ (-6.99 * b.k.A) ≤
      scaleL (t i).n ^ (-6.5 * b.k.A) := by rates h.L
  filter_upwards [h.zone, hgap] with i z e
  exact ⟨z.config, z.near.mem, z.near.mass.trans e, z.near.spin.trans e⟩

theorem valid : ∀ᶠ i in l, ∀ w, ‖w‖ ≤ 1 →
    Path.Valid b.toKit b.a K (t i).n (t i).s ((t i).port w) := by
  have hr := h.good.patch.pos
  have hg : ∀ᶠ i in l, |b.delta (t i).n| ≤ 0.05 * b.t.rad b.a := by
    rates h.L [h.tau, h.mag, hr]
  filter_upwards [h.zone, h.base_valid, hg] with i z v g w hw
  rw [Prod.norm_def, max_le_iff] at hw
  refine ⟨v, hw.1, ?_⟩
  have hn : dist (t i).X b.a.X ≤ 0.75 * b.t.rad b.a := z.window.narrow
  change dist ((t i).X + b.delta (t i).n • w.2) _ ≤ _
  refine (dist_triangle _ (t i).X _).trans ?_
  rw [dist_self_add_left, norm_smul, Real.norm_eq_abs]
  est [hn, g, hw.2]

theorem valid0 : ∀ᶠ i in l, Path.Valid b.toKit b.a K (t i).n (t i).s
    (((t i).probe 0).port 0) :=
  h.valid.mono fun _ hi => by rw [Trial.probe_zero]; exact hi 0 (norm_zero.trans_le zero_le_one)

theorem port_mov :
    AMov l 0 1 (fun i (p : Test D) => Dim.baseData (((t i).probe p.1).port p.2))
      (fun i => scaleL (t i).n ^ (-6.5 * b.k.A)) := by
  have he := ((AEst.const (pos_one l) (isBigO_refl (fun i => (t i).radius) _)).smul
    (identity l (Test D)).fst.fst).mov
  have hm := he.fst.prodMk he.snd.fst
  -- add constants matching probe
  refine ((AMov.const (pos_one l) (fun i => ((t i).x.1, (t i).x.2.1))).add hm).add
    (AMov.const (pos_one l) (fun _ => (0, 0))) |>.mono ?_
  rates h.L

theorem narrow_mov :
    AMov l 0 1 (fun i (p : Test D) => (((t i).probe p.1).port p.2).2.2.2)
      (fun i => scaleL (t i).n ^ (-0.5 * b.k.A)) :=
  ((AMov.const (pos_one l) (fun i => (t i).X)).add
    ((AEst.const (pos_one l) (isBigO_refl (fun i => b.delta (t i).n) _)).smul
      (identity l (Test D)).snd.snd).mov).mono (by rates h.L [h.tau, h.mag])

end Along

end

variable {D : Dim} {b : Bench D} {ι : Type} {l : Filter ι}

namespace Normalized

/-! ## Linear responses and uniform conditioning

Use normalized directional derivatives: the input `step` changes root
coordinates by `δ • w`, so after dividing by δ the derivatives inherit the
isolated two-sided Lipschitz bounds.
-/

open ContinuousLinearMap

section
variable (t : Trial b)

def step : PC D.d →L[ℝ] Loc D.d :=
  ContinuousLinearMap.prod 0 (ContinuousLinearMap.prod (b.width t.n • fst ..) (b.delta t.n • snd ..))

lemma step_apply (w) :
    step t w = (0, b.width t.n • w.1, b.delta t.n • w.2) := rfl

def axis : PC D.d →L[ℝ] ℝ :=
  (proj (t.s.head.axis b.a.out)).comp (fst ..)

abbrev q := b.t.read b.a t.n

def M : MatrixRead D :=
  (b.delta t.n)⁻¹ • (fst ..).comp ((fderiv ℝ (q t) t.loc).comp (step t))

lemma M_apply (w) :
    M t w = (b.delta t.n)⁻¹ • (fderiv ℝ (q t) t.loc (step t w)).1 := rfl

def N : MatrixRead D :=
  ((fst ..).comp (M t)).prod (axis t)

variable (w : PC D.d) (r : ℝ)

def diff (F : Loc D.d → HyperLabel D.d) :=
  (b.delta t.n)⁻¹ • r⁻¹ • (F (t.loc + r • step t w) - F t.loc)

lemma units_diff :
    b.t.rootUnits t.n (t.loc + r • step t w).2 - b.t.rootUnits t.n t.loc.2 =
    r • b.delta t.n • w := by
  rw [TerminalSite.rootUnits, TerminalSite.rootUnits, step_apply, Kit.delta]
  vector

abbrev FM (z) := (q t z).1
abbrev FN := b.t.axisRead b.a t.n (t.s.head.axis b.a.out)

lemma lim_M (ha : DifferentiableAt ℝ (q t) t.loc) :
    Tendsto (fun r => diff t w r (FM t)) (𝓝[≠] 0) (𝓝 (M t w)) :=
  ((ha.hasFDerivAt.hasLineDerivAt (step t w)).tendsto_slope_zero.fst_nhds).const_smul (b.delta t.n)⁻¹

lemma lim_N (ha : DifferentiableAt ℝ (q t) t.loc) (hd : b.delta t.n ≠ 0) :
    Tendsto (fun r => diff t w r (FN t)) (𝓝[≠] 0) (𝓝 (N t w)) := by
  refine ((lim_M t w ha).fst_nhds.prodMk_nhds (tendsto_const_nhds (x := axis t w))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  refine Prod.ext rfl ?_
  have e := congrArg (fun z : PC D.d => z.1 (t.s.head.axis b.a.out)) (units_diff t w r)
  change ((FN t (t.loc + r • step t w)).2 - (FN t t.loc).2) =
    r • b.delta t.n • (axis t w) at e
  change axis t w = (b.delta t.n)⁻¹ • r⁻¹ •
    ((FN t (t.loc + r • step t w)).2 - (FN t t.loc).2)
  rw [e, inv_smul_smul₀ (show r ≠ 0 from hr), inv_smul_smul₀ hd]

private lemma scale {x y C : ℝ} {a : ℝ} (ha : 0 ≤ a) (h : x ≤ C * y ∧ y ≤ C * x) :
    a * x ≤ C * (a * y) ∧ a * y ≤ C * (a * x) := by
  rw [mul_left_comm C a y, mul_left_comm C a x]
  exact ⟨mul_le_mul_of_nonneg_left h.1 ha, mul_le_mul_of_nonneg_left h.2 ha⟩

lemma transfer {C : ℝ} {F m}
    (hx : t.loc ∈ interior (b.t.patch b.a)) (hd : b.delta t.n ≠ 0)
    (h : b.t.Conditioned b.a t.n C F)
    (hm : Tendsto (fun r => diff t w r F) (𝓝[≠] 0) (𝓝 m)) :
    ‖m‖ ≤ C * ‖w‖ ∧ ‖w‖ ≤ C * ‖m‖ := by
  have hu : Tendsto (fun r : ℝ => t.loc + r • step t w) (𝓝[≠] 0) (𝓝 t.loc) := by
    simpa only [zero_smul, add_zero] using!
      (tendsto_id'.mpr (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ) (a := 0))).smul_const
        (step t w) |>.const_add t.loc
  have hp : ∀ᶠ r in 𝓝[≠] (0 : ℝ), ‖diff t w r F‖ ≤ C * ‖w‖ ∧ ‖w‖ ≤ C * ‖diff t w r F‖ := by
    filter_upwards [self_mem_nhdsWithin, hu.eventually (mem_interior_iff_mem_nhds.mp hx)] with r hr hloc
    have hs : (t.loc + r • step t w).1 = b.t.plant.p := by
      rw [step_apply]
      change t.loc.1 + r • 0 = t.loc.1
      rw [smul_zero, add_zero]
    have he := h _ hloc hs _ (interior_subset hx) rfl
    dsimp only at he
    rw [dist_eq_norm_sub, dist_eq_norm_sub, units_diff] at he
    have h' := scale (norm_nonneg (b.delta t.n)⁻¹) (scale (norm_nonneg r⁻¹) he)
    rw [← norm_smul, ← norm_smul, ← norm_smul, ← norm_smul,
      inv_smul_smul₀ (show r ≠ 0 from hr), inv_smul_smul₀ hd] at h'
    exact h'
  exact ⟨le_of_tendsto hm.norm (hp.mono fun _ h => h.1),
    ge_of_tendsto (hm.norm.const_mul _) (hp.mono fun _ h => h.2)⟩

end

/-- Standard power, as a function of trial index. -/
def pw (t : ι → Trial b) (a : ℝ) (i : ι) := scaleL (t i).n ^ (a * b.k.A)

variable {K : D.Env} {t : ι → Trial b}

section

-- Strong knob assumption kept consistent through rate calculations.
set_option linter.unusedSectionVars false
variable [b.k.Strong] (h : Along K l t)
include h

lemma center :
    ∀ᶠ i in l, ABound (pw t (-0.001) i) (q (t i)) (t i).loc (pw t 0.001 i) := by
  filter_upwards [h.patch, h.tendsto.eventually h.good.read] with i hx hr
  exact hr _ (interior_subset hx)

lemma regular : Regular l (fun i => M (t i)) ∧ Regular l (fun i => N (t i)) := by
  have hp : ∀ᶠ i in l, 0 < pw t (-0.001) i := by rates h.L
  have ha := ((center h).and hp).mono fun _ p => (p.1.analyticAt p.2).differentiableAt
  constructor
  · obtain ⟨C, hc⟩ := h.good.label
    apply Regular.of_bound (C := C) (finrank_hyperLabel D.hd).symm
    filter_upwards [h.patch, h.delta_pos, h.tendsto.eventually hc, ha] with i hx hd hr ha w
    exact transfer (t i) w hx hd.ne' hr (lim_M _ w ha)
  · obtain ⟨C, hc⟩ := h.axis_read
    apply Regular.of_bound (C := C) (finrank_hyperLabel D.hd).symm
    filter_upwards [h.patch, h.delta_pos, hc, ha] with i hx hd hr ha w
    exact transfer (t i) w hx hd.ne' hr (lim_N _ w ha hd.ne')

end

/-! ## Analytic estimates in probe variables -/

-- Cache instance search on the common domain of all our estimates.
local instance (D : Dim) : FastBox (Test D) := inferInstance

abbrev Bd (l : Filter ι) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ι → Test D → F) (r : ι → ℝ) := AEst l 0 1 f r

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : ι → Test D → F} {r : ι → ℝ}

lemma scaleBd (hf : Bd l f r) (a : ι → ℝ) :
    Bd l (fun i p => a i • f i p) (fun i => a i * r i) :=
  (AEst.const hf.pos (isBigO_refl a _)).smul hf

end

section
variable (t : Trial b) (p : Test D)

def base := (t.probe p.1).x.2.1
def angle := (t.probe p.1).x.2.2.2
def want := D.yaw (angle t p) (base t p)
def port := (t.probe p.1).port p.2
def actual := (t.probe p.1).read p.2
def got := (actual t p).1
def nom := b.nominal b.a t.n t.s (port t p).2.2
def turn := t.s.turn b.k t.n b.a.out + b.tilt t.n * axis t p.2 + (nom t p).2
def forecast := D.yaw (turn t p) (base t p)

lemma nom_eq : nom t p = q t (t.loc + step t p.2) := by
  apply congrArg (q t)
  rw [step_apply]
  exact Prod.ext (add_zero _).symm rfl

end

def sharpRate (t : ι → Trial b) (i : ι) := scaleL (t i).n ^ (-1 + 20 * b.k.A)

-- Assume strong knobs consistently, even when rate comparison is trivial.
set_option linter.unusedSectionVars false
variable [b.k.Strong] (h : Along K l t)
include h

lemma errors :
    Bd l (fun i p => (actual (t i) p).2 - (nom (t i) p).1) (pw t (-5)) ∧
    Bd l (fun i p => got (t i) p - forecast (t i) p) (pw t (-0.988)) ∧
    Bd l (fun i p => D.slowData (got (t i) p) - D.slowData (base (t i) p)) (sharpRate t) :=
  (h.good.path.estimates h.env).read (p := fun i p => port (t i) p)
    h.tendsto h.valid0 h.port_mov (identity l (Test D)).snd.fst.mov h.narrow_mov

lemma nominal :
    Bd l (fun i p => nom (t i) p - q (t i) (t i).loc) (pw t (-1.8)) ∧
    Bd l (fun i p => nom (t i) p - q (t i) (t i).loc -
      fderiv ℝ (q (t i)) (t i).loc (step (t i) p.2)) (pw t (-3)) := by
  have hs : AMov l (fun i => (t i).loc) (pw t (-0.001)) (fun i => q (t i)) (pw t 0.001) := by
    refine (AEst.of_bound (by rates h.L) zero_lt_one (isBigO_refl _ _) ?_).mov
    simpa only [one_mul] using center h
  have hd : Bd l (fun i p => step (t i) p.2) (pw t (-1.9)) := by
    have w := (identity l (Test D)).snd
    refine (AEst.zero (pos_one l)).prodMk (AEst.prodMk ?_ ?_)
    · exact (scaleBd w.fst (fun i => b.width (t i).n)).mono (by rates h.L [h.mag])
    · exact (scaleBd w.snd (fun i => b.delta (t i).n)).mono (by rates h.L [h.tau, h.mag])
  have hb : AMov l 0 1 (fun i (_ : Test D) => (t i).loc) (pw t (-0.001)) :=
    .const (pos_one l) _
  have he : pw t (-1.9) =o[l] pw t (-0.001) := by rates h.L
  simp only [nom_eq]
  constructor
  · refine AEst.mono (AMov.comp_sub (w := pw t 0.001) ?_ hb (hd.congr ?_) he) ?_
    · exact hs
    · exact .of_forall fun _ => add_sub_cancel_left _ _
    · rates h.L
  · exact (hb.compose_remainder hd he hs).mono (by rates h.L)

lemma label :
    Bd l (fun i p =>
      (b.delta (t i).n)⁻¹ • ((actual (t i) p).2 - (t i).label) - M (t i) p.2)
      (pw t (-0.005)) := by
  have hz : Bd l (fun i p => (actual (t i) p).2 - (nom (t i) p).1) (pw t (-3)) :=
    (errors h).1.mono (by rates h.L)
  have ho : Bd l (fun i p => (nom (t i) p).1 - (t i).label -
      (fderiv ℝ (q (t i)) (t i).loc (step (t i) p.2)).1) (pw t (-3)) :=
    (nominal h).2.fst
  refine ((scaleBd (hz.add ho) (fun i => (b.delta (t i).n)⁻¹)).congr ?_).mono
    (by rates h.L [h.tau, h.mag])
  exact .of_forall fun _ => by rw [M_apply, ← add_sub_assoc, sub_add_sub_cancel, ← smul_sub]

omit h in
private lemma orbit_id {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {d : ℝ} (hd : d ≠ 0) (z g x y l p : F) :
    d⁻¹ • (z - (x + y + d • p)) - (g - p) = (d⁻¹ • (z - l) - g) - d⁻¹ • ((x - l) + y) := by
  vector [hd]

lemma orbit :
    Bd l (fun i p =>
      (b.delta (t i).n)⁻¹ • ((actual (t i) p).2.1 - ((t i).probe p.1).x.2.2.1) -
      ((M (t i) p.2).1 - p.1.2.1))
      (pw t (-0.005)) := by
  -- At center the orbital mismatch is tiny. Add label derivative estimate
  -- and the small, all-variables perturbation from the probe.
  have hc : Bd l (fun i (_ : Test D) => (t i).x.2.2.1 - (t i).label.1) (pw t (-6.8)) := by
    refine .const (pos_one l) (.of_bound 8 ?_)
    filter_upwards [h.zone] with i hz
    rw [← dist_eq_norm_sub]
    exact hz.window.orbit.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
  have hp := scaleBd (identity l (Test D)).fst.fst.snd.snd.fst (fun i => (t i).radius)
  have hx := scaleBd (hc.add (hp.mono (by rates h.L))) (fun i => (b.delta (t i).n)⁻¹)
  have hy : Bd l (fun i p => (b.delta (t i).n)⁻¹ • ((actual (t i) p).2.1 -
      (t i).label.1) - (M (t i) p.2).1) (pw t (-0.005)) :=
    (label h).fst
  refine (hy.sub (hx.mono (by rates h.L [h.tau, h.mag]))).congr ?_
  filter_upwards [tendsto_fst_near.eventually h.delta_pos] with ⟨i, p⟩ hd
  exact orbit_id hd.ne' _ _ _ _ _ _

/-! ## Longitude

The normalized equation uses a smooth signal agreeing with sine
on two yaws of the same base. Thus on the wanted (target yaw) and
forecast (nominal yaw) pair, we can use the small argument linearization
of sine: the argument is small modulo whole turns, and after division
by tilt it is close to the prescribed linear residual.
-/

def offset (t : Trial b) :=
  t.x.2.2.2 - (t.s.turn b.k t.n b.a.out + (q t t.loc).2)

def unwrap (t : Trial b) : ℤ :=
  Classical.epsilon fun m => |offset t - laps m| ≤ 8 * scaleL t.n ^ (-0.999 * b.k.A)

def twist (t : Trial b) (p : Test D) :=
  turn t p - angle t p + laps (unwrap t)

def goal (t : Trial b) (p : Test D) :=
  axis t p.2 - p.1.2.2

def tilt (t : ι → Trial b) (i : ι) := b.tilt (t i).n

lemma twist_small :
    Bd l (fun i p => twist (t i) p - tilt t i * goal (t i) p) (pw t (-0.999)) := by
  have ho : Bd l (fun i (_ : Test D) => offset (t i) - laps (unwrap (t i))) (pw t (-0.999)) := by
    refine .const (pos_one l) (.of_bound 8 ?_)
    filter_upwards [h.zone] with i hz
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
    rw [Real.norm_eq_abs]
    exact Classical.epsilon_spec (p := fun m => |offset (t i) - laps m| ≤
      8 * scaleL (t i).n ^ (-0.999 * b.k.A)) hz.window.turn
  have hn : Bd l (fun i p => (nom (t i) p).2 - (q (t i) (t i).loc).2) (pw t (-0.999)) :=
    (nominal h).1.snd.mono (by rates h.L)
  have hp := scaleBd (identity l (Test D)).fst.fst.snd.snd.snd (fun i => (t i).radius)
  refine ((hn.sub ho).sub (hp.mono (by rates h.L))).congr (.of_forall ?_)
  rintro ⟨i, p⟩
  unfold twist turn tilt goal offset
  rw [show angle (t i) p =
    (t i).x.2.2.2 + (t i).radius • p.1.1.2.2.2 + b.tilt (t i).n * p.1.2.2 from rfl]
  dsimp only
  ring

lemma twist_bound : Bd l (fun i => twist (t i)) (tilt t) := by
  have hn : Bd l (fun i p => N (t i) p.2) 1 :=
    ((AEst.const (pos_one l) (regular h).2.bound).clm_apply (identity l (Test D)).snd).mono
      (by rates h.L)
  have hg : Bd l (fun i p => goal (t i) p) 1 :=
    hn.snd.sub (identity l (Test D)).fst.snd.snd
  exact AEst.sub_in ((scaleBd hg (tilt t)).mono (by rates h.L)) ((twist_small h).mono (by rates h.L))

lemma tilt_small : tilt t =o[l] (1 : ι → ℝ) := by rates h.L

lemma sin_est :
    Bd l (fun i p => Real.sin (twist (t i) p) - tilt t i * goal (t i) p) (pw t (-0.988)) := by
  refine AErr.trans (g := fun i p => twist (t i) p) ?_ ((twist_small h).mono (by rates h.L))
  have hb : AMov l 0 1 (fun _ (_ : Test D) => (0 : ℝ)) 1 := .zero (pos_one l)
  have hs := AEst.fixed (l := l) (a := (0 : ℝ)) Real.analyticAt_sin tendsto_const_nhds
  refine ((hb.compose_remainder (twist_bound h) (tilt_small h) hs.mov).congr ?_).mono (by rates h.L)
  exact .of_forall fun _ => by
    rw [zero_add, Real.sin_zero, sub_zero, (Real.hasDerivAt_sin 0).hasFDerivAt.fderiv,
      Real.cos_zero]
    simp

/-- Compact bases after any yaw. -/
def bases (K : D.Env) := Prod.snd '' D.yawImage K

lemma compact : IsCompact (bases K) :=
  h.env.yawImage.compact.image continuous_snd

lemma spin {z : D.Base} (hz : z ∈ bases K) : z.2 ≠ 0 := by
  obtain ⟨y, hy, rfl⟩ := hz
  exact (h.env.yawImage.good y hy).spin

lemma start : ∀ᶠ i in l, ∀ θ, D.yaw θ (base (t i) 0) ∈ bases K := by
  filter_upwards [h.zone] with i z θ
  have e : base (t i) 0 = (t i).x.2.1 := by
    unfold base
    rw [Prod.fst_zero, Trial.probe_zero]
  rw [e]
  exact ⟨_, D.mem_yawImage z.near.mem θ, rfl⟩

lemma starts : ∀ᶠ i in l, (want (t i) 0, forecast (t i) 0) ∈ bases K ×ˢ bases K :=
  (start h).mono fun _ hx => ⟨hx _, hx _⟩

lemma yaw_est :
    Bd l (fun i => want (t i)) 1 ∧ Bd l (fun i => forecast (t i)) 1 := by
  have hb : Bd l (fun i => base (t i)) 1 := by
    have hb : AMov l 0 1 (fun i => base (t i)) 1 := h.port_mov.snd.mono (by rates h.L)
    obtain ⟨C, hc⟩ := (compact h).isBounded.exists_norm_le
    exact hb.toEst ((isBigO_one_iff _).mpr ⟨C, (start h).mono fun _ hx =>
      hc _ (by simpa only [D.yaw_zero, one_apply_eq_self] using! hx 0)⟩)
  have ha : AMov l 0 1 (fun i => angle (t i)) 1 := by
    have hp := (identity l (Test D)).fst
    refine ((AMov.const (pos_one l) (fun i => (t i).x.2.2.2)).add
      (((scaleBd hp.fst.snd.snd.snd (fun i => (t i).radius)).mono ?_).mov)).add
      (((scaleBd hp.snd.snd (tilt t)).mono ?_).mov)
    · rates h.L
    · rates h.L
  have ht : AMov l 0 1 (fun i => turn (t i)) 1 := by
    refine (((((twist_bound h).mono (tilt_small h).isBigO).mov).sub
      (AMov.const (pos_one l) (fun i => laps (unwrap (t i))))).add ha).congr ?_
    exact .of_forall fun _ => by rw [twist, add_sub_cancel_right, sub_add_cancel]
  exact ⟨((ha.yawBase D).clm_apply hb).mono (by rates h.L),
    ((ht.yawBase D).clm_apply hb).mono (by rates h.L)⟩

omit h in
lemma persist {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]
    {C U : Set F} {f g : ι → Test D → F} {ε : ι → ℝ}
    (hf : Bd l f 1) (he : Bd l (fun i p => g i p - f i p) ε) (hs : ε =o[l] (1 : ι → ℝ))
    (hc : IsCompact C) (hu : IsOpen U) (hcu : C ⊆ U) (hx : ∀ᶠ i in l, f i 0 ∈ C) :
    ∃ C', IsCompact C' ∧ C' ⊆ U ∧ ∀ᶠ z in near l 0 1, g z.1 z.2 ∈ C' := by
  obtain ⟨δ, hδ, hδu⟩ := hc.exists_cthickening_subset_open hu hcu
  have hsmall := (he.near.isBigO.trans_isLittleO (hs.comp_tendsto tendsto_fst_near)).add hf.littleO
  refine ⟨_, hc.cthickening, hδu, ?_⟩
  filter_upwards [tendsto_fst_near.eventually hx, hsmall.bound hδ] with z hz he
  apply Metric.mem_cthickening_of_dist_le _ _ _ _ hz
  rw [dist_eq_norm_sub]
  simpa only [Function.comp_apply, Pi.one_apply, norm_one, mul_one, sub_add_sub_cancel] using! he

open Spinor

omit h in
lemma dot_lower {x : D.Base} {α θ : ℝ} (hc : 0 ≤ Real.cos (θ - α)) :
    dot (D.yaw α x).2 (D.yaw α x).2 ≤ 2 * |dot (D.yaw α x).2 (D.yaw θ x).2| := by
  have hy : 1 ≤ 2 * |Real.cos ((θ - α) / 2)| := by
    have he := Real.cos_two_mul ((θ - α) / 2)
    rw [show 2 * ((θ - α) / 2) = θ - α by ring, ← sq_abs] at he
    nlinarith only [he, hc, abs_nonneg (Real.cos ((θ - α) / 2))]
  rw [dot_yaw_yaw, dot_yaw_yaw, sub_self, zero_div, Real.cos_zero, _root_.one_mul, abs_mul,
    ← _root_.mul_assoc]
  exact (le_abs_self _).trans (le_mul_of_one_le_left (abs_nonneg _) hy)

lemma pair_error :
    Bd l (fun i p => (want (t i) p, got (t i) p) - (want (t i) p, forecast (t i) p))
      (pw t (-0.988)) :=
  ((AEst.zero (pos_one l)).prodMk (errors h).2.1).congr
    (.of_forall fun _ => Prod.ext (sub_self _) rfl)

lemma paired :
    ∃ C : Set (D.Base × D.Base), IsCompact C ∧
    (∀ y ∈ C, y.1.2 ≠ 0 ∧ dot y.1.2 y.2.2 ≠ 0) ∧
    ∀ᶠ z in near l 0 1, (want (t z.1) z.2, got (t z.1) z.2) ∈ C := by
  let U := {y : D.Base × D.Base | dot y.1.2 y.2.2 ≠ 0}
  let C := (bases K ×ˢ bases K) ∩ {y | dot y.1.2 y.1.2 ≤ 2 * |dot y.1.2 y.2.2|}
  have hd : Continuous (fun y : D.Base × D.Base => dot y.1.2) :=
    continuous_const.clm_apply continuous_fst.snd
  have hd' := hd.clm_apply continuous_snd.snd
  have hu : IsOpen U := isOpen_ne_fun hd' continuous_const
  have hc : IsCompact C := ((compact h).prod (compact h)).inter_right
    (isClosed_le (hd.clm_apply continuous_fst.snd) (continuous_const.mul hd'.abs))
  have hcu : C ⊆ U := by
    rintro y ⟨hb, hle⟩ he
    have hp := dot_self_pos (spin h hb.1)
    rw [Set.mem_ofPred_eq, he, abs_zero, mul_zero] at hle
    exact hp.not_ge hle
  have ht : Tendsto (fun i => Real.cos (twist (t i) 0)) l (𝓝 1) := by
    rw [← Real.cos_zero]
    exact Real.continuous_cos.continuousAt.tendsto.comp ((isLittleO_one_iff _).mp
      ((twist_bound h).isBigO.trans_isLittleO (tilt_small h)))
  have hx : ∀ᶠ i in l, (want (t i) 0, forecast (t i) 0) ∈ C := by
    filter_upwards [starts h, ht.eventually (le_mem_nhds zero_lt_one)] with i hi he
    change 0 ≤ Real.cos (twist (t i) 0) at he
    rw [twist, laps, _root_.mul_comm (2 * Real.pi), Real.cos_add_int_mul_two_pi] at he
    exact ⟨hi, dot_lower he⟩
  obtain ⟨C', hc', hu', hv⟩ := persist ((yaw_est h).1.prodMk (yaw_est h).2)
    (pair_error h) (by rates h.L) hc hu hcu hx
  exact ⟨C', hc', fun _ hy => ⟨ne_zero_left_of_dot (hu' hy), hu' hy⟩, hv⟩

open scoped FastCoord in
lemma angular :
    Bd l (fun i p => signal (want (t i) p) (got (t i) p) / tilt t i - goal (t i) p)
      (pw t (-0.005)) := by
  have he : Bd l (fun i p => signal (want (t i) p) (got (t i) p) -
      signal (want (t i) p) (forecast (t i) p)) (pw t (-0.988)) := by
    have he := AErr.map (f := fun i p => (want (t i) p, got (t i) p)) (pair_error h)
      ((yaw_est h).1.prodMk (yaw_est h).2).mov
      (Lands.of_mem ((compact h).prod (compact h)) (starts h))
      (by rates h.L) (Function.uncurry signal)
      (fun _ hz => (ncAt_signal (spin h hz.1) _).1)
    dsimp only [Function.uncurry] at he
    exact he
  have hs : Bd l (fun i p => signal (want (t i) p) (got (t i) p) - tilt t i * goal (t i) p)
      (pw t (-0.988)) := by
    refine AErr.trans he ((sin_est h).congr ?_)
    obtain ⟨C, _, hc, hv⟩ := paired h
    filter_upwards [hv] with z hz
    have hn := (hc _ hz).1
    rw [twist, laps, _root_.mul_comm (2 * Real.pi), Real.sin_add_int_mul_two_pi,
      ← signal_yaw hn, want, ← D.yaw_add, sub_add_cancel]
    rfl
  refine ((scaleBd hs (fun i => (tilt t i)⁻¹)).congr ?_).mono (by rates h.L)
  filter_upwards [tendsto_fst_near.eventually h.tilt_pos] with z hz
  unfold tilt
  rw [div_eq_inv_mul, smul_eq_mul, mul_sub, inv_mul_cancel_left₀ hz.ne']

/-! ## Sharpening at zero signal

The cut observables are much more accurate than the base directly.
If `G` vanishes we have alignment, so analytic reconstruction from them
recovers their precision for the oriented base too.
-/

def sharp (t : Trial b) (p : Test D) :=
  restore (want t p) (D.slowData (got t p)) - restore (want t p) (D.slowData (want t p))

lemma sharp_est :
    Bd l (fun i => sharp (t i)) (sharpRate t) := by
  have hw := (yaw_est h).1
  have hx := Lands.of_mem (compact h) ((starts h).mono fun _ hz => hz.1)
  have ha z (_ : z ∈ bases K) := (D.ncAt_slowData z).analyticAt
  have hb := hw.post (hx.aEst ha)
  have hc := hx.map (fun z h => continuousAt_id.prodMk (ha z h).continuousAt)
    (Set.mapsTo_image ..)
  have hd : Bd l (fun i p => (want (t i) p, D.slowData (got (t i) p)) -
      (want (t i) p, D.slowData (want (t i) p))) (sharpRate t) :=
    ((AEst.zero (pos_one l)).prodMk (errors h).2.2).congr
      (.of_forall fun _ => Prod.ext (sub_self _) (by dsimp only; rw [want, D.slowData_yaw]; rfl))
  have ha : ∀ z ∈ ((fun z => (z, D.slowData z)) '' bases K), AnalyticAt ℝ (Function.uncurry restore) z :=
    by rintro _ ⟨x, hx, rfl⟩; exact analyticAt_restore (spin h hx)
  have hs := AErr.map hd (hw.prodMk hb).mov hc (by rates h.L) _ ha
  dsimp only [Function.uncurry] at hs
  exact hs

lemma done : Estimates l t (fun i => M (t i)) (fun i => N (t i)) where
  regM := (regular h).1
  regN := (regular h).2
  eqn := (orbit h).prodMk (angular h)
  label := label h
  want := (yaw_est h).1
  compact := paired h
  sharp := by
    obtain ⟨C, _, hc, hv⟩ := paired h
    refine ⟨_, sharp_est h, ?_⟩
    filter_upwards [hv, tendsto_fst_near.eventually h.tilt_pos] with z hz hp
    intro u he
    obtain ⟨hs, hd⟩ := hc _ hz
    have hzero : signal (want (t z.1) z.2) (got (t z.1) z.2) = 0 :=
      (div_eq_zero_iff.mp (show _ / b.tilt (t z.1).n = 0 from congrArg Prod.snd he)).resolve_right hp.ne'
    rw [sharp, restore_obs hd hzero, restore_self hs]
    rfl

end Normalized

public theorem Along.estimates [b.k.Strong] {ι : Type} {K : D.Env} {l : Filter ι} {t : ι → Trial b}
    (h : Along K l t) : ∃ M N, Estimates l t M N :=
  ⟨_, _, Normalized.done h⟩

end OAI.MathematicalPhysics.NewtonianGravity.Three.CKb
