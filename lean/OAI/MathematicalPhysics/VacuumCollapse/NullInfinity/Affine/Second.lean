module

public import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Affine.Dynamics
import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Affine.Gronwall

/-!
# The launched rays

The lifetime limit follows for a family of rays tracking at time zero:
in the final assembly (`Affine`) this is applied to the shots given
by parallel transport along the arriving ray.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Affine

set_option autoImplicit false

noncomputable section

open SmoothBranching

open Set Filter
open scoped Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {S : Scene}

/-!
## Tracking a launched ray: the joint error

Now let x, v be trajectory and scaled velocity for a *launched* ray, with
rate r = (y/k)^2. We'll choose k so v starts near N and r near bStar.
Compare to our generator at **physical affine time** s along the ray:
τ(s) = c bStar s, Q(s) = q(τ(s)).

Within this file we denote bStar simply by b (a fixed positive number).

We put the key Gronwall argument into a single estimate, controlling:
* x - Q;
* r - bStar;
* √y;
* d = (v - N)/√y.

The last normalization is tuned to the singular coefficients. Error
small includes a bound on d (bootstrap region); nullness gives the
extra small factor in the y-component, as in the paper. In detail,
write v_y = y m. Then d_y = √y m and
  m = -h(d,d)/2.
The Hessian on d is
  (ψ √y) m N + O(√y)|d|;
dot denoting derivative divided by r,
  dot d = -(m/2)d - Hess(d) - Γ(v,d)
and the last term also has the requisite bound since v = N + √y d.

As long as error is small, its derivative is bounded by a multiple
of error. Importantly this constant isn't specific to one launch:
`estimate` is uniform, using big-O on the whole bootstrap region.
-/

section

@[expose] public section

def tau (S : Scene) (b s : ℝ) := S.c * b * s

abbrev Patch.aim (P : Patch S) (b s : ℝ) := P.q (tau S b s)

def Patch.error (P : Patch S) (b k : ℝ) (X Velo : ℝ → V 4) (s : ℝ) :=
  ((X s - P.aim b s, rate k (X s) - b),
    (√(y (X s)), P.deviation (X s) (Velo s) 1))

end

variable {P : Patch S} {b : ℝ}

lemma Patch.d_aim {s : ℝ} (h : tau S b s ∈ P.dom) :
    HasDerivAt (P.aim b) (b • P.N (P.aim b s)) s := by
  have dt : HasDerivAt (tau S b) (S.c * b * 1) s := (hasDerivAt_id' s).const_mul _
  rw [mul_one] at dt
  refine ((P.trace h).velocity.scomp _ dt).congr_deriv ?_
  rw [smul_smul, mul_comm S.c, mul_inv_cancel_right₀ S.positive.ne']

/-- Domain for uniform estimate: a trajectory pair satisfying the
step condition at a single time. -/
structure Sample (P : Patch S) (b : ℝ) where
  k : ℝ
  X : ℝ → V 4
  velocity : ℝ → V 4
  s : ℝ
  dom : tau S b s ∈ P.dom
  step : Step P X velocity (rate k (X s)) s

namespace Sample
open scoped SmoothBranching.RealArith

variable (i : Sample P b)

abbrev x := i.X i.s
abbrev v := i.velocity i.s
abbrev r := rate i.k i.x
abbrev q := P.aim b i.s
abbrev σ := √(y i.x)
abbrev d := P.deviation i.x i.v 1
def m := (-1 / 2) * bil (P.h i.x) i.d i.d
def cost := ‖P.error b i.k i.X i.velocity i.s‖

lemma pos : i.σ ≠ 0 := (Real.sqrt_pos_of_pos i.step.height).ne'

lemma resolve : i.v = i.σ • i.d + P.N i.x := by
  have h := P.resolve i.x i.v 1 i.pos
  rw [one_smul] at h
  exact h

lemma yd : y i.d = i.σ * i.m := by
  have h : i.σ * bil (P.h i.x) i.d i.d = -2 * 1 * y i.d :=
    Patch.null_dev i.step.optical i.step.null 1 i.pos
  unfold m
  rarith [h]

lemma yv : y i.v = y i.x * i.m := by
  have hy : y i.v = i.σ * y i.d := Patch.height_dev i.step.optical i.v 1 i.pos
  rw [hy, i.yd, ← mul_assoc, σ, Real.mul_self_sqrt i.step.height.le]

lemma hessian : P.Hess i.x i.v = i.σ • P.Hess i.x i.d := by
  have hs : P.Hess i.x i.v = i.σ • P.Hess i.x i.d + P.Hess i.x (P.N i.x) := by
    rw [i.resolve]
    simp only [PatchData.Hess, PatchData.Γ, map_add, map_smul,
      Coord.christApply_add_left, Coord.christApply_smul_left, smul_add]
    exact add_add_add_comm ..
  rw [hs, P.generator i.step.target, add_zero]

lemma dsqrt : D i.r (fun t => √(y (i.X t))) (i.σ * ((1 / 2) * i.m)) i.s := by
  refine (i.step.dy.sqrt i.step.height.ne').congr ?_
  rw [i.yv]
  change y i.x * i.m / (2 * i.σ) = _
  rw [div_eq_iff (mul_ne_zero (by norm_num) i.pos)]
  have sq : i.σ * i.σ = y i.x := Real.mul_self_sqrt i.step.height.le
  rarith [sq * i.m]

lemma dr : D i.r (fun t => rate i.k (i.X t)) (i.r * (i.m + i.m)) i.s := by
  refine (Patch.rate_D i.step.dx i.step.height.ne' i.k).congr ?_
  rw [i.yv, ← mul_add, inv_mul_cancel_left₀ i.step.height.ne']

def drift := (-((1 / 2) * i.m) • i.d - P.Hess i.x i.d) - P.Γ i.x i.v i.d

lemma dd : D i.r (fun t => P.deviation (i.X t) (i.velocity t) 1) i.drift i.s := by
  refine (i.step.d_dev (i.step.dv.congr (zero_sub _).symm) (D.const _ _ (1 : ℝ))
    i.dsqrt i.pos).congr ?_
  rw [zero_sub, mul_smul i.σ, ← smul_neg, zero_smul, one_smul, add_zero, i.hessian,
    ← smul_sub, inv_smul_smul₀ i.pos, drift, neg_smul]
  rfl

def slope :=
  ((i.r • i.v - b • P.N i.q, i.r * (i.r * (i.m + i.m))),
    (i.r * (i.σ * ((1 / 2) * i.m)), i.r • i.drift))

lemma derivative : HasDerivAt (P.error b i.k i.X i.velocity) i.slope i.s :=
  (((i.step.dx.hd.sub (Patch.d_aim i.dom)).prodMk (i.dr.real.sub_const b)).prodMk
    (i.dsqrt.real.prodMk i.dd.hd))

/-! ### Estimate on slope -/

lemma bound {l : Filter (Sample P b)} (cap : ∀ᶠ i in l, i.cost ≤ 1) : O l cost slope := by
  have unit : O l 1 cost := by
    refine (O.const (1 : ℝ)).mono ?_
    filter_upwards [cap] with i hi
    rwa [Real.norm_of_nonneg (show 0 ≤ i.cost from norm_nonneg _)]
  have err : O l cost (fun i => P.error b i.k i.X i.velocity i.s) :=
    (O.refl _ _).mono (Eventually.of_forall fun _ => le_rfl)
  have hx : O l cost (fun i => i.x - i.q) := err.fst.fst
  have hr : O l cost (fun i => i.r - b) := err.fst.snd
  have hs : O l cost σ := err.snd.fst
  have hd : O l cost d := err.snd.snd

  have br : O l 1 r :=
    ((hr.trans unit).add (O.const b)).eq (Eventually.of_forall fun _ => (sub_add_cancel _ _).symm)
  have bd := hd.trans unit
  have o : ∀ᶠ i in l, P.Optical i.x := Eventually.of_forall fun i => i.step.optical
  have C : O l 1 (fun _ => P.C) := O.const _
  have N := O.normal o

  -- Position comparison
  have delta : O l cost (fun i => P.N i.x - P.N i.q) :=
    (C.mul' (hx.norm.add hs)).mono (Eventually.of_forall fun i =>
      (P.trace i.dom).modulus i.step.target)
  have dx : O l cost (fun i => i.r • i.v - b • P.N i.q) := by
    apply ((br.smul' (hs.smul bd)).add
      ((hr.smul N).add ((O.const b).smul' delta))).eq
    refine Eventually.of_forall fun i => ?_
    rw [i.resolve, smul_add, sub_smul, smul_sub]
    abel

  -- Logarithmic height derivative
  have hm : O l cost m := (O.const _).mul' (O.bilinear o bd hd)
  have half := (O.const (1 / 2 : ℝ)).mul' hm

  -- Singular ψ is always multiplied by σ
  have leading : O l 1 (fun i => P.ψ i.x * i.σ) := by
    apply C.mono
    refine Eventually.of_forall fun i => ?_
    have hp := Real.sqrt_pos_of_pos i.step.height
    rw [norm_mul, Real.norm_of_nonneg hp.le]
    exact (le_div_iff₀ hp).mp i.step.optical.leading
  have hess : O l cost (fun i => P.Hess i.x i.d) := by
    apply ((O.mixed o hs bd).add ((leading.mul' hm).smul N)).eq
    refine Eventually.of_forall fun i => ?_
    rw [i.yd, ← mul_assoc, sub_add_cancel]

  -- Connection
  have good : O l cost (fun i => P.Γ i.x (P.N i.x) i.d) :=
    (C.mul' hd.norm).mono (Eventually.of_forall fun i => i.step.optical.christ_N i.d)
  have conn : O l cost (fun i => P.Γ i.x i.v i.d) := by
    apply ((O.gamma o bd hd).add good).eq
    refine Eventually.of_forall fun i => ?_
    rw [i.resolve, PatchData.Γ, Coord.christApply_add_left, Coord.christApply_smul_left]

  have drift_est : O l cost drift := ((half.neg.smul bd).sub hess).sub conn
  exact (dx.prod (br.mul' (br.mul' (hm.add hm)))).prod
    ((br.mul' ((hs.trans unit).mul' half)).prod (br.smul' drift_est))

end Sample

lemma Patch.error_cont {X Velo : ℝ → V 4} {k s : ℝ} (h : tau S b s ∈ P.dom)
    (step : Step P X Velo (rate k (X s)) s) :
    ContinuousAt (P.error b k X Velo) s :=
  (Sample.derivative (b := b) ⟨k, X, Velo, s, h, step⟩).continuousAt

lemma Patch.estimate (P : Patch S) (b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {k X Velo s}, tau S b s ∈ P.dom →
      Step P X Velo (rate k (X s)) s → ‖P.error b k X Velo s‖ ≤ 1 →
      Growth (fun t => C * t) (P.error b k X Velo) s := by
  let l := principal {i : Sample P b | i.cost ≤ 1}
  obtain ⟨C, hC, h⟩ := (Sample.bound (l := l) (eventually_principal.mpr fun _ => id)).exists_nonneg
  refine ⟨C, hC, ?_⟩
  intro k X Velo s dom step cap
  let i : Sample P b := ⟨_, _, _, _, dom, step⟩
  have est : ‖i.slope‖ ≤ C * i.cost := by
    simpa only [Sample.cost, norm_norm] using (eventually_principal.mp h.bound i cap)
  exact Growth.of (((hasDerivAt_id' s).const_mul C).congr_deriv (mul_one _)) hC i.derivative est

end

/-!
## Tracking and continuation

Now interpret the error bound for a family (filter of shots).
Tracking at physical affine time s means the shots live, remain
in the patch, and have vanishing error in the limit. This propagates
forward within an interval where we have a tube condition along the
target generator.

We want both lower and upper bounds on lifetimes. So there are two
ways we will rule out exit from the patch as long as error is small:
having all positive-height points (to produce existence), or already
knowing existence and having a barrier. Indeed, in either case a limit
as s is approached from the left will be in the patch provided we are
in a sufficiently thin tube; importantly we control the rate, so a
limit has positive height (per shot).
-/

section

@[expose] public section

/-- Data of a single shot, with parameter k to use in velocity scaling. -/
structure Shot (S : Scene) where
  l : Tangent S.M
  k : ℝ

namespace Shot

variable (z : Shot S)

abbrev ray := S.go z.l
abbrev path := S.g.pos S.U z.l
abbrev live := S.g.Lives S.U z.l

variable (P : Patch S)

abbrev x (s) := P.x (z.ray s)
abbrev v (s) := P.scaled z.k (z.ray s)
abbrev r (s) := rate z.k (z.x P s)
abbrev d (s) := P.deviation (z.x P s) (z.v P s) 1
abbrev error (b : ℝ) := P.error b z.k (z.x P) (z.v P)

structure Here (s : ℝ) : Prop where
  positive : 0 < z.k
  photon : Photon S z.l
  lives : z.live s
  chart : z.path s ∈ P.e.source

def Tube (b ε s : ℝ) :=
  ∀ x, ‖x - P.aim b s‖ ≤ ε → 0 < y x →
    x ∈ P.e.target ∨ (z.live s ∧ P.Barrier x)

end Shot

structure Tracks (P : Patch S) (b : ℝ) (L : Filter (Shot S)) (s : ℝ) : Prop where
  here : ∀ᶠ z in L, z.Here P s
  limit : Tendsto (fun z => z.error P b s) L (𝓝 0)

end

open scoped SmoothBranching.Assembly.Main

variable {P : Patch S} {z : Shot S} {b ε a s : ℝ} {L : Filter (Shot S)}

namespace Shot

lemma Here.target (h : z.Here P s) : z.x P s ∈ P.e.target :=
  P.e.map_source h.chart

lemma Here.step (h : z.Here P s) : Step P (z.x P) (z.v P) (z.r P s) s :=
  P.step h.positive h.photon h.lives h.chart

lemma Here.locality (h : z.Here P s) : ∀ᶠ t in 𝓝 s, z.Here P t := by
  filter_upwards [h.lives.eventually_time S.regular,
    h.lives.continuousAt_path S.regular (P.e.open_source.mem_nhds h.chart)]
    with _ hl hc
  exact ⟨h.positive, h.photon, hl, hc⟩

/-- If we have an acceptable limit, it lies in target by the tube condition,
so the geodesic continues by SB's physical endpoint theorem. -/
lemma close (has : a < s) (past : ∀ t ∈ Ico a s, z.Here P t)
    (tube : z.Tube P b ε s) {x₁} (hx : Tendsto (z.x P) (𝓝[<] s) (𝓝 x₁))
    (bd : ‖x₁ - P.aim b s‖ ≤ ε) (hy : 0 < y x₁) :
    z.Here P s := by
  have ha := past a (left_mem_Ico.mpr has)
  have chart : ∀ᶠ t in 𝓝[<] s, z.path t ∈ P.e.source := by
    filter_upwards [Ico_mem_nhdsLT has] with t ht using (past t ht).chart
  have mem := (tube x₁ bd hy).elim id (fun h => h.2 ha.photon.causal h.1 chart hx)
  have lim : Tendsto z.path (𝓝[<] s) (𝓝 (P.e.symm x₁)) :=
    ((P.e.symm.continuousAt mem).tendsto.comp hx).congr'
      (chart.mono fun _ ht => P.e.left_inv ht)
  have src := P.e.map_target mem
  obtain ⟨t, ht, hl, eq⟩ := S.regular.endpoint ha.photon.ne ordConnected_Ico
    ⟨_, left_mem_Ico.mpr has⟩ (fun t ht => (past t ht).lives)
    (.inl (upperEnd_Ico has).symm) (P.source src) lim
  obtain rfl : t = s := tendsto_nhds_unique ht continuousWithinAt_id
  change z.path t = _ at eq
  exact ⟨ha.positive, ha.photon, hl, eq.symm ▸ src⟩

lemma closed (has : a < s) (past : ∀ t ∈ Ico a s, z.Here P t)
    (tube : z.Tube P b ε s) (dom : tau S b s ∈ P.dom) (small : ε < b)
    (w) (lim : Tendsto (z.error P b) (𝓝[<] s) (𝓝 w)) (bd : ‖w‖ ≤ ε) :
    z.Here P s := by
  let x₁ := w.1.1 + P.aim b s
  have hx : Tendsto (z.x P) (𝓝[<] s) (𝓝 x₁) :=
    (lim.fst_nhds.fst_nhds.add
      (Patch.d_aim dom).continuousAt.continuousWithinAt).congr (fun _ => sub_add_cancel _ _)
  have hy := height_tendsto hx
  have hw := (norm_fst_le w).trans bd
  refine close has past tube hx ?_ ?_
  · rw [show x₁ - P.aim b s = w.1.1 from add_sub_cancel_right _ _]
    exact (norm_fst_le _).trans hw
  -- Limiting height is nonnegative, in fact positive:
  -- the rate component of the error bound excludes zero.
  have nn : 0 ≤ y x₁ := by
    apply ge_of_tendsto hy
    filter_upwards [Ico_mem_nhdsLT has] with t ht using (past t ht).step.height.le
  refine nn.lt_of_ne' ?_
  intro hz
  have eq : w.1.2 = (y x₁ / z.k) ^ 2 - b :=
    tendsto_nhds_unique lim.fst_nhds.snd_nhds (((hy.div_const _).pow 2).sub_const b)
  have le := (norm_snd_le _).trans hw
  rw [eq, hz, zero_div, pow_two, mul_zero, zero_sub, norm_neg] at le
  exact small.not_ge ((le_abs_self _).trans le)

end Shot

lemma Tracks.carry (h : Tracks P b L a) (has : a ≤ s)
    (dom : ∀ t ∈ Icc a s, tau S b t ∈ P.dom)
    (pos : 0 < ε) (unit : ε ≤ 1) (small : ε < b)
    (tube : ∀ᶠ z in L, ∀ t ∈ Icc a s, z.Tube P b ε t) :
    Tracks P b L s := by
  obtain ⟨C, hC, est⟩ := P.estimate b
  let cost (z : Shot S) := Real.exp (C * s - C * a) * ‖z.error P b a‖
  have low : Tendsto cost L (𝓝 0) := by
    simpa only [norm_zero, mul_zero] using h.limit.norm.const_mul (Real.exp (C * s - C * a))
  have ev : ∀ᶠ z in L, z.Here P s ∧ ‖z.error P b s‖ ≤ cost z := by
    filter_upwards [h.here, tube, low.eventually_lt_const pos] with z hz htube lt
    refine Growth.bootstrap (f := z.error P b) has hC
      (fun t ht ok => ⟨ok.locality, Patch.error_cont (dom t ht) ok.step⟩)
      ?_ (fun t ht ok le => est (dom t ht) ok.step (le.trans unit)) hz lt
    intro t ht past
    have hit := Ioc_subset_Icc_self ht
    exact Shot.closed ht.1 past (htube t hit) (dom t hit) small
  exact ⟨ev.mono (fun _ e => e.1), squeeze_zero_norm' (ev.mono fun _ e => e.2) low⟩

lemma Tracks.mono (h : Tracks P b L s) {L'} (hle : L' ≤ L) : Tracks P b L' s :=
  ⟨hle h.here, h.limit.mono_left hle⟩

lemma Tracks.pos (h : Tracks P b L s) :
    Tendsto (fun z => z.x P s) L (𝓝 (P.aim b s)) :=
  tendsto_sub_nhds_zero_iff.mp h.limit.fst_nhds.fst_nhds

lemma Tracks.rate (h : Tracks P b L s) :
    Tendsto (fun z => z.r P s) L (𝓝 b) :=
  tendsto_sub_nhds_zero_iff.mp h.limit.fst_nhds.snd_nhds

lemma Tracks.dev (h : Tracks P b L s) :
    Tendsto (fun z => z.d P s) L (𝓝 0) :=
  h.limit.snd_nhds.snd_nhds

public lemma Tracks.of (dom : tau S b s ∈ P.dom) (here : ∀ᶠ z in L, z.Here P s)
    (hx : Tendsto (fun z => z.x P s) L (𝓝 (P.aim b s)))
    (hr : Tendsto (fun z => z.r P s) L (𝓝 b))
    (hd : Tendsto (fun z => z.d P s) L (𝓝 0)) : Tracks P b L s := by
  have hy := (height_tendsto hx).sqrt
  rw [Patch.aim, (P.trace dom).boundary, Real.sqrt_zero] at hy
  exact ⟨here, ((tendsto_sub_nhds_zero_iff.mpr hx).prodMk_nhds
    (tendsto_sub_nhds_zero_iff.mpr hr)).prodMk_nhds (hy.prodMk_nhds hd)⟩

/-!
### Passing to another patch

Position limit transforms by patch compatibility. Rate is unchanged
(y shared). And deviation transforms vectorially, so still vanishes
by boundedness of the transition differential.
-/

lemma Shot.Here.change_x (Q : Patch S) (h : z.Here P s) :
    P.transition Q (z.x P s) = z.x Q s :=
  congrArg Q.e (P.e.left_inv h.chart)

lemma Tracks.transfer (h : Tracks P b L s) {Q : Patch S}
    (compat : P.Compatible Q (tau S b s)) (dom : tau S b s ∈ Q.dom) :
    Tracks Q b L s := by
  have hx : Tendsto (fun z => z.x P s) L (𝓝[P.e.target] (P.aim b s)) :=
    tendsto_nhdsWithin_iff.mpr ⟨h.pos, h.here.mono fun _ hz => hz.target⟩
  obtain ⟨K, ov⟩ := compat.overlap
  have ev : ∀ᶠ z in L, z.Here Q s ∧ z.r Q s = z.r P s ∧ ‖z.d Q s‖ ≤ K * ‖z.d P s‖ := by
    filter_upwards [h.here, hx.eventually ov] with z hz ok
    have inv : P.e.symm (z.x P s) = z.path s := P.e.left_inv hz.chart
    rw [inv, hz.change_x] at ok
    obtain ⟨src, ht, bd, n⟩ := ok
    let J := P.dtransition Q (z.x P s)
    have hr : z.r Q s = z.r P s := by
      unfold Shot.r Affine.rate
      rw [ht]
    have v₀ : J (P.vec (z.ray s)) = Q.vec (z.ray s) := P.change_v Q hz.chart src
    have v₁ : J (z.v P s) = z.v Q s := by
      change J ((z.r P s)⁻¹ • _) = (z.r Q s)⁻¹ • _
      rw [map_smul, hr, v₀]
    have d₁ : J (z.d P s) = z.d Q s := by
      unfold Shot.d Patch.deviation Patch.dev
      rw [map_smul, map_sub, map_smul, v₁, ht]
      rw [← n]
    refine ⟨⟨hz.positive, hz.photon, hz.lives, src⟩, hr, ?_⟩
    rw [← d₁]
    exact (J.le_opNorm _).trans (mul_le_mul_of_nonneg_right bd (norm_nonneg _))
  refine Tracks.of dom (ev.mono fun _ e => e.1)
    ((compat.tendsto.comp hx).congr' (h.here.mono fun _ hz => hz.change_x Q))
    (h.rate.congr' (ev.mono fun _ e => e.2.1.symm))
    (squeeze_zero_norm' (ev.mono fun _ e => e.2.2) ?_)
  simpa only [norm_zero, mul_zero] using h.dev.norm.const_mul K

end

/-!
## Along the generator

Tracking propagates along any ordinary segment. And shots cannot
frequently live strictly beyond a terminal cut: otherwise they'd
track into the missing region. This yields the limit of lifetimes
for a filter of shots tracking at zero.
-/

section

variable {L : Filter (Shot S)} {b s T : ℝ} {P : Patch S} {C : Collar S}

/-- The one-patch step for propagation by continuous induction.
`safe` will be membership in target or the barrier condition. -/
lemma Tracks.near (hb : 0 < b) (hs : 0 ≤ s) (dom : tau S b s ∈ P.dom) (hT : s < T)
    (left : ∀ a : ℝ, 0 ≤ a → (a = 0 ∨ a < s) → tau S b a ∈ P.dom → Tracks P b L a)
    (safe : V 4 → Prop)
    (margin : ∀ᶠ x in 𝓝 (P.aim b s), 0 < y x → safe x)
    (rule : ∀ᶠ z in L, ∀ t ∈ Icc 0 T, ∀ x, safe x →
      x ∈ P.e.target ∨ (z.live t ∧ P.Barrier x)) :
    ∀ᶠ t in 𝓝[≥] s, tau S b t ∈ P.dom ∧ Tracks P b L t := by
  obtain ⟨δ, pos, ok⟩ := Metric.nhds_basis_closedBall.mem_iff.mp margin
  obtain ⟨ε, he, small⟩ := exists_between (lt_min (lt_min zero_lt_one hb) (half_pos pos))
  rw [lt_min_iff, lt_min_iff] at small
  have dt : Continuous (tau S b) := continuous_const.mul continuous_id
  have ev : ∀ᶠ t in 𝓝 s, tau S b t ∈ P.dom ∧ dist (P.aim b t) (P.aim b s) < δ / 2 :=
    ((dt.tendsto s).eventually (P.open_dom.eventually_mem dom)).and
      ((Patch.d_aim dom).continuousAt (Metric.ball_mem_nhds _ (half_pos pos)))
  obtain ⟨l, r, ⟨hl, hr⟩, h⟩ := mem_nhds_iff_exists_Ioo_subset.mp ev
  obtain ⟨a, ha, alt, hla⟩ : ∃ a, 0 ≤ a ∧ (a = 0 ∨ a < s) ∧ l < a := by
    rcases hs.eq_or_lt with rfl | hs'
    · exact ⟨0, le_rfl, .inl rfl, hl⟩
    obtain ⟨a, ha, lt⟩ := exists_between (max_lt hs' hl)
    exact ⟨a, (max_lt_iff.mp ha).1.le, .inr lt, (max_lt_iff.mp ha).2⟩
  have has : a ≤ s := alt.elim (fun e => e.trans_le hs) le_of_lt
  -- Now start within this neighborhood at a time earlier than s
  -- (or the launch time). From there we have a whole tube.
  have init := left a ha alt (h ⟨hla, has.trans_lt hr⟩).1
  filter_upwards [Ico_mem_nhdsGE hr, Ico_mem_nhdsGE hT] with t ht htT
  have sub := Icc_subset_Ioo hla ht.2
  refine ⟨(h ⟨hl.trans_le ht.1, ht.2⟩).1, init.carry (has.trans ht.1)
    (fun _ hu => (h (sub hu)).1) he small.1.1.le small.1.2 ?_⟩
  filter_upwards [rule] with z hz
  intro u hu x hx hy
  apply hz u ⟨ha.trans hu.1, hu.2.trans htT.2.le⟩ x
  apply ok _ hy
  rw [← dist_eq_norm] at hx
  exact (dist_triangle _ _ _).trans ((add_le_add (hx.trans small.2.le)
    (h (sub hu)).2.le).trans_eq (add_halves _))

public structure Starts (C : Collar S) (b : ℝ) (L : Filter (Shot S)) : Prop where
  positive : 0 < b
  tracks : ∃ P ∈ C.cover, tau S b 0 ∈ P.dom ∧ Tracks P b L 0

namespace Starts

def All (C : Collar S) (b : ℝ) (L : Filter (Shot S)) (s : ℝ) :=
  ∀ P ∈ C.cover, tau S b s ∈ P.dom → Tracks P b L s

variable (h : Starts C b L)
include h

lemma rate_pos : 0 < S.c * b := mul_pos S.positive h.positive

def iso : ℝ ≃o ℝ := OrderIso.mulLeft₀ _ h.rate_pos

lemma mono : StrictMono (tau S b) := h.iso.strictMono

lemma nonneg (hs : 0 ≤ s) : 0 ≤ tau S b s := mul_nonneg h.rate_pos.le hs

lemma all (hs : 0 ≤ s) (le : (tau S b s : EReal) ≤ C.gap)
    (mem : P ∈ C.cover) (dom : tau S b s ∈ P.dom) (tr : Tracks P b L s) :
    All C b L s :=
  fun _ mq dq => tr.transfer (C.compatible (h.nonneg hs) le mem mq dom dq) dq

lemma zero : All C b L 0 := by
  obtain ⟨P, mp, dp, tr⟩ := h.tracks
  exact h.all le_rfl (by simpa [tau] using C.nonneg) mp dp tr

lemma propagate (hT : 0 ≤ T) (lt : (tau S b T : EReal) < C.gap) :
    All C b L T := by
  have earlier {s} (le : s ≤ T) :=
    (EReal.coe_le_coe_iff.mpr (h.mono.monotone le)).trans_lt lt
  refine march (P := All C b L) ?_ T ⟨hT, le_rfl⟩
  intro s hs left
  obtain ⟨P, mp, dp, ord⟩ := C.ordinary (h.nonneg hs.1) (earlier hs.2)
  have prev (a) (ha : 0 ≤ a) (lt : a = 0 ∨ a < s) : All C b L a := by
    rcases lt with rfl | lt
    · exact h.zero
    · exact left a ⟨ha, lt⟩
  have near := Tracks.near h.positive hs.1 dp (lt_add_one s)
    (fun a ha lt => prev a ha lt P mp) (· ∈ P.e.target) ord
    (Eventually.of_forall fun _ _ _ _ => Or.inl)
  exact near.mono fun _ pair ht => h.all ht.1 (earlier ht.2).le mp pair.1 pair.2

lemma map_right (s : ℝ) : map (tau S b) (𝓝[>] s) = 𝓝[>] (tau S b s) := by
  change map h.iso _ = 𝓝[>] (h.iso s)
  rw [← h.iso.image_Ioi]
  exact h.iso.toHomeomorph.isEmbedding.map_nhdsWithin_eq ..

lemma terminal (hs : 0 ≤ s) (cut : (tau S b s : EReal) = C.gap) (lt : s < T) :
    ∀ᶠ z in L, ¬ z.live T := by
  apply not_frequently.mp
  intro freq
  -- Restrict to the long-lived shots.
  let l := L ⊓ principal {z | z.live T}
  have ne : l.NeBot := frequently_iff_neBot.mp freq
  have live : ∀ᶠ z in l, z.live T := mem_inf_of_right (mem_principal_self _)
  obtain ⟨P, mp, dp, term⟩ := C.terminal cut
  have prev (a) (ha : 0 ≤ a) (alt : a = 0 ∨ a < s) : All C b L a := by
    rcases alt with rfl | ha'
    · exact h.zero
    · exact h.propagate ha ((EReal.coe_lt_coe_iff.mpr (h.mono ha')).trans_eq cut)
  have near := Tracks.near (L := l) h.positive hs dp lt
    (fun a ha alt dom => (prev a ha alt P mp dom).mono inf_le_left)
    P.Barrier term.barrier
    (live.mono fun _ hz _ ht _ hx => .inr ⟨hz.of_mem (Icc_subset_uIcc ht), hx⟩)
  -- Tracking into the missing region is impossible.
  have ev : ∀ᶠ t in 𝓝[≥] s, P.q (tau S b t) ∈ closure P.e.target :=
    near.mono fun _ p => mem_closure_of_tendsto p.2.pos (p.2.here.mono fun _ hz => hz.target)
  apply term.beyond
  rw [← h.map_right, eventually_map]
  exact (ev.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)).mono fun _ => not_not.mpr

/-! ### Conclude via order characterization of convergence -/

omit h in
lemma lower {z : Shot S} (hz : z.live s) : (s : EReal) ≤ lifetime S z.l :=
  le_iSup₂_of_le s hz le_rfl

omit h in
lemma upper {z : Shot S} (hs : 0 ≤ s) (hz : ¬z.live s) : lifetime S z.l ≤ (s : EReal) := by
  refine iSup₂_le fun t ht => EReal.coe_le_coe_iff.mpr (le_of_not_gt fun lt => hz ?_)
  exact Lor.Lives.of_mem ht (Icc_subset_uIcc ⟨hs, lt.le⟩)

lemma below (lt : (tau S b s : EReal) < C.gap) :
    ∀ᶠ z in L, (s : EReal) ≤ lifetime S z.l := by
  rcases le_total s 0 with hs | hs
  · obtain ⟨P, -, -, tr⟩ := h.tracks
    exact tr.here.mono fun _ hz => (EReal.coe_le_coe_iff.mpr hs).trans (lower hz.lives)
  · obtain ⟨P, mp, dp, -⟩ := C.ordinary (h.nonneg hs) lt
    exact (h.propagate hs lt P mp dp).here.mono fun _ hz => lower hz.lives

lemma above (lt : C.gap < (tau S b T : EReal)) :
    ∀ᶠ z in L, lifetime S z.l ≤ (T : EReal) := by
  obtain ⟨s, cut⟩ : ∃ s, (tau S b s : EReal) = C.gap := by
    obtain ⟨s, e⟩ := h.iso.surjective C.gap.toReal
    exact ⟨s, (congrArg (fun x : ℝ => (x : EReal)) e).trans
      (EReal.coe_toReal (lt.trans_le le_top).ne
        (((show (⊥ : EReal) < 0 by simp).trans_le C.nonneg).ne'))⟩
  have hs : 0 ≤ s := by
    rw [← h.mono.le_iff_le, ← EReal.coe_le_coe_iff, cut]
    simpa [tau] using C.nonneg
  have hT : s < T :=
    h.mono.lt_iff_lt.mp (EReal.coe_lt_coe_iff.mp (cut.trans_lt lt))
  exact (h.terminal hs cut hT).mono fun _ => upper (hs.trans hT.le)

public lemma limit :
    Tendsto (fun z => lifetime S z.l) L (𝓝 (C.gap / ((S.c * b : ℝ) : EReal))) := by
  have hp := EReal.coe_pos.mpr h.rate_pos
  rw [tendsto_order]
  constructor
  · intro _ lt
    obtain ⟨s, hs, hs'⟩ := EReal.exists_between_coe_real lt
    rw [EReal.lt_div_iff hp (EReal.coe_ne_top _), mul_comm, ← EReal.coe_mul] at hs'
    exact (h.below hs').mono fun _ => hs.trans_le
  · intro _ lt
    obtain ⟨s, hs', hs⟩ := EReal.exists_between_coe_real lt
    rw [EReal.div_lt_iff hp (EReal.coe_ne_top _), mul_comm, ← EReal.coe_mul] at hs'
    exact (h.above hs').mono fun _ le => le.trans_lt hs

end Starts

end

end

end OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Affine
