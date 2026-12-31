module

public import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic
public import OAI.MathematicalPhysics.NewtonianGravity.Convergence
import OAI.MathematicalPhysics.NewtonianGravity.Superpose
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Implicit function theorem with convergence

`CConv.implicit` gives an implicit branch, its convergence, and local
uniqueness, all on some fixed neighborhoods; assume finite-dimensional
parameter space as in `CConv.comp`. We use the function `rootNear` to select
a branch that is convenient to assemble on larger domains.
`CConv.implicit_near` allows even discontinuous reference points.
-/

public section
noncomputable section

open Set Filter Metric
open scoped ContDiff Topology

namespace OAI.MathematicalPhysics.NewtonianGravity

variable {E F G ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {k : ℕ∞ω} {l : Filter ι} {x : E} {y : F}
  {f : ι → E × F → G} {p : E × F → G}

/-- Local implicit graph of zeros: `g i` for `f i` and `q` for the limit `p`.
Centered at a limit solution `(x, y)`. -/
structure ImplicitConv (k : ℕ∞ω) (l : Filter ι) (x : E) (y : F)
    (f : ι → E × F → G) (p : E × F → G) (g : ι → E → F) (q : E → F) : Prop where
  conv : CConv k l x g q
  center : q x = y
  limit : ∀ᶠ a in 𝓝 x, p (a, q a) = 0
  solves : ∀ᶠ z in l ×ˢ 𝓝 x, f z.1 (z.2, g z.1 z.2) = 0
  unique_limit : ∀ᶠ z in 𝓝 (x, y), p z = 0 → z.2 = q z.1
  unique : ∀ᶠ z in l ×ˢ 𝓝 (x, y), f z.1 z.2 = 0 → z.2.2 = g z.1 z.2.1

/-! ### A local implicit-function chart

Common ingredient with the IFT with estimates. First use a contraction on
a whole ball to select the root, then apply the ordinary implicit function
theorem, whose domain may be much smaller, at the selected root.
-/

section Roots

variable {X A B : Type*} [PseudoMetricSpace X] [Zero A] [Zero B]

theorem rootNear_congr {p : X → A} {q : X → B} (x : X) (h : ∀ z, p z = 0 ↔ q z = 0) :
    rootNear p x = rootNear q x := by
  classical
  let pick (P : X → Prop) :=
    if h : ∃ y, P y ∧ ∀ z, P z → dist y x ≤ 2 * dist z x then h.choose else x
  exact congrArg pick (show (fun z => p z = 0) = (fun z => q z = 0)
    from funext fun z => propext (h z))

theorem rootNear_eq_of_unique {p : X → A} {y b a : X} {r : ℝ}
    (he : p a = 0) (hb : dist b y < r/8) (ha : dist a y < r/8)
    (hu : ∀ z ∈ closedBall y r, p z = 0 → z = a) :
    rootNear p b = a := by
  have small : dist a b < r/4 := by
    have h := dist_triangle a y b
    rw [dist_comm y b] at h
    linarith only [ha, hb, h]
  have hr : 0 < r := (div_pos_iff_of_pos_right (by norm_num : (0:ℝ) < 8)).mp
    (dist_nonneg.trans_lt hb)
  have hm (z : X) (h : dist z b ≤ 2 * dist a b) : z ∈ closedBall y r :=
    mem_closedBall.mpr ((dist_triangle z b y).trans (by linarith only [h, small, hb, hr]))
  unfold rootNear
  split
  · rename_i h
    exact hu _ (hm _ (h.choose_spec.2 _ he)) h.choose_spec.1
  · rename_i h
    refine (h ⟨a, he, fun z hz => ?_⟩).elim
    rcases le_total (dist z b) (dist a b) with h | h
    · rw [hu z (hm _ (h.trans (le_mul_of_one_le_left dist_nonneg one_le_two))) hz]
      exact le_mul_of_one_le_left dist_nonneg one_le_two
    · exact h.trans (le_mul_of_one_le_left dist_nonneg one_le_two)

end Roots

namespace ImplicitAux

open scoped FastNormed

open ContinuousLinearMap

/-- Spell CLM via normed-space instances for iterated CLM types. -/
abbrev Lin (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] := E →L[ℝ] F

/-- Vertical part of a linear map. -/
def vert : Lin (Lin (E × F) G) (Lin F G) :=
  (compL ℝ F (E × F) G).flip (.inr ..)

/-- Horizontal part of a linear map. -/
def hor : Lin (Lin (E × F) G) (Lin E G) :=
  (compL ℝ E (E × F) G).flip (.inl ..)

theorem hasFDeriv_vertical (h : DifferentiableAt ℝ p (x, y)) :
    HasFDerivAt (fun z => p (x, z)) (vert (fderiv ℝ p (x, y))) y :=
  h.hasFDerivAt.comp (f := fun z => (x, z)) y
    ((hasFDerivAt_const x y).prodMk (hasFDerivAt_id y))

/-- Formula in implicit differentiation. -/
@[expose] def blockSlope : (Lin (E × F) F) → E →L[ℝ] F :=
  fun D => -((vert D).inverse.comp (hor D))

theorem smooth_blockSlope [CompleteSpace F] {D : Lin (E × F) F}
    (h : (vert D).IsInvertible) : ContDiffAt ℝ k blockSlope D := by
  unfold blockSlope
  have a : ContDiffAt ℝ k (fun d => (vert d).inverse) D :=
    h.contDiffAt_map_inverse.comp D (vert (E := E) (F := F) (G := F)).contDiff.contDiffAt
  have b : ContDiffAt ℝ k (fun d => hor d) D := hor.contDiff.contDiffAt
  exact (a.clm_comp b).neg

/-- A condition on the vertical derivative. -/
def Regular (A : F →L[ℝ] F) : Prop :=
  ‖ContinuousLinearMap.id ℝ F - A‖ ≤ 1/2 ∧ A.IsInvertible

theorem regular_nhds [CompleteSpace F] :
    ∀ᶠ A in 𝓝 (ContinuousLinearMap.id ℝ F), Regular A := by
  have h : (ContinuousLinearMap.id ℝ F).IsInvertible := ⟨.refl _ _, rfl⟩
  refine ((eventually_mem_set.mpr (ball_mem_nhds _ one_half_pos)).and
    (eventually_mem_set.mpr (ContinuousLinearEquiv.isOpen.mem_nhds h))).mono
    fun A ha => ⟨?_, ha.2⟩
  rw [← dist_eq_norm, dist_comm]
  exact (mem_ball.mp ha.1).le

/-- Normalized implicit problem on a fiber. -/
structure Chart (k : ℕ∞ω) (p : E × F → F) (y : F) (r : ℝ) (x : E) : Prop where
  order : k ≠ 0
  pos : 0 < r
  center : ‖p (x, y)‖ < r/16
  smooth : ∀ z ∈ closedBall y r, ContDiffAt ℝ k p (x, z)
  reg : ∀ z ∈ closedBall y r, Regular (vert (fderiv ℝ p (x, z)))

/-- Local solution branch with control by residual (hence uniqueness). -/
structure RootData (k : ℕ∞ω) (p : E × F → F) (y : F) (r : ℝ) (g : E → F) (x : E) : Prop where
  smooth : ContDiffAt ℝ k g x
  solves : p (x, g x) = 0
  mem : g x ∈ ball y r
  err : ∀ z ∈ closedBall y r, dist (g x) z ≤ 2 * ‖p (x, z)‖
  invert : (vert (fderiv ℝ p (x, g x))).IsInvertible
  deriv : fderiv ℝ g x = blockSlope (fderiv ℝ p (x, g x))

variable {p : E × F → F} {r : ℝ} {g : E → F}

theorem RootData.unique (h : RootData k p y r g x)
    (z : F) (hz : z ∈ closedBall y r) (he : p (x, z) = 0) : z = g x := by
  have h := h.err z hz
  rw [he, norm_zero, mul_zero] at h
  exact (dist_le_zero.mp h).symm

open scoped NNReal

private def half : ℝ≥0 := ⟨1/2, one_half_pos.le⟩

private theorem Chart.lip (h : Chart k p y r x) :
    LipschitzOnWith half (fun z => z - p (x, z)) (closedBall y r) :=
  (convex_closedBall y r).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
    (fun z hz => ((hasFDerivAt_id z).sub
      (hasFDeriv_vertical ((h.smooth z hz).differentiableAt h.order))).hasFDerivWithinAt)
    (fun z hz => (h.reg z hz).1)

private theorem Chart.err (h : Chart k p y r x)
    {a z : F} (ha : a ∈ closedBall y r) (he : p (x, a) = 0) (hz : z ∈ closedBall y r) :
    dist a z ≤ 2 * ‖p (x, z)‖ := by
  have h₁ : dist (a - p (x, a)) (z - p (x, z)) ≤ (1/2:ℝ) * dist a z :=
    h.lip.dist_le_mul _ ha _ hz
  rw [he, sub_zero] at h₁
  have h₂ := dist_triangle a (z - p (x, z)) z
  rw [dist_comm (z - _) z, dist_eq_norm z (z - _), sub_sub_cancel] at h₂
  linarith only [h₁, h₂]

private theorem Chart.maps (h : Chart k p y r x) :
    MapsTo (fun z => z - p (x, z)) (closedBall y r) (closedBall y r) := by
  intro z hz
  refine mem_closedBall.mpr ((dist_triangle _ (y - p (x, y)) y).trans ?_)
  have hl : dist (z - p (x, z)) (y - p (x, y)) ≤ (1/2:ℝ) * r :=
    (h.lip.dist_le_mul _ hz _ (mem_closedBall_self h.pos.le)).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall.mp hz) one_half_pos.le)
  have hd : dist (y - p (x, y)) y < r/16 := by
    rw [dist_comm, dist_eq_norm, sub_sub_cancel]
    exact h.center
  linarith only [hl, hd, h.pos]

variable [CompleteSpace F]

private theorem Chart.root (h : Chart k p y r x) {b : F} (hb : dist b y < r/8) :
    let a := rootNear (fun z => p (x, z)) b
    p (x, a) = 0 ∧ a ∈ ball y r := by
  have hy := mem_closedBall_self (x := y) h.pos.le
  have hc : ContractingWith half (h.maps.restrict _ _ _) :=
    ⟨show (1/2:ℝ) < 1 from one_half_lt_one, fun z w => h.lip z.property w.property⟩
  obtain ⟨a, ha, hfix, _⟩ := hc.exists_fixedPoint' isClosed_closedBall.isComplete
    h.maps hy (edist_ne_top _ _)
  have he : p (x, a) = 0 := sub_eq_self.mp hfix
  have hd : dist a y < r/8 := by linarith only [h.err ha he hy, h.center]
  have hu (z : F) (hz : z ∈ closedBall y r) (he' : p (x, z) = 0) : z = a := by
    have hu := h.err ha he hz
    rw [he', norm_zero, mul_zero] at hu
    exact (dist_le_zero.mp hu).symm
  dsimp only
  rw [rootNear_eq_of_unique (p := fun z => p (x, z)) he hb hd hu]
  exact ⟨he, mem_ball.mpr (by linarith only [hd, h.pos])⟩

-- blockSlope formula
omit [CompleteSpace F] in
private theorem blockSlope_eq {D : Lin (E × F) F}
    (hi : (vert D).IsInvertible) (u : E) (v : F) (hv : D (u, v) = 0) :
    v = blockSlope D u := by
  have he : hor D u + vert D v = 0 := by
    change D (u, 0) + D (0, v) = 0
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add, hv]
  change v = -((vert D).inverse (hor D u))
  rw [← map_neg, neg_eq_of_add_eq_zero_right he, hi.inverse_apply_self]

variable [CompleteSpace E]

private theorem rootData_of_solution
    (hc : ∀ᶠ a in 𝓝 x, Chart k p y r a)
    (hg : ∀ᶠ a in 𝓝 x, p (a, g a) = 0 ∧ g a ∈ ball y r) :
    RootData k p y r g x := by
  have h := hc.self_of_nhds
  obtain ⟨he, hm⟩ := hg.self_of_nhds
  have hm' := ball_subset_closedBall hm
  have hi := (h.reg _ hm').2
  have hp := h.smooth _ hm'
  have hd := hp.differentiableAt h.order
  have hi' : (fderiv ℝ (fun z => p (x, z)) (g x)).IsInvertible := by
    rw [(hasFDeriv_vertical hd).fderiv]
    exact hi
  obtain ⟨u, ux, hu, hs, _⟩ := OAI.MathematicalPhysics.NewtonianGravity.exists_implicit hp h.order he hi'
  have hun : ∀ᶠ a in 𝓝 x, u a ∈ ball y r :=
    hu.continuousAt (isOpen_ball.mem_nhds (ux.symm ▸ hm))
  have hgu : g =ᶠ[𝓝 x] u := by
    filter_upwards [hc, hg, hun, hs] with a hc hg hun hs
    have he' := hc.err (ball_subset_closedBall hg.2) hg.1 (ball_subset_closedBall hun)
    rw [hs, norm_zero, mul_zero] at he'
    exact dist_le_zero.mp he'
  have smooth := hu.congr_of_eventuallyEq hgu
  refine ⟨smooth, he, hm, fun _ hz => h.err hm' he hz, hi, ?_⟩
  have hdg := hd.hasFDerivAt.comp (f := fun a => (a, g a)) x
    ((hasFDerivAt_id x).prodMk (smooth.differentiableAt h.order).hasFDerivAt)
  have hz := hdg.unique ((hasFDerivAt_const _ x).congr_of_eventuallyEq
    (hg.mono fun _ ha => ha.1))
  exact ContinuousLinearMap.ext fun v => blockSlope_eq hi _ _ (DFunLike.congr_fun hz v)

theorem rootData {b : E → F}
    (hc : ∀ᶠ a in 𝓝 x, Chart k p y r a)
    (hb : ∀ᶠ a in 𝓝 x, dist (b a) y < r/8) :
    RootData k p y r (fun a => rootNear (fun z => p (a, z)) (b a)) x :=
  rootData_of_solution hc ((hc.and hb).mono fun _ ha => ha.1.root ha.2)

end ImplicitAux

/-! ### Convergence of the selected roots

The local data suffice to bootstrap convergence by one derivative at a time.
Using pointwise convergence of derivatives in a fixed neighborhood handles
infinite smoothness without a countable intersection.
-/

open ImplicitAux

section
open scoped FastNormed

variable {p : E × F → F} {f : ι → E × F → F}
    {g : ι → E → F} {q : E → F} {r : ℝ}

private structure ConvData (k : ℕ∞ω) (l : Filter ι) (x : E) (y : F) (r : ℝ)
    (f : ι → E × F → F) (p : E × F → F) (g : ι → E → F) (q : E → F) : Prop where
  conv : CConv k l (x, q x) f p
  limit : ∀ᶠ a in 𝓝 x, RootData k p y r q a
  roots : ∀ᶠ z in l ×ˢ 𝓝 x, RootData k (f z.1) y r (g z.1) z.2

private theorem ConvData.eventually (h : ConvData k l x y r f p g q) :
    ∀ᶠ a in 𝓝 x, ConvData k l a y r f p g q := by
  obtain ⟨s, hs, hr⟩ := eventually_prod_uniform_right.mp h.roots
  have hq := h.limit.self_of_nhds.smooth.continuousAt
  filter_upwards [(continuousAt_id.prodMk hq).eventually h.conv.eventually,
    eventually_eventually_nhds.mpr h.limit, eventually_eventually_nhds.mpr hs]
    with a ha hl has
  exact ⟨ha, hl, eventually_prod_uniform_right.mpr ⟨s, has, hr⟩⟩

private theorem ConvData.value (h : ConvData k l x y r f p g q) :
    Tendsto (fun z => g z.1 z.2) (l ×ˢ 𝓝 x) (𝓝 (q x)) := by
  have hq := h.limit.self_of_nhds
  have ht : Tendsto (fun z => f z.1 (z.2, q x)) (l ×ˢ 𝓝 x) (𝓝 (p (x, q x))) :=
    h.conv.tendsto.comp (tendsto_fst.prodMk (tendsto_snd.prodMk_nhds tendsto_const_nhds))
  have hu := ht.norm.const_mul 2
  rw [hq.solves, norm_zero, mul_zero] at hu
  exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => dist_nonneg)
    (h.roots.mono fun _ hr => hr.err _ (ball_subset_closedBall hq.mem)) hu)

variable [FiniteDimensional ℝ E]

private theorem ConvData.zero (h : ConvData k l x y r f p g q) :
    CConv 0 l x g q := by
  refine CConv.of_pt (h.limit.mono fun _ h => h.smooth.of_le bot_le)
    (h.roots.mono fun _ h => h.smooth.of_le bot_le) (h.eventually.mono fun a h j hj => ?_)
  have hj0 : j = 0 := by simpa using hj
  subst j
  simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
  exact (continuousMultilinearCurryFin0 ℝ E F).symm.continuous.tendsto _ |>.comp h.value

variable [CompleteSpace F]

private theorem ConvData.deriv_step (h : ConvData k l x y r f p g q)
    (j : ℕ) (hj : (j : ℕ∞ω) + 1 ≤ k) (hg : CConv j l x g q) :
    CConv j l x (fun i => fderiv ℝ (g i)) (fderiv ℝ q) := by
  have hi := h.limit.self_of_nhds.invert
  have hD := (cConv_id.prodMk hg).post (h.conv.fderiv hj)
  have hs := hD.comp_left (q := blockSlope)
    ((smooth_blockSlope hi).eventually (by simp))
  exact hs.congr (h.roots.mono fun _ h => h.deriv)
    (h.limit.mono fun _ h => h.deriv)

private theorem ConvData.finite (h : ConvData k l x y r f p g q) (hk : k ≠ 0)
    (j : ℕ) (hj : j ≤ k) : CConv j l x g q := by
  induction j with
  | zero => rw [Nat.cast_zero]; exact h.zero
  | succ j ih =>
    have h' := ih ((Nat.cast_le.mpr (Nat.le_succ _)).trans hj)
    rw [Nat.cast_succ] at hj ⊢
    exact CConv.of_fderiv (by simp)
      (h.limit.mono fun _ h => h.smooth.differentiableAt hk)
      (h.roots.mono fun _ h => h.smooth.differentiableAt hk)
      h'.tendsto_center (h.deriv_step j hj h')

private theorem ConvData.converges (h : ConvData k l x y r f p g q) (hk : k ≠ 0) :
    CConv k l x g q :=
  CConv.of_pt (h.limit.mono fun _ h => h.smooth)
    (h.roots.mono fun _ h => h.smooth)
    (h.eventually.mono fun _ h j hj => (h.finite hk j hj).tendsto_iteratedFDeriv j le_rfl)

private theorem implicit_of_data (hk : k ≠ 0)
    (hf : CConv k l (x, y) f p) (he : p (x, y) = 0) (hr : 0 < r)
    (hp : ∀ᶠ a in 𝓝 x, RootData k p y r q a)
    (hg : ∀ᶠ z in l ×ˢ 𝓝 x, RootData k (f z.1) y r (g z.1) z.2) :
    ImplicitConv k l x y f p g q := by
  have hy := hp.self_of_nhds.unique y (mem_closedBall_self hr.le) he
  have conv : ConvData k l x y r f p g q := ⟨by rw [← hy]; exact hf, hp, hg⟩
  refine ⟨conv.converges hk, hy.symm, hp.mono fun _ h => h.solves,
    hg.mono fun _ h => h.solves, ?_, ?_⟩
  · exact ((continuousAt_fst.eventually hp).and (continuousAt_snd (closedBall_mem_nhds y hr))).mono
      fun _ h => h.1.unique _ h.2
  · exact (((tendsto_fst.prodMk (continuousAt_fst.tendsto.comp tendsto_snd)).eventually hg).and
      (tendsto_snd (continuousAt_snd (closedBall_mem_nhds y hr)))).mono
      fun _ h => h.1.unique _ h.2

end

/-! ### Normalized case -/

section
open scoped FastNormed

private theorem locally_slice {X : Type*} [TopologicalSpace X] {x : X}
    {P : ι × X → Prop} (h : ∀ᶠ z in l ×ˢ 𝓝 x, P z) :
    ∀ᶠ z in l ×ˢ 𝓝 x, ∀ᶠ a in 𝓝 z.2, P (z.1, a) := by
  obtain ⟨s, hs, hi⟩ := eventually_prod_uniform_right.mp h
  exact (hi.prod_mk (eventually_eventually_nhds.mpr hs)).mono fun _ hz =>
    mem_of_superset hz.2 fun _ ha => hz.1 _ ha

private theorem uniform_vertical {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    {x : X} {y : Y} {P : ι × X × Y → Prop}
    (h : ∀ᶠ z in l ×ˢ 𝓝 (x, y), P z) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ z in l ×ˢ 𝓝 x, ∀ b ∈ closedBall y r, P (z.1, z.2, b) := by
  rw [nhds_prod_eq] at h
  obtain ⟨s, hs, hi⟩ := eventually_prod_uniform_right.mp h
  obtain ⟨t, ht, hx⟩ := eventually_prod_uniform_right.mp (eventually_mem_set.mpr hs)
  obtain ⟨r, hr, ht'⟩ := Metric.mem_nhds_iff.mp ht
  exact (eventually_mem_set.mpr (Ioo_mem_nhdsGT hr)).mono fun _ h =>
    (hi.prod_mk hx).mono fun _ hz b hb =>
      hz.1 _ (hz.2 b (ht' ((mem_closedBall.mp hb).trans_lt h.2)))

variable {p : E × F → F} {f : ι → E × F → F} [CompleteSpace F]

private theorem uniform_roots [CompleteSpace E] {b : ι → E → F}
    (hf : CConv k l (x, y) f p) (hk : 1 ≤ k) (he : p (x, y) = 0)
    (hd : vert (fderiv ℝ p (x, y)) = .id ℝ F)
    (hb : Tendsto (fun z => b z.1 z.2) (l ×ˢ 𝓝 x) (𝓝 y)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ z in l ×ˢ 𝓝 x,
      RootData k (f z.1) y r (fun a => rootNear (fun v => f z.1 (a, v)) (b z.1 a)) z.2 := by
  have hd' := (hf.fderiv (k' := 0) (by rwa [zero_add])).tendsto
  have hv := (vert (E := E) (F := F) (G := F)).continuous.continuousAt.tendsto.comp hd'
  rw [hd] at hv
  have hall := hf.eventually_contDiffAt.and (hv.eventually regular_nhds)
  filter_upwards [uniform_vertical hall, self_mem_nhdsWithin] with r h hr
  change 0 < r at hr
  have ht : Tendsto (fun z => f z.1 (z.2, y)) (l ×ˢ 𝓝 x) (𝓝 0) := by
    rw [← he]
    exact hf.tendsto.comp (tendsto_fst.prodMk (tendsto_snd.prodMk_nhds tendsto_const_nhds))
  have hc : ∀ᶠ z in l ×ˢ 𝓝 x, Chart k (f z.1) y r z.2 :=
    (h.and ((Metric.tendsto_nhds.mp ht) (r/16) (by positivity))).mono fun _ hz =>
      ⟨(zero_lt_one.trans_le hk).ne', hr, (dist_zero_right _).symm.trans_lt hz.2,
        fun a ha => (hz.1 a ha).1, fun a ha => (hz.1 a ha).2⟩
  exact ((locally_slice hc).and
    (locally_slice (Metric.tendsto_nhds.mp hb (r/8) (by positivity)))).mono
    fun _ hz => rootData hz.1 hz.2

private theorem implicit_normalized [FiniteDimensional ℝ E] {b : ι → E → F} {c : E → F}
    (hf : CConv k l (x, y) f p) (hk : 1 ≤ k) (he : p (x, y) = 0)
    (hd : vert (fderiv ℝ p (x, y)) = .id ℝ F)
    (hb : Tendsto (fun z => b z.1 z.2) (l ×ˢ 𝓝 x) (𝓝 y))
    (hc : Tendsto c (𝓝 x) (𝓝 y)) :
    ImplicitConv k l x y f p
      (fun i a => rootNear (fun z => f i (a, z)) (b i a))
      (fun a => rootNear (fun z => p (a, z)) (c a)) := by
  have hp : CConv k (pure ()) (x, y) (fun _ => p) p :=
    cConv_fixed (hf.eventually.mono fun _ h => h.contDiffAt)
  have hp' := uniform_roots hp hk he hd (b := fun _ => c) (hc.comp tendsto_snd)
  obtain ⟨r, hr, hp, hf'⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and
    (hp'.and (uniform_roots hf hk he hd hb))).exists
  exact implicit_of_data (zero_lt_one.trans_le hk).ne' hf he hr
    ((tendsto_const_pure.prodMk tendsto_id).eventually hp) hf'

end

private theorem ImplicitConv.undo {g : ι → E → F} {q : E → F} (A : G →L[ℝ] F)
    (hA : ∀ z, A z = 0 ↔ z = 0)
    (h : ImplicitConv k l x y (fun i z => A (f i z)) (fun z => A (p z)) g q) :
    ImplicitConv k l x y f p g q :=
  ⟨h.conv, h.center, h.limit.mono fun _ hz => (hA _).mp hz,
   h.solves.mono fun _ hz => (hA _).mp hz,
   h.unique_limit.mono fun _ hz he => hz ((hA _).mpr he),
   h.unique.mono fun _ hz he => hz ((hA _).mpr he)⟩

private theorem rootNear_post {X : Type*} [PseudoMetricSpace X]
    (A : G →L[ℝ] F) (hA : ∀ z, A z = 0 ↔ z = 0) (p : X → G) (x : X) :
    rootNear (fun z => A (p z)) x = rootNear p x :=
  rootNear_congr x fun _ => hA _

/-! ### Implicit function theorem -/

variable [FiniteDimensional ℝ E] [CompleteSpace F] [CompleteSpace G]

-- Completeness of G is redundant under invertibility; kept for API stability.
set_option linter.unusedSectionVars false in
theorem CConv.implicit_near
    {b : ι → E → F} {c : E → F}
    (hf : CConv k l (x, y) f p) (hk : 1 ≤ k) (he : p (x, y) = 0)
    (hd : (fderiv ℝ (fun z => p (x, z)) y).IsInvertible)
    (hb : Tendsto (fun z => b z.1 z.2) (l ×ˢ 𝓝 x) (𝓝 y))
    (hc : Tendsto c (𝓝 x) (𝓝 y)) :
    ImplicitConv k l x y f p
      (fun i a => rootNear (fun z => f i (a, z)) (b i a))
      (fun a => rootNear (fun z => p (a, z)) (c a)) := by
  let D := fderiv ℝ (fun z => p (x, z)) y
  let A := D.inverse
  have hA (z : G) : A z = 0 ↔ z = 0 := by
    constructor
    · intro h
      have h' : D (A z) = z := hd.self_apply_inverse z
      rw [h, map_zero] at h'
      exact h'.symm
    · rintro rfl
      exact A.map_zero
  have hf' := hf.clm A
  have hk0 := (zero_lt_one.trans_le hk).ne'
  have hv : vert (fderiv ℝ (fun z => A (p z)) (x, y)) = .id ℝ F := by
    have hp := hasFDeriv_vertical (hf.contDiffAt.differentiableAt hk0)
    have hp' := hasFDeriv_vertical (hf'.contDiffAt.differentiableAt hk0)
    have hD : HasFDerivAt (fun z => p (x, z)) D y :=
      hp.differentiableAt.hasFDerivAt
    exact (hp'.unique (A.hasFDerivAt.comp y hD)).trans
      (ContinuousLinearMap.ext fun v => hd.inverse_apply_self v)
  have h := implicit_normalized hf' hk ((hA _).mpr he) hv hb hc
  simpa only [rootNear_post A hA] using ImplicitConv.undo A hA h

/-- Implicit function theorem with $C^k$ convergence. -/
theorem CConv.implicit
    (hf : CConv k l (x, y) f p) (hk : 1 ≤ k) (he : p (x, y) = 0)
    (hd : (fderiv ℝ (fun z => p (x, z)) y).IsInvertible) :
    ImplicitConv k l x y f p
      (fun i a => rootNear (fun z => f i (a, z)) y)
      (fun a => rootNear (fun z => p (a, z)) y) :=
  hf.implicit_near hk he hd tendsto_const_nhds tendsto_const_nhds

/-- Persistence of an implicit graph $q$. -/
theorem CConv.implicit_graph {q : E → F}
    (hf : CConv k l (x, q x) f p) (hk : 1 ≤ k) (hq : ContinuousAt q x)
    (he : ∀ᶠ a in 𝓝 x, p (a, q a) = 0)
    (hd : (fderiv ℝ (fun z => p (x, z)) (q x)).IsInvertible) :
    ImplicitConv k l x (q x) f p
      (fun i a => rootNear (fun z => f i (a, z)) (q a)) q := by
  let q' (a : E) := rootNear (fun z => p (a, z)) (q a)
  have h := hf.implicit_near hk he.self_of_nhds hd (b := fun _ => q)
    (hq.tendsto.comp tendsto_snd) hq.tendsto
  have heq : q =ᶠ[𝓝 x] q' :=
    (((continuousAt_id.prodMk hq).eventually h.unique_limit).and he).mono fun _ ha => ha.1 ha.2
  refine ⟨h.conv.congr (.of_forall fun _ => rfl) heq, rfl, he, h.solves, ?_, h.unique⟩
  exact (h.unique_limit.and (continuousAt_fst.eventually heq)).mono
    fun _ hz he' => (hz.1 he').trans hz.2.symm

end OAI.MathematicalPhysics.NewtonianGravity
