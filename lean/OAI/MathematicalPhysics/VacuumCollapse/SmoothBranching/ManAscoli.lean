module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNorm
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact

/-!
# Ascoli from local bounds on jets

In finite-dimensional normed spaces, eventual local bounds through order `k + 1`
give `TendsCAt k` to the pointwise limit on an ultrafilter. Likewise on any
nontrivial filter with local pointwise convergence already known.

* `TendsCAt.ascoli` for an ultrafilter.
* `TendsCAt.of_ultrafilter`: test convergence with ultrafilters.
* `TendsCAt.ascoli_of_pointwise`: upgrade local pointwise convergence.
* `TendsCOn.ascoli_seq`: get subsequential convergence.
* `tendsto_jnorm_sub`, `of_tendsto_jnorm_sub`: testing convergence by decay
  of pointwise jet norms of the differences.

The one spare derivative gives equicontinuity by mean value. Inducting on
`k`, identify the limit of derivatives by the uniform convergence theorem.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

open Filter Set
open scoped Topology ContDiff

universe u v
variable {I : Type*} {E : Type u} {F : Type v}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {k : ℕ} {f : I → E → F} {g : E → F} {x : E}

namespace Ascoli

variable {s : Set E} {B : ℝ} {p : Ultrafilter I}

private noncomputable abbrev ptLimit {X : Type*} [TopologicalSpace X] [Nonempty X]
    (p : Ultrafilter I) (f : I → E → X) : E → X :=
  fun y => limUnder (p : Filter I) (fun i => f i y)

-- The assertion on a convex open set, for induction with changing codomain.

private def Bounds (p : Ultrafilter I) (f : I → E → F)
    (s : Set E) (B : ℝ) (k : ℕ) : Prop :=
  ∀ᶠ i in (p : Filter I), ∀ y ∈ s, ContDiffAt ℝ (k + 1) (f i) y ∧
    jnorm (k + 1) (f i) y ≤ B

private def Assertion (p : Ultrafilter I) (s : Set E) (B : ℝ)
    (G : Type*) [NormedAddCommGroup G] [NormedSpace ℝ G] (k : ℕ) : Prop :=
  ∀ (f : I → E → G), Bounds p f s B k → TendsCOn k p f (ptLimit p f) s

private theorem Bounds.der (h : Bounds p f s B (k + 1)) :
    Bounds p (fun i => fderiv ℝ (f i)) s B k :=
  h.mono fun _ hi y hy =>
    ⟨(hi y hy).1.fderiv_right (by simp), jnorm_fderiv_le.trans (hi y hy).2⟩

private theorem Bounds.diff (h : Bounds p f s B k) (ho : IsOpen s) (hx : x ∈ s) :
    ∀ᶠ z in (p : Filter I) ×ˢ 𝓝 x, DifferentiableAt ℝ (f z.1) z.2 := by
  filter_upwards [tendsto_fst.eventually h,
    tendsto_snd.eventually (eventually_mem_set.mpr (ho.mem_nhds hx))] with z hi hy
  exact (hi _ hy).1.differentiableAt (by simp)

private theorem Bounds.lip (h : Bounds p f s B k) (hc : Convex ℝ s) :
    ∀ᶠ i in (p : Filter I), ∀ x ∈ s, ∀ y ∈ s, ‖f i y - f i x‖ ≤ B * ‖y - x‖ :=
  h.mono fun _ hi _ hx _ hy =>
    hc.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hi z hz).1.differentiableAt (by simp))
      (fun z hz => (fderiv_le_jnorm (Nat.succ_pos k)).trans (hi z hz).2) hx hy

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
private theorem tendsto_of_lip {q : Filter I} {y : I → E}
    {a b : I → F} {c : F} (hb : Tendsto b q (𝓝 c)) (hy : Tendsto y q (𝓝 x))
    (h : ∀ᶠ i in q, ‖a i - b i‖ ≤ B * ‖y i - x‖) :
    Tendsto a q (𝓝 c) := by
  have h' : Tendsto (fun i => a i - b i) q (𝓝 0) :=
    squeeze_zero_norm' h (by simpa only [sub_self, norm_zero, mul_zero] using
      (hy.sub_const x).norm.const_mul B)
  simpa only [sub_add_cancel, zero_add] using h'.add hb

variable [FiniteDimensional ℝ F]

private theorem Bounds.pointwise (h : Bounds p f s B k) (hx : x ∈ s) :
    Tendsto (fun i => f i x) (p : Filter I) (𝓝 (ptLimit p f x)) := by
  obtain ⟨y, -, hy⟩ := (isCompact_closedBall (0 : F) B).ultrafilter_le_nhds
    (p.map fun i => f i x) (le_principal_iff.mpr (h.mono fun i hi => by
      change f i x ∈ Metric.closedBall 0 B
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_le_jnorm ..).trans (hi x hx).2))
  have hy' : Tendsto (fun i => f i x) (p : Filter I) (𝓝 y) := hy
  rwa [ptLimit, hy'.limUnder_eq]

private theorem Bounds.cont (h : Bounds p f s B k)
    (ho : IsOpen s) (hc : Convex ℝ s) (hx : x ∈ s) :
    ContinuousAt (ptLimit p f) x := by
  refine tendsto_of_lip (B := B) tendsto_const_nhds tendsto_id ?_
  refine (eventually_mem_set.mpr (ho.mem_nhds hx)).mono fun y hy => ?_
  exact le_of_tendsto ((h.pointwise hy).sub (h.pointwise hx)).norm
    ((h.lip hc).mono fun i hi => hi x hx y hy)

private theorem Bounds.joint (h : Bounds p f s B k)
    (ho : IsOpen s) (hc : Convex ℝ s) (hx : x ∈ s) :
    Tendsto (fun z => f z.1 z.2) ((p : Filter I) ×ˢ 𝓝 x) (𝓝 (ptLimit p f x)) := by
  refine tendsto_of_lip (B := B) ((h.pointwise hx).comp tendsto_fst) tendsto_snd ?_
  filter_upwards [tendsto_fst.eventually (h.lip hc),
    tendsto_snd.eventually (eventually_mem_set.mpr (ho.mem_nhds hx))] with z hi hz
  exact hi _ hx _ hz

private theorem zero (ho : IsOpen s) (hc : Convex ℝ s) :
    Assertion p s B F 0 := by
  intro f h x hx
  exact TendsCAt.zero (h.joint ho hc hx)
    ((h.diff ho hx).mono fun _ hz => hz.continuousAt)
    ((eventually_mem_set.mpr (ho.mem_nhds hx)).mono fun _ hy => h.cont ho hc hy)

private theorem succ (ho : IsOpen s) (hc : Convex ℝ s)
    (ih : Assertion p s B (E →L[ℝ] F) k) :
    Assertion p s B F (k + 1) := by
  intro f h x hx
  let f' i := fderiv ℝ (f i)
  have hd := ih f' h.der
  have hder (y : E) (hy : y ∈ s) :
      ∀ᶠ z in (p : Filter I) ×ˢ 𝓝 y, HasFDerivAt (f z.1) (f' z.1 z.2) z.2 :=
    (h.diff ho hy).mono fun _ hz => hz.hasFDerivAt
  rw [Nat.cast_add, Nat.cast_one]
  refine TendsCAt.succ_of_hasFDerivAt (h.joint ho hc hx) (hder x hx) ?_ (hd x hx)
  refine (eventually_mem_set.mpr (ho.mem_nhds hx)).mono fun y hy =>
    hasFDerivAt_of_tendstoUniformlyOnFilter ?_ (hder y hy)
      ((eventually_mem_set.mpr (ho.mem_nhds hy)).mono fun _ hz => h.pointwise hz)
  rw [tendstoUniformlyOnFilter_iff_tendsto]
  exact (((hd y hy).contDiffAt.continuousAt.tendsto.comp tendsto_snd).prodMk_nhds
    (hd y hy).tendsto).mono_right (nhds_le_uniformity _)

private theorem main [FiniteDimensional ℝ E] (ho : IsOpen s) (hc : Convex ℝ s) :
    Assertion p s B F k := by
  -- The first derivative may change universe, later derivatives do not.
  have aux (n : ℕ) (G : Type (max u v)) [NormedAddCommGroup G] [NormedSpace ℝ G]
      [FiniteDimensional ℝ G] : Assertion p s B G n := by
    induction n generalizing G with
    | zero => exact zero ho hc
    | succ _ ih => exact succ ho hc (ih _)
  cases k with
  | zero => exact zero ho hc
  | succ _ => exact succ ho hc (aux _ _)

end Ascoli

public section
open Extensions

variable {n : ℕ∞ω} {l : Filter I}

/-- Test `TendsCAt` by passing to ultrafilters on the index set. -/
theorem TendsCAt.of_ultrafilter [NeBot l]
    (h : ∀ p : Ultrafilter I, (p : Filter I) ≤ l → TendsCAt n p f g x) :
    TendsCAt n l f g x := by
  have lift (p : Ultrafilter (I × E)) (hp : (p : Filter (I × E)) ≤ l ×ˢ 𝓝 x) :
      ∃ q : Ultrafilter I, TendsCAt n q f g x ∧
        (p : Filter (I × E)) ≤ (q : Filter I) ×ˢ 𝓝 x := by
    refine ⟨p.map Prod.fst, h _ (tendsto_fst.mono_left hp), tendsto_id'.mp ?_⟩
    exact Tendsto.prodMk (m₁ := Prod.fst) le_rfl (tendsto_snd.mono_left hp)
  refine ⟨(h _ (Ultrafilter.of_le _)).contDiffAt, fun hk hf => ?_, fun k hk => ?_⟩
  · refine mem_iff_ultrafilter.mpr fun p hp => ?_
    obtain ⟨_, hq, le⟩ := lift p hp
    exact le (hq.eventually_contDiffAt hk hf)
  · refine (tendsto_iff_ultrafilter ..).mpr fun p hp => ?_
    obtain ⟨_, hq, le⟩ := lift p hp
    exact (hq.tendsto_jet k hk).mono_left le

section
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {B : ℝ}

/-- One spare derivative gives local compactness. -/
theorem TendsCAt.ascoli {p : Ultrafilter I}
    (h : ∀ᶠ z in (p : Filter I) ×ˢ 𝓝 x,
      ContDiffAt ℝ (k + 1) (f z.1) z.2 ∧ jnorm (k + 1) (f z.1) z.2 ≤ B) :
    TendsCAt k p f (fun y => limUnder (p : Filter I) (fun i => f i y)) x := by
  obtain ⟨s, hs, t, ht, H⟩ := mem_prod_iff.mp h
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp ht
  have hb : Ascoli.Bounds p f (Metric.ball x r) B k :=
    (eventually_mem_set.mpr hs).mono fun i hi y hy =>
      H (a := (i, y)) ⟨hi, sub hy⟩
  exact Ascoli.main Metric.isOpen_ball (convex_ball _ _) f hb x (Metric.mem_ball_self hr)

/-- Ascoli when the pointwise limit is known around `x`. -/
theorem TendsCAt.ascoli_of_pointwise [NeBot l]
    (h : ∀ᶠ z in l ×ˢ 𝓝 x,
      ContDiffAt ℝ (k + 1) (f z.1) z.2 ∧ jnorm (k + 1) (f z.1) z.2 ≤ B)
    (hpt : ∀ᶠ y in 𝓝 x, Tendsto (fun i => f i y) l (𝓝 (g y))) :
    TendsCAt k l f g x :=
  .of_ultrafilter fun _ hp =>
    (TendsCAt.ascoli (h.filter_mono (prod_mono hp le_rfl))).congr
      (.of_forall fun _ => rfl) (hpt.mono fun _ hy => (hy.mono_left hp).limUnder_eq)

end

/-! ## TendsCAt via pointwise jet norms -/

theorem TendsCAt.tendsto_jnorm (h : TendsCAt n l f g x) (hk : k ≤ n) :
    Tendsto (fun z => jnorm k (f z.1) z.2) (l ×ˢ 𝓝 x) (𝓝 (jnorm k g x)) := by
  induction k with
  | zero => simp only [jnorm_zero]; exact h.tendsto.norm
  | succ k ih =>
      simp only [jnorm_succ]
      exact (ih ((Nat.cast_le.mpr k.le_succ).trans hk)).max (h.tendsto_jet _ hk).norm

private theorem norm_zero_limit : jnorm k (0 : E → F) x = 0 := by
  refine le_antisymm (jnorm_le_iff.mpr fun i hi => ?_) (jnorm_nonneg ..)
  rw [iteratedFDeriv_zero, Pi.zero_apply, norm_zero]

theorem TendsCAt.tendsto_jnorm_sub (h : TendsCAt n l f g x) (hk : k ≤ n) :
    Tendsto (fun z => jnorm k (f z.1 - g) z.2) (l ×ˢ 𝓝 x) (𝓝 0) := by
  have hh : TendsCAt n l (fun i => f i - g) (g - g) x :=
    h.sub h.contDiffAt.tendsCAt
  simpa only [sub_self, norm_zero_limit] using hh.tendsto_jnorm hk

theorem TendsCAt.of_tendsto_jnorm
    (hf : ∀ᶠ z in l ×ˢ 𝓝 x, ContDiffAt ℝ k (f z.1) z.2)
    (h : Tendsto (fun z => jnorm k (f z.1) z.2) (l ×ˢ 𝓝 x) (𝓝 0)) :
    TendsCAt k l f 0 x := by
  refine ⟨contDiffAt_const, fun hi _ => hf.mono fun _ hz => hz.of_le hi, fun i hi => ?_⟩
  rw [iteratedFDeriv_zero, Pi.zero_apply]
  exact squeeze_zero_norm' (.of_forall fun _ => iteratedFDeriv_le_jnorm (Nat.cast_le.mp hi)) h

theorem TendsCAt.of_tendsto_jnorm_sub
    (hg : ContDiffAt ℝ k g x)
    (hf : ∀ᶠ z in l ×ˢ 𝓝 x, ContDiffAt ℝ k (f z.1) z.2)
    (h : Tendsto (fun z => jnorm k (f z.1 - g) z.2) (l ×ˢ 𝓝 x) (𝓝 0)) :
    TendsCAt k l f g x := by
  have h' : TendsCAt k l (fun i => f i - g) 0 x :=
    .of_tendsto_jnorm
      (hf.mp ((tendsto_snd.eventually (hg.eventually (by simp))).mono fun _ hg' hf' =>
        hf'.sub hg')) h
  have hadd : TendsCAt k l (fun i => f i - g + g) (0 + g) x :=
    h'.add hg.tendsCAt
  simpa only [sub_add_cancel, zero_add] using hadd

variable {s : Set E}

theorem TendsCOn.tendsto_jnorm_sub (h : TendsCOn n l f g s)
    (hs : IsCompact s) (hk : k ≤ n) :
    Tendsto (fun z => jnorm k (f z.1 - g) z.2) (l ×ˢ 𝓝ˢ s) (𝓝 0) := by
  rw [hs.prod_nhdsSet_eq_biSup]
  simp only [tendsto_iSup]
  exact fun _ hx => (h _ hx).tendsto_jnorm_sub hk

theorem TendsCOn.jnorm_bounded (h : TendsCOn n l f g s)
    (hs : IsCompact s) (hk : k ≤ n) :
    ∃ C, ∀ᶠ z in l ×ˢ 𝓝ˢ s, jnorm k (f z.1) z.2 ≤ C :=
  hs.exists_uniform_le fun _ hx =>
    ⟨_, ((h _ hx).tendsto_jnorm hk).eventually_le_const (lt_add_one _)⟩

/-! ## Sequential version -/

open TopologicalSpace

variable {p : Filter ℕ} [NeBot p]

private theorem diagonal [Countable I] (hp : p ≤ atTop)
    (D : I → Set ℕ) :
    ∃ α : ℕ → ℕ, StrictMono α ∧ ∀ i, D i ∈ p → ∀ᶠ n in atTop, α n ∈ D i := by
  let q := ⨅ i : {i | D i ∈ p}, principal (D i)
  have hq : p ≤ q := le_iInf fun i => le_principal_iff.mpr i.2
  have hb : (q ⊓ map id atTop).NeBot :=
    NeBot.mono (inferInstance : p.NeBot) (le_inf hq (map_id.symm ▸ hp))
  obtain ⟨α, ha, ht⟩ := subseq_tendsto_of_neBot hb
  refine ⟨α, ha, fun i hi => ht (le_principal_iff.mp ?_)⟩
  exact iInf_le (fun j : {i | D i ∈ p} => principal (D j)) ⟨i, hi⟩

-- Preserve eventual joint control against countably many tests, around all points.

private theorem local_diagonal {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [Countable I] (hp : p ≤ atTop) (P : I → ℕ × X → Prop) :
    ∃ α : ℕ → ℕ, StrictMono α ∧ ∀ (x : X) (i : I),
      (∀ᶠ z in p ×ˢ 𝓝 x, P i z) →
      ∀ᶠ z in atTop ×ˢ 𝓝 x, P i (α z.1, z.2) := by
  obtain ⟨α, ha, ht⟩ := diagonal hp (fun j : I × countableBasis X =>
    {n | ∀ y ∈ j.2.val, P j.1 (n, y)})
  refine ⟨α, ha, fun x i h => ?_⟩
  obtain ⟨u, hu, v, hv, H⟩ := mem_prod_iff.mp h
  have basis := isBasis_countableBasis X
  obtain ⟨w, hw, hx, sub⟩ := basis.mem_nhds_iff.mp hv
  have hs := ht (i, ⟨w, hw⟩) (mem_of_superset hu fun n hn y hy =>
    H (a := (n, y)) ⟨hn, sub hy⟩)
  exact mem_prod_iff.mpr
    ⟨_, hs, w, (basis.isOpen hw).mem_nhds hx, fun _ hz => hz.1 _ hz.2⟩

variable {u : ℕ → E → F}

theorem TendsCOn.subseq [SecondCountableTopology E] (h : TendsCOn k p u g s)
    (hp : p ≤ atTop) :
    ∃ α : ℕ → ℕ, StrictMono α ∧ TendsCOn k atTop (fun i => u (α i)) g s := by
  let P (m : ℕ) (z : ℕ × E) := ContDiffAt ℝ k (u z.1) z.2 ∧
    dist (jnorm k (u z.1 - g) z.2) 0 < 1 / (m + 1 : ℝ)
  obtain ⟨α, ha, ht⟩ := local_diagonal hp P
  refine ⟨α, ha, fun x hx => ?_⟩
  have hv (m : ℕ) : ∀ᶠ z in atTop ×ˢ 𝓝 x, P m (α z.1, z.2) :=
    ht x m (((h x hx).eventually_contDiffAt le_rfl (by simp)).and
      (Metric.tendsto_nhds.mp ((h x hx).tendsto_jnorm_sub le_rfl) _ (by positivity)))
  refine .of_tendsto_jnorm_sub (h x hx).contDiffAt ((hv 0).mono fun _ hz => hz.1)
    (Metric.tendsto_nhds.mpr fun ε he => ?_)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt he
  exact (hv m).mono fun _ hz => hz.2.trans hm

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- Eventual local uniform bounds with one spare derivative give a subsequential
limit. No compactness assumption on the domain set is needed. -/
theorem TendsCOn.ascoli_seq
    (h : ∀ x ∈ s, ∃ B, ∀ᶠ z in atTop ×ˢ 𝓝 x,
      ContDiffAt ℝ (k + 1) (u z.1) z.2 ∧ jnorm (k + 1) (u z.1) z.2 ≤ B) :
    ∃ v, ∃ α : ℕ → ℕ, StrictMono α ∧ TendsCOn k atTop (fun i => u (α i)) v s := by
  let q : Ultrafilter ℕ := .of atTop
  have hq : (q : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  refine ⟨fun y => limUnder (q : Filter ℕ) (fun i => u i y), TendsCOn.subseq ?_ hq⟩
  intro x hx
  obtain ⟨B, hB⟩ := h x hx
  exact .ascoli (hB.filter_mono (prod_mono hq le_rfl))

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
