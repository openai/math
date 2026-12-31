module
public import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Local smooth convergence

Many arguments compare varying metrics/trajectories on compact windows in varying open
domains. This file provides composable pointwise tests for `C^n` convergence suitable for
this setting, using filters for the indexing (e.g., sequences, refining parameters).

Basic API for `TendsCAt`:
* `andThen` (composition), `prodMk`, `fderiv_right`;
* constructors `zero`, `succ`, `succ_of_hasFDerivAt`, `infty`;
* `of_le`, `congr`, `reindex`, `filter_mono`, `tendsto`, `tendsto_apply`.

For a fixed function, use `ContDiffAt.tendsCAt`. For varying constants with a specified
limit, use `tendsCAt_const`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

open Filter
open scoped Topology ContDiff

section

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {ι : Type*}

/-- Pointwise test for local `C^n` convergence from `f` to `g`.

For finite `n`, this says `g` is `C^n` around `x`, eventually the `f i` are `C^n` on a common
neighborhood of `x`, and `D^k (f i) y → D^k g x` as `(i,y)` tends jointly to `(l,x)`, through
order `n`. It need not imply convergence on any neighborhood of `x`: for that use the
pointwise test at each point of an open set.

Order `∞` means through each finite order (neighborhoods/thresholds may depend on the
order). The analytic order `ω` additionally requires analyticity, but no control on complex
extensions.
-/
structure TendsCAt (n : ℕ∞ω) (l : Filter ι) (f : ι → E → F) (g : E → F)
    (x : E) : Prop where
  contDiffAt : ContDiffAt ℝ n g x
  eventually_contDiffAt {k : ℕ∞ω} : k ≤ n → k ≠ ∞ →
    ∀ᶠ z in l ×ˢ 𝓝 x, ContDiffAt ℝ k (f z.1) z.2
  tendsto_jet : ∀ k : ℕ, k ≤ n →
    Tendsto (fun z => iteratedFDeriv ℝ k (f z.1) z.2) (l ×ˢ 𝓝 x)
      (𝓝 (iteratedFDeriv ℝ k g x))

variable {n m : ℕ∞ω} {l : Filter ι}
  {f : ι → E → F} {f₀ : E → F} {x : E}

lemma TendsCAt.of_le (h : TendsCAt n l f f₀ x) (hle : m ≤ n) :
    TendsCAt m l f f₀ x :=
  ⟨h.contDiffAt.of_le hle, fun hk => h.eventually_contDiffAt (hk.trans hle),
    fun _ hk => h.tendsto_jet _ (hk.trans hle)⟩

lemma Extensions.ContDiffAt.tendsCAt (h : ContDiffAt ℝ n f₀ x) :
    TendsCAt n l (fun _ => f₀) f₀ x :=
  ⟨h, fun hk hfin => tendsto_snd.eventually ((h.of_le hk).eventually hfin),
    fun _ hk => (h.continuousAt_iteratedFDeriv hk).tendsto.comp tendsto_snd⟩

lemma TendsCAt.tendsto (h : TendsCAt n l f f₀ x) :
    Tendsto (fun z => f z.1 z.2) (l ×ˢ 𝓝 x) (𝓝 (f₀ x)) := by
  have := (continuousMultilinearCurryFin0 ℝ E F).continuous.continuousAt.tendsto.comp
    (h.tendsto_jet 0 (by simp))
  simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_def,
    LinearIsometryEquiv.apply_symm_apply] using this

lemma TendsCAt.tendsto_apply {y : ι → E} (h : TendsCAt n l f f₀ x)
    (hy : Tendsto y l (𝓝 x)) :
    Tendsto (fun i => f i (y i)) l (𝓝 (f₀ x)) :=
  h.tendsto.comp (tendsto_id.prodMk hy)

private lemma tendsto_taylorComp {p : ι → FormalMultilinearSeries ℝ E F}
    {q : ι → FormalMultilinearSeries ℝ F G}
    {p₀ : FormalMultilinearSeries ℝ E F} {q₀ : FormalMultilinearSeries ℝ F G} {k : ℕ}
    (hp : ∀ j ≤ k, Tendsto (fun i => p i j) l (𝓝 (p₀ j)))
    (hq : ∀ j ≤ k, Tendsto (fun i => q i j) l (𝓝 (q₀ j))) :
    Tendsto (fun i => (q i).taylorComp (p i) k) l (𝓝 (q₀.taylorComp p₀ k)) := by
  refine tendsto_finsetSum _ (fun c _ => ?_)
  let B := c.compAlongOrderedFinpartitionL ℝ E F G
  have h : Tendsto (fun i => (q i c.length, fun j => p i (c.partSize j))) l
      (𝓝 (q₀ c.length, fun j => p₀ (c.partSize j))) :=
    (hq _ c.length_le).prodMk_nhds (tendsto_pi_nhds.mpr (fun j => hp _ (c.partSize_le j)))
  exact B.continuous_uncurry_of_multilinear.continuousAt.tendsto.comp h

/-- Composition, in order of evaluation. -/
@[elab_without_expected_type]
lemma TendsCAt.andThen {g : ι → F → G} {g₀ : F → G}
    (hf : TendsCAt n l f f₀ x) (hg : TendsCAt n l g g₀ (f₀ x)) :
    TendsCAt n l (fun i y => g i (f i y)) (fun y => g₀ (f₀ y)) x := by
  let L := l ×ˢ 𝓝 x
  have h : Tendsto (fun z => (z.1, f z.1 z.2)) L (l ×ˢ 𝓝 (f₀ x)) :=
    tendsto_fst.prodMk hf.tendsto
  refine ⟨hg.contDiffAt.comp x hf.contDiffAt, ?_, ?_⟩
  · intro k hk hfin
    filter_upwards [hf.eventually_contDiffAt hk hfin,
      h.eventually (hg.eventually_contDiffAt hk hfin)] with z h₁ h₂
    exact h₂.comp _ h₁
  · intro k hk
    change Tendsto (fun z => iteratedFDeriv ℝ k (g z.1 ∘ f z.1) z.2) L
      (𝓝 (iteratedFDeriv ℝ k (g₀ ∘ f₀) x))
    rw [iteratedFDeriv_comp hg.contDiffAt hf.contDiffAt hk]
    have le (j : ℕ) (hj : j ≤ k) : j ≤ n := (Nat.cast_le.mpr hj).trans hk
    let p (z : ι × E) := ftaylorSeries ℝ (f z.1) z.2
    let q (z : ι × E) := ftaylorSeries ℝ (g z.1) (f z.1 z.2)
    refine (tendsto_taylorComp (p := p) (q := q) (l := L)
      (fun j hj => hf.tendsto_jet j (le j hj))
      (fun j hj => (hg.tendsto_jet j (le j hj)).comp h)).congr' ?_
    filter_upwards [hf.eventually_contDiffAt hk (by simp),
      h.eventually (hg.eventually_contDiffAt hk (by simp))] with z h₁ h₂
    exact (iteratedFDeriv_comp h₂ h₁ le_rfl).symm

lemma TendsCAt.prodMk {g : ι → E → G} {g₀ : E → G}
    (hf : TendsCAt n l f f₀ x) (hg : TendsCAt n l g g₀ x) :
    TendsCAt n l (fun i y => (f i y, g i y)) (fun y => (f₀ y, g₀ y)) x := by
  refine ⟨hf.contDiffAt.prodMk hg.contDiffAt, ?_, ?_⟩
  · intro k hk hfin
    filter_upwards [hf.eventually_contDiffAt hk hfin, hg.eventually_contDiffAt hk hfin]
      with z h₁ h₂
    exact h₁.prodMk h₂
  · intro k hk
    rw [iteratedFDeriv_prodMk hf.contDiffAt hg.contDiffAt hk]
    let P := ContinuousMultilinearMap.prodL ℝ (fun _ : Fin k => E) F G
    have t := (hf.tendsto_jet _ hk).prodMk_nhds (hg.tendsto_jet _ hk)
    refine (P.continuous.continuousAt.tendsto.comp t).congr' ?_
    filter_upwards [hf.eventually_contDiffAt hk (by simp), hg.eventually_contDiffAt hk (by simp)]
      with z h₁ h₂
    exact (iteratedFDeriv_prodMk h₁ h₂ le_rfl).symm

lemma tendsCAt_const {c : ι → F} {c₀ : F} (h : Tendsto c l (𝓝 c₀)) :
    TendsCAt n l (fun i (_ : E) => c i) (fun _ => c₀) x := by
  refine ⟨contDiffAt_const, fun _ _ => .of_forall fun _ => contDiffAt_const, ?_⟩
  intro k _
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact (continuousMultilinearCurryFin0 ℝ E F).symm.continuous.continuousAt.tendsto.comp
      (h.comp tendsto_fst)
  · simp only [iteratedFDeriv_const_of_ne hk, Pi.zero_apply]
    exact tendsto_const_nhds

open Extensions

lemma tendsCAt_id : TendsCAt n l (fun _ y => y) (fun y => y) x :=
  contDiffAt_id.tendsCAt

lemma Extensions.Filter.Eventually.eventually_snd {X : Type*} [TopologicalSpace X] {a : X}
    {p : ι × X → Prop} (h : ∀ᶠ z in l ×ˢ 𝓝 a, p z) :
    ∀ᶠ z in l ×ˢ 𝓝 a, ∀ᶠ y in 𝓝 z.2, p (z.1, y) := by
  obtain ⟨u, hu, v, hv, huv⟩ := eventually_prod_iff.mp h
  exact eventually_prod_iff.mpr
    ⟨_, hu, _, eventually_eventually_nhds.mpr hv, fun {_} hi {_} hy => hy.mono (fun _ hv => huv hi hv)⟩

lemma TendsCAt.congr {g : ι → E → F} {g₀ : E → F}
    (hf : TendsCAt n l f f₀ x)
    (h : ∀ᶠ z in l ×ˢ 𝓝 x, f z.1 z.2 = g z.1 z.2)
    (h₀ : f₀ =ᶠ[𝓝 x] g₀) :
    TendsCAt n l g g₀ x := by
  have he : ∀ᶠ z in l ×ˢ 𝓝 x, f z.1 =ᶠ[𝓝 z.2] g z.1 := h.eventually_snd
  refine ⟨hf.contDiffAt.congr_of_eventuallyEq h₀.symm, ?_, ?_⟩
  · intro k hk hfin
    filter_upwards [he, hf.eventually_contDiffAt hk hfin] with _ he' hd
    exact hd.congr_of_eventuallyEq he'.symm
  · intro k hk
    rw [← (h₀.iteratedFDeriv ℝ k).eq_of_nhds]
    refine (hf.tendsto_jet _ hk).congr' (he.mono fun _ he' => ?_)
    exact (he'.iteratedFDeriv ℝ k).eq_of_nhds

lemma TendsCAt.reindex {ι' : Type*} {k : Filter ι'} {a : ι' → ι}
    (hf : TendsCAt n l f f₀ x) (ha : Tendsto a k l) :
    TendsCAt n k (fun i => f (a i)) f₀ x :=
  ⟨hf.contDiffAt,
    fun hk hfin => (ha.prodMap tendsto_id).eventually (hf.eventually_contDiffAt hk hfin),
    fun _ hk => (hf.tendsto_jet _ hk).comp (ha.prodMap tendsto_id)⟩

lemma TendsCAt.filter_mono {k : Filter ι}
    (hf : TendsCAt n l f f₀ x) (h : k ≤ l) : TendsCAt n k f f₀ x :=
  hf.reindex (tendsto_id.mono_left h)

/-- `TendsCAt` at each point. Takes full neighborhood germs (even at boundary points). -/
def TendsCOn (n : ℕ∞ω) (l : Filter ι) (f : ι → E → F) (g : E → F) (s : Set E) : Prop :=
  ∀ x ∈ s, TendsCAt n l f g x

lemma TendsCAt.fderiv_right (h : TendsCAt n l f f₀ x) (hm : m + 1 ≤ n) :
    TendsCAt m l (fun i => fderiv ℝ (f i)) (fderiv ℝ f₀) x := by
  refine ⟨h.contDiffAt.fderiv_right hm, ?_, ?_⟩
  · intro k hk hfin
    have hk' : k + 1 ≤ n := (add_le_add_left hk 1).trans hm
    have hfin' : k + 1 ≠ ∞ := by
      cases k with
      | top => simp
      | coe k => cases k <;> simp_all
    filter_upwards [h.eventually_contDiffAt hk' hfin'] with _ hz
    exact hz.fderiv_right le_rfl
  · intro k hk
    have hk' : (k.succ : ℕ∞ω) ≤ n := by
      rw [Nat.cast_succ]
      exact (add_le_add_left hk 1).trans hm
    have := (continuousMultilinearCurryRightEquiv' ℝ k E F).continuous.continuousAt.tendsto.comp
      (h.tendsto_jet k.succ hk')
    simpa only [iteratedFDeriv_succ_eq_comp_right, Function.comp_def,
      LinearIsometryEquiv.apply_symm_apply] using this

lemma TendsCAt.zero
    (ht : Tendsto (fun z => f z.1 z.2) (l ×ˢ 𝓝 x) (𝓝 (f₀ x)))
    (hf : ∀ᶠ z in l ×ˢ 𝓝 x, ContinuousAt (f z.1) z.2)
    (hf₀ : ∀ᶠ y in 𝓝 x, ContinuousAt f₀ y) :
    TendsCAt 0 l f f₀ x := by
  have aux (g : E → F) (y : E) (h : ∀ᶠ w in 𝓝 y, ContinuousAt g w) :
      ContDiffAt ℝ 0 g y :=
    contDiffAt_zero.mpr ⟨_, h, fun _ hw => ContinuousAt.continuousWithinAt hw⟩
  refine ⟨aux _ _ hf₀, ?_, ?_⟩
  · intro k hk _
    filter_upwards [hf.eventually_snd] with z hz
    exact (aux _ _ hz).of_le hk
  · intro k hk
    have : k = 0 := by simpa using hk
    subst k
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact (continuousMultilinearCurryFin0 ℝ E F).symm.continuous.continuousAt.tendsto.comp ht

lemma TendsCAt.succ {N : ℕ}
    (ht : Tendsto (fun z => f z.1 z.2) (l ×ˢ 𝓝 x) (𝓝 (f₀ x)))
    (hf : ∀ᶠ z in l ×ˢ 𝓝 x, DifferentiableAt ℝ (f z.1) z.2)
    (hf₀ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f₀ y)
    (hd : TendsCAt N l (fun i => fderiv ℝ (f i)) (fderiv ℝ f₀) x) :
    TendsCAt (N + 1) l f f₀ x := by
  have aux (g : E → F) (y : E) (h : ∀ᶠ w in 𝓝 y, DifferentiableAt ℝ g w)
      (hc : ContDiffAt ℝ N (fderiv ℝ g) y) : ContDiffAt ℝ (N + 1) g y :=
    contDiffAt_succ_iff_hasFDerivAt.mpr
      ⟨_, ⟨_, h, fun _ hw => DifferentiableAt.hasFDerivAt hw⟩, hc⟩
  refine ⟨aux _ _ hf₀ hd.contDiffAt, ?_, ?_⟩
  · intro k hk _
    filter_upwards [hf.eventually_snd, hd.eventually_contDiffAt le_rfl (by simp)] with z h hc
    exact (aux _ _ h hc).of_le hk
  · intro k hk
    cases k with
    | zero =>
      simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
      exact (continuousMultilinearCurryFin0 ℝ E F).symm.continuous.continuousAt.tendsto.comp ht
    | succ k =>
      have hk' : k + 1 ≤ N + 1 := by exact_mod_cast hk
      simp only [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
      exact (continuousMultilinearCurryRightEquiv' ℝ k E F).symm.continuous.continuousAt.tendsto.comp
        (hd.tendsto_jet k (Nat.cast_le.mpr (Nat.le_of_succ_le_succ hk')))

lemma TendsCAt.succ_of_hasFDerivAt {N : ℕ}
    {g : ι → E → E →L[ℝ] F} {g₀ : E → E →L[ℝ] F}
    (ht : Tendsto (fun z => f z.1 z.2) (l ×ˢ 𝓝 x) (𝓝 (f₀ x)))
    (hf : ∀ᶠ z in l ×ˢ 𝓝 x, HasFDerivAt (f z.1) (g z.1 z.2) z.2)
    (hf₀ : ∀ᶠ y in 𝓝 x, HasFDerivAt f₀ (g₀ y) y)
    (hd : TendsCAt N l g g₀ x) :
    TendsCAt (N + 1) l f f₀ x :=
  .succ ht (hf.mono fun _ h => h.differentiableAt) (hf₀.mono fun _ h => h.differentiableAt)
    (hd.congr (hf.mono fun _ h => h.fderiv.symm) (hf₀.mono fun _ h => h.fderiv.symm))

lemma TendsCAt.infty (h : ∀ N : ℕ, TendsCAt N l f f₀ x) :
    TendsCAt ∞ l f f₀ x := by
  refine ⟨contDiffAt_infty.mpr (fun N => (h N).contDiffAt), ?_,
    fun k _ => (h k).tendsto_jet k le_rfl⟩
  intro k hk hfin
  obtain ⟨N, rfl⟩ : ∃ N : ℕ, k = N := by
    cases k with
    | top => simp at hk
    | coe k =>
      cases k with
      | top => exact (hfin rfl).elim
      | coe N => exact ⟨N, rfl⟩
  exact (h N).eventually_contDiffAt le_rfl hfin

lemma TendsCAt.of_forall_nat (hn : n ≤ ∞)
    (h : ∀ N : ℕ, N ≤ n → TendsCAt N l f f₀ x) :
    TendsCAt n l f f₀ x := by
  cases n with
  | top => simp at hn
  | coe n =>
    cases n with
    | top => exact .infty fun N => h N (WithTop.coe_le_coe.mpr le_top)
    | coe N => exact h N le_rfl

lemma TendsCAt.of_forall_nat_min
    (h : ∀ N : ℕ, N ≤ n → TendsCAt N l f f₀ x) :
    TendsCAt (min n ∞) l f f₀ x :=
  of_forall_nat (min_le_right _ _) fun N hN => h N (le_min_iff.mp hN).1

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
