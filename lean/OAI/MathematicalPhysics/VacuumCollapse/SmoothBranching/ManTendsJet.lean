module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Convergence at the level of jets

In some optical arguments we only have control of high derivatives *at the
marked point*, not in a uniform neighborhood. Here `TendsJet` is a
pointwise counterpart to `TendsCAt`: convergence of values and all
derivatives through order n at a varying point.

Basic API:
* constructors `zero`, `succ`, `succ_of_hasFDerivAt`, `id`, `const`, `fixed`;
* `andThen` (composition), `pull` (cancel right along local diffeomorphism),
  `cancel` (cancel left along split immersion);
* `tendsto`, `prodMk`, `fderiv_right`, `congr` and other operations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

open Filter
open scoped Topology ContDiff

open Extensions

variable {E F G H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {ι : Type*}

/-- Convergence of jets at individual points. Does *not* require `x → x₀`. -/
structure TendsJet (n : ℕ) (l : Filter ι) (f : ι → E → F) (x : ι → E)
    (f₀ : E → F) (x₀ : E) : Prop where
  cd : ContDiffAt ℝ n f₀ x₀
  eventually_cd : ∀ᶠ i in l, ContDiffAt ℝ n (f i) (x i)
  iter : ∀ k ≤ n, Tendsto (fun i => iteratedFDeriv ℝ k (f i) (x i)) l
    (𝓝 (iteratedFDeriv ℝ k f₀ x₀))

variable {n m : ℕ} {l : Filter ι}
  {f : ι → E → F} {x : ι → E} {f₀ : E → F} {x₀ : E}

lemma TendsCAt.tendsJet (hf : TendsCAt n l f f₀ x₀) (hx : Tendsto x l (𝓝 x₀)) :
    TendsJet n l f x f₀ x₀ :=
  ⟨hf.contDiffAt, (tendsto_id.prodMk hx).eventually
    (hf.eventually_contDiffAt le_rfl (by simp)),
    fun _ hk => (hf.tendsto_jet _ (Nat.cast_le.mpr hk)).comp (tendsto_id.prodMk hx)⟩

lemma Extensions.ContDiffAt.tendsJet (hf : ContDiffAt ℝ n f₀ x₀)
    (hx : Tendsto x l (𝓝 x₀)) :
    TendsJet n l (fun _ => f₀) x f₀ x₀ :=
  hf.tendsCAt.tendsJet hx

namespace TendsJet

lemma of_le (hf : TendsJet n l f x f₀ x₀) (hm : m ≤ n) :
    TendsJet m l f x f₀ x₀ :=
  ⟨hf.cd.of_le (Nat.cast_le.mpr hm), hf.eventually_cd.mono fun _ h =>
    h.of_le (Nat.cast_le.mpr hm), fun _ hk => hf.iter _ (hk.trans hm)⟩

lemma reindex {ι' : Type*} {k : Filter ι'} {a : ι' → ι}
    (hf : TendsJet n l f x f₀ x₀) (ha : Tendsto a k l) :
    TendsJet n k (fun i => f (a i)) (fun i => x (a i)) f₀ x₀ :=
  ⟨hf.cd, ha.eventually hf.eventually_cd, fun _ hk => (hf.iter _ hk).comp ha⟩

lemma tendsto (hf : TendsJet n l f x f₀ x₀) :
    Tendsto (fun i => f i (x i)) l (𝓝 (f₀ x₀)) := by
  have := (continuousMultilinearCurryFin0 ℝ E F).continuous.continuousAt.tendsto.comp
    (hf.iter 0 (Nat.zero_le _))
  simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_def,
    LinearIsometryEquiv.apply_symm_apply] using this

lemma congr {g : ι → E → F} {g₀ : E → F}
    (hf : TendsJet n l f x f₀ x₀)
    (h : ∀ᶠ i in l, f i =ᶠ[𝓝 (x i)] g i) (h₀ : f₀ =ᶠ[𝓝 x₀] g₀) :
    TendsJet n l g x g₀ x₀ := by
  refine ⟨hf.cd.congr_of_eventuallyEq h₀.symm,
    (hf.eventually_cd.and h).mono fun _ hi => hi.1.congr_of_eventuallyEq hi.2.symm,
    fun k hk => ?_⟩
  rw [← (h₀.iteratedFDeriv ℝ k).eq_of_nhds]
  exact (hf.iter _ hk).congr' (h.mono fun _ hi => (hi.iteratedFDeriv ℝ k).eq_of_nhds)

lemma congr_point {y : ι → E} {y₀ : E} (hf : TendsJet n l f x f₀ x₀)
    (h : x =ᶠ[l] y) (h₀ : x₀ = y₀) :
    TendsJet n l f y f₀ y₀ := by
  subst y₀
  exact ⟨hf.cd, (hf.eventually_cd.and h).mono fun _ hi => hi.2 ▸ hi.1,
    fun _ hk => (hf.iter _ hk).congr' (h.mono fun _ hi => congrArg _ hi)⟩

lemma const {c : ι → F} {c₀ : F} (h : Tendsto c l (𝓝 c₀)) :
    TendsJet n l (fun i _ => c i) x (fun _ => c₀) x₀ := by
  refine ⟨contDiffAt_const, .of_forall (fun _ => contDiffAt_const), fun k _ => ?_⟩
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact (continuousMultilinearCurryFin0 ℝ E F).symm.continuous.continuousAt.tendsto.comp h
  · simp only [iteratedFDeriv_const_of_ne hk, Pi.zero_apply]
    exact tendsto_const_nhds

lemma fixed {c : F} : TendsJet n l (fun _ _ => c) x (fun _ => c) x₀ :=
  const tendsto_const_nhds

lemma id (hx : Tendsto x l (𝓝 x₀)) :
    TendsJet n l (fun _ y => y) x (fun y => y) x₀ :=
  contDiffAt_id.tendsJet hx

/-- Composition in order of evaluation, as `TendsCAt.andThen`. -/
@[elab_without_expected_type]
lemma andThen {g : ι → F → G} {g₀ : F → G}
    (hf : TendsJet n l f x f₀ x₀)
    (hg : TendsJet n l g (fun i => f i (x i)) g₀ (f₀ x₀)) :
    TendsJet n l (fun i y => g i (f i y)) x (fun y => g₀ (f₀ y)) x₀ := by
  have h := hg.eventually_cd.and hf.eventually_cd
  refine ⟨hg.cd.comp _ hf.cd, h.mono fun _ hi => hi.1.comp _ hi.2, fun k hk => ?_⟩
  change Tendsto _ _ (𝓝 (iteratedFDeriv ℝ k (g₀ ∘ f₀) x₀))
  have hk' := Nat.cast_le (α := ℕ∞ω) |>.mpr hk
  rw [iteratedFDeriv_comp hg.cd hf.cd hk']
  refine Tendsto.congr' (f₁ := fun i => (ftaylorSeries ℝ (g i) (f i (x i))).taylorComp
    (ftaylorSeries ℝ (f i) (x i)) k)
    (h.mono fun _ hi => (iteratedFDeriv_comp hi.1 hi.2 hk').symm) ?_
  refine tendsto_finsetSum _ (fun c _ => ?_)
  let B := c.compAlongOrderedFinpartitionL ℝ E F G
  have hf' : Tendsto (fun i j => iteratedFDeriv ℝ (c.partSize j) (f i) (x i)) l
      (𝓝 (fun j => iteratedFDeriv ℝ (c.partSize j) f₀ x₀)) :=
    tendsto_pi_nhds.mpr fun j => hf.iter _ ((c.partSize_le j).trans hk)
  exact B.continuous_uncurry_of_multilinear.continuousAt.tendsto.comp
    ((hg.iter _ (c.length_le.trans hk)).prodMk_nhds hf')

@[elab_without_expected_type]
lemma post {g : F → G} (hf : TendsJet n l f x f₀ x₀)
    (hg : ContDiffAt ℝ n g (f₀ x₀)) :
    TendsJet n l (fun i y => g (f i y)) x (fun y => g (f₀ y)) x₀ :=
  hf.andThen (hg.tendsJet hf.tendsto)

@[elab_without_expected_type]
lemma post_family {g : ι → F → G} {g₀ : F → G}
    (hf : TendsJet n l f x f₀ x₀) (hg : TendsCAt n l g g₀ (f₀ x₀)) :
    TendsJet n l (fun i y => g i (f i y)) x (fun y => g₀ (f₀ y)) x₀ :=
  hf.andThen (hg.tendsJet hf.tendsto)

lemma prodMk {g : ι → E → G} {g₀ : E → G}
    (hf : TendsJet n l f x f₀ x₀) (hg : TendsJet n l g x g₀ x₀) :
    TendsJet n l (fun i y => (f i y, g i y)) x (fun y => (f₀ y, g₀ y)) x₀ := by
  have h := hf.eventually_cd.and hg.eventually_cd
  refine ⟨hf.cd.prodMk hg.cd, h.mono fun _ hi => hi.1.prodMk hi.2, fun k hk => ?_⟩
  rw [iteratedFDeriv_prodMk hf.cd hg.cd (Nat.cast_le.mpr hk)]
  let P := ContinuousMultilinearMap.prodL ℝ (fun _ : Fin k => E) F G
  exact (P.continuous.continuousAt.tendsto.comp
    ((hf.iter _ hk).prodMk_nhds (hg.iter _ hk))).congr'
      (h.mono fun _ hi => (iteratedFDeriv_prodMk hi.1 hi.2 (Nat.cast_le.mpr hk)).symm)

lemma fst {f : ι → E → F × G} {f₀ : E → F × G} (h : TendsJet n l f x f₀ x₀) :
    TendsJet n l (fun i y => (f i y).1) x (fun y => (f₀ y).1) x₀ :=
  h.post contDiffAt_fst

lemma snd {f : ι → E → F × G} {f₀ : E → F × G} (h : TendsJet n l f x f₀ x₀) :
    TendsJet n l (fun i y => (f i y).2) x (fun y => (f₀ y).2) x₀ :=
  h.post contDiffAt_snd

lemma add {g : ι → E → F} {g₀ : E → F}
    (hf : TendsJet n l f x f₀ x₀) (hg : TendsJet n l g x g₀ x₀) :
    TendsJet n l (fun i y => f i y + g i y) x (fun y => f₀ y + g₀ y) x₀ :=
  (hf.prodMk hg).post (contDiffAt_fst.add contDiffAt_snd)

lemma neg (hf : TendsJet n l f x f₀ x₀) :
    TendsJet n l (fun i y => -f i y) x (fun y => -f₀ y) x₀ :=
  hf.post contDiffAt_id.neg

lemma sub {g : ι → E → F} {g₀ : E → F}
    (hf : TendsJet n l f x f₀ x₀) (hg : TendsJet n l g x g₀ x₀) :
    TendsJet n l (fun i y => f i y - g i y) x (fun y => f₀ y - g₀ y) x₀ :=
  (hf.prodMk hg).post (contDiffAt_fst.sub contDiffAt_snd)

section

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
  {a b : ι → E → A} {a₀ b₀ : E → A}

lemma mul (ha : TendsJet n l a x a₀ x₀) (hb : TendsJet n l b x b₀ x₀) :
    TendsJet n l (fun i y => a i y * b i y) x (fun y => a₀ y * b₀ y) x₀ :=
  (ha.prodMk hb).post (contDiffAt_fst.mul contDiffAt_snd)

lemma pow (ha : TendsJet n l a x a₀ x₀) (k : ℕ) :
    TendsJet n l (fun i y => a i y ^ k) x (fun y => a₀ y ^ k) x₀ :=
  ha.post (contDiffAt_id.pow k)

lemma smul [Module A F] [IsBoundedSMul A F] [IsScalarTower ℝ A F]
    (ha : TendsJet n l a x a₀ x₀) (hf : TendsJet n l f x f₀ x₀) :
    TendsJet n l (fun i y => a i y • f i y) x (fun y => a₀ y • f₀ y) x₀ :=
  (ha.prodMk hf).post (contDiffAt_fst.smul contDiffAt_snd)

end

section

variable {K : Type*} [NormedField K] [NormedAlgebra ℝ K]
  {a b : ι → E → K} {a₀ b₀ : E → K}

lemma inv (ha : TendsJet n l a x a₀ x₀) (hx : a₀ x₀ ≠ 0) :
    TendsJet n l (fun i y => (a i y)⁻¹) x (fun y => (a₀ y)⁻¹) x₀ :=
  ha.post (contDiffAt_id.inv hx)

lemma div (ha : TendsJet n l a x a₀ x₀) (hb : TendsJet n l b x b₀ x₀) (hx : b₀ x₀ ≠ 0) :
    TendsJet n l (fun i y => a i y / b i y) x (fun y => a₀ y / b₀ y) x₀ := by
  simp only [div_eq_mul_inv]
  exact ha.mul (hb.inv hx)

end

lemma clm (hf : TendsJet n l f x f₀ x₀) (L : F →L[ℝ] G) :
    TendsJet n l (fun i y => L (f i y)) x (fun y => L (f₀ y)) x₀ :=
  hf.post L.contDiff.contDiffAt

lemma clm_apply {L : ι → E → F →L[ℝ] G} {L₀ : E → F →L[ℝ] G}
    (hL : TendsJet n l L x L₀ x₀) (hf : TendsJet n l f x f₀ x₀) :
    TendsJet n l (fun i y => L i y (f i y)) x (fun y => L₀ y (f₀ y)) x₀ :=
  (hL.prodMk hf).post (contDiffAt_fst.clm_apply contDiffAt_snd)

lemma clm_comp {L : ι → E → G →L[ℝ] H} {L₀ : E → G →L[ℝ] H}
    {M : ι → E → F →L[ℝ] G} {M₀ : E → F →L[ℝ] G}
    (hL : TendsJet n l L x L₀ x₀) (hM : TendsJet n l M x M₀ x₀) :
    TendsJet n l (fun i y => (L i y).comp (M i y)) x (fun y => (L₀ y).comp (M₀ y)) x₀ :=
  (hL.prodMk hM).post (contDiffAt_fst.clm_comp contDiffAt_snd)

lemma sum {α : Type*} {f : α → ι → E → F} {f₀ : α → E → F} {s : Finset α}
    (hf : ∀ j ∈ s, TendsJet n l (f j) x (f₀ j) x₀) :
    TendsJet n l (fun i y => ∑ j ∈ s, f j i y) x (fun y => ∑ j ∈ s, f₀ j y) x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact fixed
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf j (by simp)).add (ih (fun _ hk => hf _ (by simp [hk])))

section

variable {α : Type*} [Fintype α] {Y : α → Type*}
  [∀ j, NormedAddCommGroup (Y j)] [∀ j, NormedSpace ℝ (Y j)]
  {g : ι → E → ∀ j, Y j} {g₀ : E → ∀ j, Y j}

lemma apply (h : TendsJet n l g x g₀ x₀) (j : α) :
    TendsJet n l (fun i y => g i y j) x (fun y => g₀ y j) x₀ :=
  h.clm (ContinuousLinearMap.proj j)

lemma pi (h : ∀ j, TendsJet n l (fun i y => g i y j) x (fun y => g₀ y j) x₀) :
    TendsJet n l g x g₀ x₀ := by
  classical
  have := sum (s := Finset.univ) (fun j _ => (h j).clm (ContinuousLinearMap.single ℝ Y j))
  simpa only [ContinuousLinearMap.single_apply, Finset.univ_sum_single] using this

end

/-! ### Differentiation -/

lemma fderiv_right (h : TendsJet n l f x f₀ x₀) (hm : m + 1 ≤ n) :
    TendsJet m l (fun i => fderiv ℝ (f i)) x (fderiv ℝ f₀) x₀ := by
  have hm' : (m : ℕ∞ω) + 1 ≤ n := by exact_mod_cast hm
  refine ⟨h.cd.fderiv_right hm', h.eventually_cd.mono fun _ hi => hi.fderiv_right hm',
    fun k hk => ?_⟩
  have := (continuousMultilinearCurryRightEquiv' ℝ k E F).continuous.continuousAt.tendsto.comp
    (h.iter k.succ ((Nat.add_le_add_right hk 1).trans hm))
  simpa only [iteratedFDeriv_succ_eq_comp_right, Function.comp_def,
    LinearIsometryEquiv.apply_symm_apply] using this

lemma tendsto_fderiv (h : TendsJet n l f x f₀ x₀) (hn : 1 ≤ n) :
    Tendsto (fun i => fderiv ℝ (f i) (x i)) l (𝓝 (fderiv ℝ f₀ x₀)) :=
  (h.fderiv_right (m := 0) hn).tendsto

private lemma iter_zero (ht : Tendsto (fun i => f i (x i)) l (𝓝 (f₀ x₀))) :
    Tendsto (fun i => iteratedFDeriv ℝ 0 (f i) (x i)) l (𝓝 (iteratedFDeriv ℝ 0 f₀ x₀)) :=
  (continuousMultilinearCurryFin0 ℝ E F).symm.continuous.continuousAt.tendsto.comp ht

lemma zero (ht : Tendsto (fun i => f i (x i)) l (𝓝 (f₀ x₀)))
    (hc : ∀ᶠ i in l, ContDiffAt ℝ 0 (f i) (x i)) (hc₀ : ContDiffAt ℝ 0 f₀ x₀) :
    TendsJet 0 l f x f₀ x₀ := by
  refine ⟨by simpa using hc₀, by simpa using hc, fun k hk => ?_⟩
  obtain rfl := Nat.eq_zero_of_le_zero hk
  exact iter_zero ht

lemma succ (ht : Tendsto (fun i => f i (x i)) l (𝓝 (f₀ x₀)))
    (hc : ∀ᶠ i in l, ContDiffAt ℝ (n + 1 : ℕ) (f i) (x i))
    (hc₀ : ContDiffAt ℝ (n + 1 : ℕ) f₀ x₀)
    (hd : TendsJet n l (fun i => fderiv ℝ (f i)) x (fderiv ℝ f₀) x₀) :
    TendsJet (n + 1) l f x f₀ x₀ := by
  refine ⟨hc₀, hc, fun k hk => ?_⟩
  cases k with
  | zero => exact iter_zero ht
  | succ k =>
    simp only [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
    exact (continuousMultilinearCurryRightEquiv' ℝ k E F).symm.continuous.continuousAt.tendsto.comp
      (hd.iter k (Nat.le_of_succ_le_succ hk))

lemma succ_of_hasFDerivAt {g : ι → E → E →L[ℝ] F} {g₀ : E → E →L[ℝ] F}
    (ht : Tendsto (fun i => f i (x i)) l (𝓝 (f₀ x₀)))
    (hc : ∀ᶠ i in l, ∀ᶠ y in 𝓝 (x i), HasFDerivAt (f i) (g i y) y)
    (hc₀ : ∀ᶠ y in 𝓝 x₀, HasFDerivAt f₀ (g₀ y) y)
    (hd : TendsJet n l g x g₀ x₀) :
    TendsJet (n + 1) l f x f₀ x₀ := by
  have aux {f : E → F} {g : E → E →L[ℝ] F} {x}
      (h : ∀ᶠ y in 𝓝 x, HasFDerivAt f (g y) y) (hd : ContDiffAt ℝ n g x) :
      ContDiffAt ℝ (n + 1 : ℕ) f x := by
    rw [Nat.cast_succ]
    exact contDiffAt_succ_iff_hasFDerivAt.mpr ⟨_, ⟨_, h, fun _ hy => hy⟩, hd⟩
  exact .succ ht ((hc.and hd.eventually_cd).mono fun _ hi => aux hi.1 hi.2)
    (aux hc₀ hd.cd) (hd.congr (hc.mono fun _ hi => hi.mono fun _ hy => hy.fderiv.symm)
      (hc₀.mono fun _ hy => hy.fderiv.symm))

/-! ### Cancellation -/

section

variable [CompleteSpace E]

lemma eventually_invertible (h : TendsJet n l f x f₀ x₀) (hn : 1 ≤ n)
    (hd : (fderiv ℝ f₀ x₀).IsInvertible) :
    ∀ᶠ i in l, (fderiv ℝ (f i) (x i)).IsInvertible :=
  (h.tendsto_fderiv hn).eventually (ContinuousLinearEquiv.isOpen.mem_nhds hd)

private lemma left_inverse_deriv {g₀ : F → E}
    (h : ContDiffAt ℝ n f₀ x₀) (hn : 1 ≤ n)
    (hd : (fderiv ℝ f₀ x₀).IsInvertible)
    (hg : ∀ᶠ y in 𝓝 x₀, g₀ (f₀ y) = y) :
    ∀ᶠ y in 𝓝 (f₀ x₀), HasFDerivAt g₀ (fderiv ℝ f₀ (g₀ y)).inverse y := by
  have hn' : (n : ℕ∞ω) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt hn)
  have he := (h.continuousAt_fderiv hn').eventually (ContinuousLinearEquiv.isOpen.mem_nhds hd)
  obtain ⟨_, hA⟩ := hd
  have hh := h.hasStrictFDerivAt hn'
  rw [← hA] at hh
  rw [← hh.map_nhds_eq_of_equiv, eventually_map]
  filter_upwards [h.eventually (by simp), he, eventually_eventually_nhds.mpr hg]
    with y hy hd hg
  obtain ⟨_, hB⟩ := hd
  have hh := hy.hasStrictFDerivAt hn'
  rw [← hB] at hh
  rw [hg.self_of_nhds, ← hB, ContinuousLinearMap.inverse_equiv]
  exact (hh.to_local_left_inverse hg).hasFDerivAt

/-- Invert given left-inverse germs. -/
lemma inverse {g : ι → F → E} {g₀ : F → E}
    (h : TendsJet n l f x f₀ x₀) (hn : 1 ≤ n) (hx : Tendsto x l (𝓝 x₀))
    (hd : (fderiv ℝ f₀ x₀).IsInvertible)
    (hg : ∀ᶠ i in l, ∀ᶠ y in 𝓝 (x i), g i (f i y) = y)
    (hg₀ : ∀ᶠ y in 𝓝 x₀, g₀ (f₀ y) = y) :
    TendsJet n l g (fun i => f i (x i)) g₀ (f₀ x₀) := by
  have xx : x =ᶠ[l] (fun i => g i (f i (x i))) := hg.mono fun _ hi => hi.self_of_nhds.symm
  have ht := hx.congr' xx
  rw [← hg₀.self_of_nhds] at ht
  have dg := ((h.eventually_cd.and (h.eventually_invertible hn hd)).and hg).mono
    fun _ hi => left_inverse_deriv hi.1.1 hn hi.1.2 hi.2
  have dg₀ := left_inverse_deriv h.cd hn hd hg₀
  suffices ∀ k ≤ n, TendsJet k l g (fun i => f i (x i)) g₀ (f₀ x₀) from this _ le_rfl
  intro k hk
  induction k with
  | zero =>
    have aux {g : F → E} {g' : F → F →L[ℝ] E} {y}
        (dg : ∀ᶠ z in 𝓝 y, HasFDerivAt g (g' z) z) :
        ContDiffAt ℝ 0 g y :=
      contDiffAt_zero.mpr ⟨_, dg, fun _ h => h.continuousAt.continuousWithinAt⟩
    exact .zero ht (dg.mono fun _ hi => aux hi) (aux dg₀)
  | succ k ih =>
    have hf := (h.fderiv_right hk).post hd.contDiffAt_map_inverse
    exact .succ_of_hasFDerivAt ht dg dg₀
      ((ih (Nat.le_of_succ_le hk)).andThen (hf.congr_point xx hg₀.self_of_nhds.symm))

/-- Existence and jet convergence of inverse germs. -/
lemma exists_inverse (h : TendsJet n l f x f₀ x₀) (hn : 1 ≤ n)
    (hx : Tendsto x l (𝓝 x₀)) (hd : (fderiv ℝ f₀ x₀).IsInvertible) :
    ∃ g g₀, TendsJet n l g (fun i => f i (x i)) g₀ (f₀ x₀) ∧
      (∀ᶠ i in l, ∀ᶠ y in 𝓝 (x i), g i (f i y) = y) ∧
      (∀ᶠ y in 𝓝 x₀, g₀ (f₀ y) = y) ∧
      (∀ᶠ i in l, ∀ᶠ y in 𝓝 (f i (x i)), f i (g i y) = y) ∧
      (∀ᶠ y in 𝓝 (f₀ x₀), f₀ (g₀ y) = y) := by
  have aux (f : E → F) (x) (hc : ContDiffAt ℝ n f x)
      (hd : (fderiv ℝ f x).IsInvertible) :
      ∃ g : F → E, (∀ᶠ y in 𝓝 x, g (f y) = y) ∧ (∀ᶠ y in 𝓝 (f x), f (g y) = y) := by
    obtain ⟨_, hA⟩ := hd
    have hh := hc.hasStrictFDerivAt (Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt hn))
    rw [← hA] at hh
    exact ⟨_, hh.eventually_left_inverse, hh.eventually_right_inverse⟩
  choose! inv hi using aux
  have h' := (h.eventually_cd.and (h.eventually_invertible hn hd)).mono
    fun _ hz => hi _ _ hz.1 hz.2
  have h₀ := hi _ _ h.cd hd
  rw [eventually_and] at h'
  exact ⟨fun i => inv (f i) (x i), _, h.inverse hn hx hd h'.1 h₀.1, h'.1, h₀.1, h'.2, h₀.2⟩

end

lemma move (h : TendsJet n l f x f₀ x₀) (y : ι → E) :
    TendsJet n l (fun i z => f i (z + (x i - y i))) y f₀ x₀ := by
  have he i : y i + (x i - y i) = x i := add_sub_cancel _ _
  refine ⟨h.cd, h.eventually_cd.mono fun i hi => ?_, fun k hk => ?_⟩
  · exact (show ContDiffAt ℝ n (f i) (y i + (x i - y i)) by rwa [he]).comp
      (y i) (contDiffAt_id.add contDiffAt_const)
  · simpa only [iteratedFDeriv_comp_add_right, he] using h.iter k hk

variable {g : ι → F → G} {g₀ : F → G}

/-- If `f` has invertible limiting derivative, convergence of `g ∘ f`
implies that of `g`. -/
lemma pull [CompleteSpace E] (hf : TendsJet n l f x f₀ x₀)
    (hn : 1 ≤ n) (hd : (fderiv ℝ f₀ x₀).IsInvertible)
    (h : TendsJet n l (fun i y => g i (f i y)) x (fun y => g₀ (f₀ y)) x₀) :
    TendsJet n l g (fun i => f i (x i)) g₀ (f₀ x₀) := by
  obtain ⟨_, _, ht, l, l₀, r, r₀⟩ :=
    (hf.move (fun _ => x₀)).exists_inverse hn tendsto_const_nhds hd
  simp only [add_sub_cancel] at ht r
  have ha := ht.andThen ((h.move (fun _ => x₀)).congr_point
    (l.mono fun _ hi => by simpa only [add_sub_cancel] using hi.self_of_nhds.symm)
    l₀.self_of_nhds.symm)
  exact ha.congr (r.mono fun i hi => hi.mono fun _ hy => congrArg (g i) hy)
    (r₀.mono fun _ hy => congrArg g₀ hy)

/-- Cancel left along a split immersion. Assumes point-continuity of the inner
functions and convergence of their values; no uniformity needed. -/
lemma cancel [CompleteSpace F]
    (hg : TendsJet n l g (fun i => f i (x i)) g₀ (f₀ x₀))
    (hn : 1 ≤ n)
    (hd : ∃ L : G →L[ℝ] F, (L.comp (fderiv ℝ g₀ (f₀ x₀))).IsInvertible)
    (hf : ∀ᶠ i in l, ContinuousAt (f i) (x i))
    (hf₀ : ContinuousAt f₀ x₀) (ht : Tendsto (fun i => f i (x i)) l (𝓝 (f₀ x₀)))
    (h : TendsJet n l (fun i y => g i (f i y)) x (fun y => g₀ (f₀ y)) x₀) :
    TendsJet n l f x f₀ x₀ := by
  obtain ⟨L, hd⟩ := hd
  have hg₀ := hg.cd.differentiableAt (Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt hn))
  rw [← (L.hasFDerivAt.comp _ hg₀.hasFDerivAt).fderiv] at hd
  obtain ⟨_, _, hi, hl, hl₀, -⟩ := (hg.clm L).exists_inverse hn ht hd
  exact ((h.clm L).andThen hi).congr ((hf.and hl).mono fun _ hz => hz.1.eventually hz.2)
    (hf₀.eventually hl₀)

end TendsJet

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
