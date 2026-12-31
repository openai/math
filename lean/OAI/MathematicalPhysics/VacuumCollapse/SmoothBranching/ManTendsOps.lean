module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Operations on locally converging functions

About the name `TendsCAt.andThen`: fixing the inner function first helps Lean infer
the point for the outer function. This file adds more rules and shorthands.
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
  {ι : Type*} {l : Filter ι} {n m : ℕ∞ω}
  {f : ι → E → F} {f₀ : E → F} {x : E}

lemma tendsCAt_fixed {c : F} : TendsCAt n l (fun _ _ => c) (fun _ => c) x :=
  contDiffAt_const.tendsCAt

lemma tendsCAt_fst {p : E × F} : TendsCAt n l (fun _ => Prod.fst) Prod.fst p :=
  contDiffAt_fst.tendsCAt

lemma tendsCAt_snd {p : E × F} : TendsCAt n l (fun _ => Prod.snd) Prod.snd p :=
  contDiffAt_snd.tendsCAt

namespace TendsCAt

@[elab_without_expected_type]
lemma post {g : F → G}
    (hf : TendsCAt n l f f₀ x) (hg : ContDiffAt ℝ n g (f₀ x)) :
    TendsCAt n l (fun i y => g (f i y)) (fun y => g (f₀ y)) x :=
  hf.andThen hg.tendsCAt

lemma fst {f : ι → E → F × G} {f₀ : E → F × G} (h : TendsCAt n l f f₀ x) :
    TendsCAt n l (fun i y => (f i y).1) (fun y => (f₀ y).1) x :=
  h.andThen tendsCAt_fst

lemma snd {f : ι → E → F × G} {f₀ : E → F × G} (h : TendsCAt n l f f₀ x) :
    TendsCAt n l (fun i y => (f i y).2) (fun y => (f₀ y).2) x :=
  h.andThen tendsCAt_snd

lemma fst' {y : G} (h : TendsCAt n l f f₀ x) :
    TendsCAt n l (fun i p => f i p.1) (fun p => f₀ p.1) (x, y) :=
  (tendsCAt_fst (p := (x, y))).andThen h

lemma snd' {y : G} (h : TendsCAt n l f f₀ x) :
    TendsCAt n l (fun i p => f i p.2) (fun p => f₀ p.2) (y, x) :=
  (tendsCAt_snd (p := (y, x))).andThen h

lemma add {g : ι → E → F} {g₀ : E → F}
    (hf : TendsCAt n l f f₀ x) (hg : TendsCAt n l g g₀ x) :
    TendsCAt n l (fun i y => f i y + g i y) (fun y => f₀ y + g₀ y) x :=
  (hf.prodMk hg).post (contDiffAt_fst.add contDiffAt_snd)

lemma neg (hf : TendsCAt n l f f₀ x) :
    TendsCAt n l (fun i y => -f i y) (fun y => -f₀ y) x :=
  hf.post contDiffAt_id.neg

lemma sub {g : ι → E → F} {g₀ : E → F}
    (hf : TendsCAt n l f f₀ x) (hg : TendsCAt n l g g₀ x) :
    TendsCAt n l (fun i y => f i y - g i y) (fun y => f₀ y - g₀ y) x :=
  (hf.prodMk hg).post (contDiffAt_fst.sub contDiffAt_snd)

section

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
  {a b : ι → E → A} {a₀ b₀ : E → A}

lemma mul (ha : TendsCAt n l a a₀ x) (hb : TendsCAt n l b b₀ x) :
    TendsCAt n l (fun i y => a i y * b i y) (fun y => a₀ y * b₀ y) x :=
  (ha.prodMk hb).post (contDiffAt_fst.mul contDiffAt_snd)

lemma pow (ha : TendsCAt n l a a₀ x) (k : ℕ) :
    TendsCAt n l (fun i y => a i y ^ k) (fun y => a₀ y ^ k) x :=
  ha.post (contDiffAt_id.pow k)

lemma smul [Module A F] [IsBoundedSMul A F] [IsScalarTower ℝ A F]
    (ha : TendsCAt n l a a₀ x) (hf : TendsCAt n l f f₀ x) :
    TendsCAt n l (fun i y => a i y • f i y) (fun y => a₀ y • f₀ y) x :=
  (ha.prodMk hf).post (contDiffAt_fst.smul contDiffAt_snd)

end

section

variable {K : Type*} [NormedField K] [NormedAlgebra ℝ K]
  {a b : ι → E → K} {a₀ b₀ : E → K}

lemma inv (ha : TendsCAt n l a a₀ x) (hx : a₀ x ≠ 0) :
    TendsCAt n l (fun i y => (a i y)⁻¹) (fun y => (a₀ y)⁻¹) x :=
  ha.post (contDiffAt_id.inv hx)

lemma div (ha : TendsCAt n l a a₀ x) (hb : TendsCAt n l b b₀ x) (hx : b₀ x ≠ 0) :
    TendsCAt n l (fun i y => a i y / b i y) (fun y => a₀ y / b₀ y) x := by
  simp only [div_eq_mul_inv]
  exact ha.mul (hb.inv hx)

end

lemma clm (hf : TendsCAt n l f f₀ x) (L : F →L[ℝ] G) :
    TendsCAt n l (fun i y => L (f i y)) (fun y => L (f₀ y)) x :=
  hf.post L.contDiff.contDiffAt

lemma clm_apply {L : ι → E → F →L[ℝ] G} {L₀ : E → F →L[ℝ] G}
    (hL : TendsCAt n l L L₀ x) (hf : TendsCAt n l f f₀ x) :
    TendsCAt n l (fun i y => L i y (f i y)) (fun y => L₀ y (f₀ y)) x :=
  (hL.prodMk hf).post (contDiffAt_fst.clm_apply contDiffAt_snd)

lemma clm_comp {L : ι → E → G →L[ℝ] H} {L₀ : E → G →L[ℝ] H}
    {M : ι → E → F →L[ℝ] G} {M₀ : E → F →L[ℝ] G}
    (hL : TendsCAt n l L L₀ x) (hM : TendsCAt n l M M₀ x) :
    TendsCAt n l (fun i y => (L i y).comp (M i y)) (fun y => (L₀ y).comp (M₀ y)) x :=
  (hL.prodMk hM).post (contDiffAt_fst.clm_comp contDiffAt_snd)

lemma sum {α : Type*} {f : α → ι → E → F} {f₀ : α → E → F} {s : Finset α}
    (hf : ∀ j ∈ s, TendsCAt n l (f j) (f₀ j) x) :
    TendsCAt n l (fun i y => ∑ j ∈ s, f j i y) (fun y => ∑ j ∈ s, f₀ j y) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact tendsCAt_fixed
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf j (by simp)).add (ih (fun _ hk => hf _ (by simp [hk])))

section

variable {α : Type*} [Fintype α] {Y : α → Type*}
  [∀ j, NormedAddCommGroup (Y j)] [∀ j, NormedSpace ℝ (Y j)]
  {g : ι → E → ∀ j, Y j} {g₀ : E → ∀ j, Y j}

lemma apply (h : TendsCAt n l g g₀ x) (j : α) :
    TendsCAt n l (fun i y => g i y j) (fun y => g₀ y j) x :=
  h.clm (ContinuousLinearMap.proj j)

lemma pi (h : ∀ j, TendsCAt n l (fun i y => g i y j) (fun y => g₀ y j) x) :
    TendsCAt n l g g₀ x := by
  classical
  have := sum (s := Finset.univ) (fun j _ => (h j).clm (ContinuousLinearMap.single ℝ Y j))
  simpa only [ContinuousLinearMap.single_apply, Finset.univ_sum_single] using this

end

lemma eventually_continuousAt (h : TendsCAt n l f f₀ x) :
    ∀ᶠ z in l ×ˢ 𝓝 x, ContinuousAt (f z.1) z.2 :=
  (h.eventually_contDiffAt (k := 0) (by simp) (by simp)).mono fun _ hd => hd.continuousAt

lemma eventually_continuousAt₀ (h : TendsCAt n l f f₀ x) :
    ∀ᶠ y in 𝓝 x, ContinuousAt f₀ y :=
  ((h.contDiffAt.of_le (m := 0) (by simp)).eventually (by simp)).mono
    fun _ hd => hd.continuousAt

lemma eventually_differentiableAt (h : TendsCAt n l f f₀ x) (hn : 1 ≤ n) :
    ∀ᶠ z in l ×ˢ 𝓝 x, DifferentiableAt ℝ (f z.1) z.2 :=
  (h.eventually_contDiffAt hn (by simp)).mono fun _ hd => hd.differentiableAt_one

lemma eventually_differentiableAt₀ (h : TendsCAt n l f f₀ x) (hn : 1 ≤ n) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f₀ y :=
  ((h.contDiffAt.of_le hn).eventually (by simp)).mono fun _ hd => hd.differentiableAt_one

lemma tendsto_fderiv (h : TendsCAt n l f f₀ x) (hn : 1 ≤ n) :
    Tendsto (fun z => fderiv ℝ (f z.1) z.2) (l ×ˢ 𝓝 x) (𝓝 (fderiv ℝ f₀ x)) :=
  (h.fderiv_right (m := 0) (by simpa using hn)).tendsto

lemma iteratedFDeriv_right {k : ℕ} (h : TendsCAt n l f f₀ x) (hm : m + k ≤ n) :
    TendsCAt m l (fun i => iteratedFDeriv ℝ k (f i)) (iteratedFDeriv ℝ k f₀) x := by
  induction k generalizing m with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp]
    exact (h.of_le (by simpa using hm)).post
      (continuousMultilinearCurryFin0 ℝ E F).symm.contDiff.contDiffAt
  | succ k ih =>
    simp only [iteratedFDeriv_succ_eq_comp_left]
    have hk : m + 1 + k ≤ n := by
      rw [add_assoc, add_comm 1]
      rwa [Nat.cast_succ] at hm
    exact ((ih hk).fderiv_right le_rfl).post
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin k.succ => E) F).symm.contDiff.contDiffAt

lemma deriv_right {f : ι → ℝ → F} {f₀ : ℝ → F} {x : ℝ}
    (h : TendsCAt n l f f₀ x) (hm : m + 1 ≤ n) :
    TendsCAt m l (fun i => deriv (f i)) (deriv f₀) x :=
  (h.fderiv_right hm).clm_apply (tendsCAt_fixed (c := (1 : ℝ)))

end TendsCAt

section

variable {g : ι → E × F → G} {g₀ : E × F → G} {p : E × F}

lemma fderiv_slice1 (h : DifferentiableAt ℝ g₀ p) :
    fderiv ℝ (fun y => g₀ (y, p.2)) p.1 =
      (fderiv ℝ g₀ p).comp (ContinuousLinearMap.inl ℝ E F) :=
  (h.hasFDerivAt.comp (f := fun y => (y, p.2)) p.1 (hasFDerivAt_prodMk_left p.1 p.2)).fderiv

lemma TendsCAt.fderiv1 (h : TendsCAt n l g g₀ p) (hm : m + 1 ≤ n) :
    TendsCAt m l (fun i q => fderiv ℝ (fun y => g i (y, q.2)) q.1)
      (fun q => fderiv ℝ (fun y => g₀ (y, q.2)) q.1) p := by
  have hn : 1 ≤ n := le_add_self.trans hm
  exact ((h.fderiv_right hm).clm_comp (tendsCAt_fixed
    (c := ContinuousLinearMap.inl ℝ E F))).congr
      ((h.eventually_differentiableAt hn).mono fun _ hd => (fderiv_slice1 hd).symm)
      ((h.eventually_differentiableAt₀ hn).mono fun _ hd => (fderiv_slice1 hd).symm)

lemma fderiv_slice2 (h : DifferentiableAt ℝ g₀ p) :
    fderiv ℝ (fun y => g₀ (p.1, y)) p.2 =
      (fderiv ℝ g₀ p).comp (ContinuousLinearMap.inr ℝ E F) :=
  (h.hasFDerivAt.comp (f := fun y => (p.1, y)) p.2 (hasFDerivAt_prodMk_right p.1 p.2)).fderiv

lemma TendsCAt.fderiv2 (h : TendsCAt n l g g₀ p) (hm : m + 1 ≤ n) :
    TendsCAt m l (fun i q => fderiv ℝ (fun y => g i (q.1, y)) q.2)
      (fun q => fderiv ℝ (fun y => g₀ (q.1, y)) q.2) p := by
  have hn : 1 ≤ n := le_add_self.trans hm
  exact ((h.fderiv_right hm).clm_comp (tendsCAt_fixed
    (c := ContinuousLinearMap.inr ℝ E F))).congr
      ((h.eventually_differentiableAt hn).mono fun _ hd => (fderiv_slice2 hd).symm)
      ((h.eventually_differentiableAt₀ hn).mono fun _ hd => (fderiv_slice2 hd).symm)

end

namespace TendsCOn

variable {s : Set E}

lemma congr {g : ι → E → F} {g₀ : E → F}
    (hf : TendsCOn n l f f₀ s)
    (h : ∀ x ∈ s, ∀ᶠ z in l ×ˢ 𝓝 x, f z.1 z.2 = g z.1 z.2)
    (h₀ : ∀ x ∈ s, f₀ =ᶠ[𝓝 x] g₀) :
    TendsCOn n l g g₀ s :=
  fun x hx => (hf x hx).congr (h x hx) (h₀ x hx)

@[elab_without_expected_type]
lemma andThen {g : ι → F → G} {g₀ : F → G} {t : Set F}
    (hf : TendsCOn n l f f₀ s) (hg : TendsCOn n l g g₀ t)
    (h : Set.MapsTo f₀ s t) :
    TendsCOn n l (fun i y => g i (f i y)) (fun y => g₀ (f₀ y)) s :=
  fun x hx => (hf x hx).andThen (hg _ (h hx))

lemma add {g : ι → E → F} {g₀ : E → F}
    (hf : TendsCOn n l f f₀ s) (hg : TendsCOn n l g g₀ s) :
    TendsCOn n l (fun i y => f i y + g i y) (fun y => f₀ y + g₀ y) s :=
  fun x hx => (hf x hx).add (hg x hx)

lemma sub {g : ι → E → F} {g₀ : E → F}
    (hf : TendsCOn n l f f₀ s) (hg : TendsCOn n l g g₀ s) :
    TendsCOn n l (fun i y => f i y - g i y) (fun y => f₀ y - g₀ y) s :=
  fun x hx => (hf x hx).sub (hg x hx)

end TendsCOn

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
