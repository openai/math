module

public import OAI.NumberTheory.Langlands.Euler.Norm
public import OAI.NumberTheory.Langlands.Euler.Determining
public import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Convergence and sampling of Euler polynomials

Work at bounded degree to benefit from finite-dimensionality. Pointwise convergence
on a determining set implies coefficient convergence; evaluations then converge even
at moving points.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Euler

open MvPolynomial Filter
open scoped CoeffNorm Topology

variable {k σ : Type*} [Finite σ]

lemma finite_frames [Field k] {E ι : Type*} [AddCommGroup E] [Module k E]
    [Module.Finite k E] (f : ι → E →ₗ[k] k)
    (h : ∀ x, (∀ i, f i x = 0) → x = 0) :
    ∃ (s : Finset ι) (g : (s → k) →ₗ[k] E), ∀ x, g (fun i ↦ f i x) = x := by
  classical
  let F (s : Finset ι) : E →ₗ[k] (s → k) := LinearMap.pi fun i ↦ f i
  let K s := LinearMap.ker (F s)
  obtain ⟨s, _, hs⟩ := (measure (fun s ↦ Module.finrank k (K s))).wf.has_min
    Set.univ Set.univ_nonempty
  refine ⟨s, (F s).leftInverse, fun x ↦ LinearMap.leftInverse_apply_of_inj (f := F s) ?_ x⟩
  rw [LinearMap.ker_eq_bot']
  intro y hy
  refine h y fun i ↦ ?_
  have he : K (insert i s) = K s := by
    refine Submodule.eq_of_le_of_finrank_le ?_ (le_of_not_gt (hs _ (Set.mem_univ _)))
    intro z hz
    change F _ z = 0 at hz
    change F _ z = 0
    exact _root_.funext fun j ↦ congrFun hz ⟨j, Finset.mem_insert_of_mem j.property⟩
  have : y ∈ K (insert i s) := he.symm ▸ (show y ∈ K s from hy)
  exact congrFun (show F _ y = 0 from this) ⟨i, Finset.mem_insert_self ..⟩

theorem Determining.reconstruct [Field k] {S : Set (σ → k)} (hS : Determining S) (d : ℕ) :
    ∃ (s : Finset S) (g : (s → k) →ₗ[k] MvPolynomial σ k),
      ∀ p : MvPolynomial σ k, p.totalDegree ≤ d →
        g (fun x ↦ eval x.val.val p) = p := by
  let E := restrictTotalDegree σ k d
  let f (x : S) : E →ₗ[k] k := (aeval x.val).toLinearMap.comp E.subtype
  have ef (x : S) (p : E) : f x p = eval x.val p.val := by
    rw [← aeval_eq_eval]
    rfl
  have sep (p : E) (hp : ∀ x, f x p = 0) : p = 0 :=
    Subtype.ext (hS (fun x hx ↦ (ef ⟨x, hx⟩ p).symm.trans (hp _)))
  obtain ⟨s, g, hg⟩ := finite_frames f sep
  refine ⟨s, E.subtype.comp g, fun p hp ↦ ?_⟩
  let q : E := ⟨p, (mem_restrictTotalDegree ..).mpr hp⟩
  have := hg q
  simp only [ef] at this
  exact congrArg Subtype.val this

variable [NontriviallyNormedField k] [CompleteSpace k]
variable {S : Set (σ → k)} {p : MvPolynomial σ k} {d : ℕ}

theorem Determining.norm_le_samples (hS : Determining S) (d : ℕ) :
    ∃ (s : Finset (σ → k)), (↑s : Set _) ⊆ S ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ (p : MvPolynomial σ k), p.totalDegree ≤ d → ∀ M : ℝ, 0 ≤ M →
        (∀ x ∈ s, ‖eval x p‖ ≤ M) → ‖p‖ ≤ C * M := by
  classical
  obtain ⟨s, g, hg⟩ := hS.reconstruct d
  let G := LinearMap.toContinuousLinearMap g
  refine ⟨s.image Subtype.val, ?_, ‖G‖, norm_nonneg _, fun p hp M hM hb ↦ ?_⟩
  · intro x hx
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hx
    exact x.property
  · rw [← hg p hp]
    exact (G.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((pi_norm_le_iff_of_nonneg hM).mpr fun x ↦ hb _ (Finset.mem_image_of_mem _ x.property))
      (norm_nonneg _))

variable {ι : Type*} {l : Filter ι} {P : ι → MvPolynomial σ k}

lemma isClosed_degree (d : ℕ) :
    IsClosed {p : MvPolynomial σ k | p.totalDegree ≤ d} := by
  simpa only [← SetLike.setOfPred_mem_eq, mem_restrictTotalDegree] using
    (restrictTotalDegree σ k d).closed_of_finiteDimensional

lemma totalDegree_limit [l.NeBot] (hd : ∀ᶠ i in l, (P i).totalDegree ≤ d)
    (hp : Tendsto P l (𝓝 p)) : p.totalDegree ≤ d :=
  (isClosed_degree d).mem_of_tendsto hp hd

section Linear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace k E]
  [NormedAddCommGroup F] [NormedSpace k F]

lemma tendsto_linear_apply [Module.Finite k E] {f : ι → E} {x : E}
    (hf : Tendsto f l (𝓝 x)) {L : ι → E →ₗ[k] F} {A : E →ₗ[k] F}
    (h : ∀ y, Tendsto (fun i ↦ L i y) l (𝓝 (A y))) :
    Tendsto (fun i ↦ L i (f i)) l (𝓝 (A x)) := by
  let b := Module.finBasis k E
  have e (B : E →ₗ[k] F) (y : E) : B y = ∑ j, b.coord j y • B (b j) := by
    conv => lhs; rw [← b.sum_repr y, map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ map_smul B _ _
  simp only [e (L _) (f _), e A x]
  exact tendsto_finsetSum _ fun j _ ↦
    (((b.coord j).continuous_of_finiteDimensional.tendsto _).comp hf).smul (h _)

lemma tendsto_linear_submodule (V : Submodule k E) [Module.Finite k V]
    {f : ι → E} {x : E} (hf : Tendsto f l (𝓝 x)) (hs : ∀ᶠ i in l, f i ∈ V)
    {L : ι → E →ₗ[k] F} {A : E →ₗ[k] F}
    (h : ∀ y, Tendsto (fun i ↦ L i y) l (𝓝 (A y))) :
    Tendsto (fun i ↦ L i (f i)) l (𝓝 (A x)) := by
  classical
  obtain rfl | hl := l.eq_or_neBot
  · exact tendsto_bot
  have hx : x ∈ V := V.closed_of_finiteDimensional.mem_of_tendsto hf hs
  let g (i : ι) : V := if h : f i ∈ V then ⟨f i, h⟩ else 0
  have he : ∀ᶠ i in l, f i = (g i : E) := hs.mono fun i hi ↦ by simp [g, hi]
  have hg : Tendsto g l (𝓝 ⟨x, hx⟩) := tendsto_subtype_rng.mpr (hf.congr' he)
  have H := tendsto_linear_apply hg (L := fun i ↦ (L i).comp V.subtype)
    (A := A.comp V.subtype) (fun y ↦ h y)
  exact H.congr' (he.mono fun i hi ↦ congrArg (L i) hi.symm)

end Linear

lemma tendsto_linear_degree {F : Type*} [NormedAddCommGroup F] [NormedSpace k F]
    (hd : ∀ᶠ i in l, (P i).totalDegree ≤ d) (hp : Tendsto P l (𝓝 p))
    {L : ι → MvPolynomial σ k →ₗ[k] F} {A : MvPolynomial σ k →ₗ[k] F}
    (h : ∀ q, Tendsto (fun i ↦ L i q) l (𝓝 (A q))) :
    Tendsto (fun i ↦ L i (P i)) l (𝓝 (A p)) :=
  tendsto_linear_submodule (restrictTotalDegree σ k d) hp
    (hd.mono fun _ hi ↦ (mem_restrictTotalDegree ..).mpr hi) h

theorem tendsto_eval (hd : ∀ᶠ i in l, (P i).totalDegree ≤ d)
    (hp : Tendsto P l (𝓝 p)) {x : ι → σ → k} {y : σ → k}
    (hx : Tendsto x l (𝓝 y)) :
    Tendsto (fun i ↦ eval (x i) (P i)) l (𝓝 (eval y p)) := by
  simp only [← aeval_eq_eval]
  refine tendsto_linear_degree hd hp (L := fun i ↦ (aeval (x i)).toLinearMap)
    (A := (aeval y).toLinearMap) (fun q ↦ ?_)
  simp only [AlgHom.toLinearMap_apply, aeval_eq_eval]
  induction q using MvPolynomial.induction_on with
  | C c => simpa using (tendsto_const_nhds (x := c) (f := l))
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X q j hq => simpa only [map_mul, eval_X] using hq.mul (tendsto_pi_nhds.mp hx j)

theorem Determining.has_limit (hS : Determining S)
    (hd : ∀ᶠ i in l, (P i).totalDegree ≤ d)
    (h : ∀ x ∈ S, ∃ c, Tendsto (fun i ↦ eval x (P i)) l (𝓝 c)) :
    ∃ p, Tendsto P l (𝓝 p) := by
  obtain ⟨s, g, hg⟩ := hS.reconstruct d
  choose c hc using fun x : s ↦ h _ x.val.property
  have he : Tendsto (fun i (x : s) ↦ eval x.val.val (P i)) l (𝓝 c) :=
    tendsto_pi_nhds.mpr hc
  exact ⟨g c, ((g.continuous_of_finiteDimensional.tendsto _).comp he).congr'
    (hd.mono fun i hi ↦ hg _ hi)⟩

theorem Determining.tendsto (hS : Determining S)
    (hd : ∀ᶠ i in l, (P i).totalDegree ≤ d)
    (h : ∀ x ∈ S, Tendsto (fun i ↦ eval x (P i)) l (𝓝 (eval x p))) :
    Tendsto P l (𝓝 p) := by
  obtain rfl | hl := l.eq_or_neBot
  · exact tendsto_bot
  obtain ⟨q, hq⟩ := hS.has_limit hd (fun x hx ↦ ⟨_, h x hx⟩)
  have : p = q := hS.ext fun x hx ↦
    tendsto_nhds_unique (h x hx) (tendsto_eval hd hq tendsto_const_nhds)
  rwa [this]

omit [CompleteSpace k] in
lemma isCompact_degree [LocallyCompactSpace k] (d : ℕ) (R : ℝ) :
    IsCompact {p : MvPolynomial σ k | p.totalDegree ≤ d ∧ ‖p‖ ≤ R} := by
  let E := restrictTotalDegree σ k d
  have : ProperSpace E := FiniteDimensional.proper k E
  have e : {p : MvPolynomial σ k | p.totalDegree ≤ d ∧ ‖p‖ ≤ R} =
      Subtype.val '' Metric.closedBall (0 : E) R := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_image, Metric.mem_closedBall, dist_zero_right]
    exact ⟨fun h ↦ ⟨⟨p, (mem_restrictTotalDegree ..).mpr h.1⟩, h.2, rfl⟩,
      by rintro ⟨q, h, rfl⟩; exact ⟨(mem_restrictTotalDegree ..).mp q.property, h⟩⟩
  rw [e]
  exact (isCompact_closedBall _ _).image continuous_subtype_val

lemma tendsto_pull {τ : Type*} [Finite τ]
    (hd : ∀ᶠ i in l, (P i).totalDegree ≤ d) (hp : Tendsto P l (𝓝 p))
    {x : ι → σ → k} {y : σ → k} (hx : Tendsto x l (𝓝 y))
    {L : ι → (τ → k) →ₗ[k] (σ → k)} {A : (τ → k) →ₗ[k] (σ → k)}
    (hL : ∀ z, Tendsto (fun i ↦ L i z) l (𝓝 (A z))) :
    Tendsto (fun i ↦ pull (x i) (L i) (P i)) l (𝓝 (pull y A p)) := by
  refine determining_univ.tendsto
    (hd.mono fun _ hi ↦ (totalDegree_pull_le ..).trans hi) (fun z _ ↦ ?_)
  simp only [eval_pull]
  exact tendsto_eval hd hp (hx.add (hL z))

lemma continuous_dir : Continuous (dir (k := k) (σ := σ)) := by
  let := Fintype.ofFinite σ
  exact (dir (k := k) (σ := σ)).continuous_of_finiteDimensional

variable {Q : ι → MvPolynomial σ k} {q : MvPolynomial σ k} {e : ℕ}

lemma tendsto_bilinear_degree (B : MvPolynomial σ k →ₗ[k] Module.End k (MvPolynomial σ k))
    (hd : ∀ᶠ i in l, (P i).totalDegree ≤ d) (hp : Tendsto P l (𝓝 p))
    (he : ∀ᶠ i in l, (Q i).totalDegree ≤ e) (hq : Tendsto Q l (𝓝 q)) :
    Tendsto (fun i ↦ B (P i) (Q i)) l (𝓝 (B p q)) := by
  refine tendsto_linear_degree he hq (fun y ↦ ?_)
  exact tendsto_linear_degree hd hp (L := fun _ ↦ B.flip y) (A := B.flip y)
    (fun _ ↦ tendsto_const_nhds)

lemma tendsto_mul_degree
    (hd : ∀ᶠ i in l, (P i).totalDegree ≤ d) (hp : Tendsto P l (𝓝 p))
    (he : ∀ᶠ i in l, (Q i).totalDegree ≤ e) (hq : Tendsto Q l (𝓝 q)) :
    Tendsto (fun i ↦ P i * Q i) l (𝓝 (p * q)) :=
  tendsto_bilinear_degree (LinearMap.mul k _) hd hp he hq

lemma tendsto_diff
    (hd : ∀ᶠ i in l, (P i).totalDegree ≤ d) (hp : Tendsto P l (𝓝 p))
    (he : ∀ᶠ i in l, (Q i).totalDegree ≤ e) (hq : Tendsto Q l (𝓝 q)) :
    Tendsto (fun i ↦ diff (P i) (Q i)) l (𝓝 (diff p q)) :=
  tendsto_bilinear_degree diff.toLinearMap hd hp he hq

lemma norm_linear_compact {X F : Type*} [TopologicalSpace X]
    [NormedAddCommGroup F] [NormedSpace k F] {T : Set X} (hT : IsCompact T)
    (L : X → MvPolynomial σ k →ₗ[k] F) (h : ∀ p, ContinuousOn (fun x ↦ L x p) T)
    (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : MvPolynomial σ k, p.totalDegree ≤ d →
      ∀ x ∈ T, ‖L x p‖ ≤ C * ‖p‖ := by
  let E := restrictTotalDegree σ k d
  let l := fun x ↦ LinearMap.toContinuousLinearMap ((L x).comp E.subtype)
  have hl : ContinuousOn l T := continuousOn_clm_apply.mpr fun p ↦ h p
  obtain ⟨C, hC⟩ := hT.exists_bound_of_continuousOn (f := l) hl
  refine ⟨max C 0, le_max_right .., fun p hp x hx ↦ ?_⟩
  exact ((l x).le_opNorm ⟨p, (mem_restrictTotalDegree ..).mpr hp⟩).trans
    (mul_le_mul_of_nonneg_right ((hC x hx).trans (le_max_left ..)) (norm_nonneg _))

theorem norm_eval_compact (hS : IsCompact S) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : MvPolynomial σ k, p.totalDegree ≤ d →
      ∀ x ∈ S, ‖eval x p‖ ≤ C * ‖p‖ := by
  simp only [← aeval_eq_eval]
  refine norm_linear_compact (k := k) (σ := σ) (F := k) hS (fun x ↦ (aeval x).toLinearMap) ?_ d
  intro p x _
  simp only [AlgHom.toLinearMap_apply, aeval_eq_eval]
  exact tendsto_eval (Eventually.of_forall fun _ ↦ le_rfl) tendsto_const_nhds nhdsWithin_le_nhds

lemma norm_bilinear_fg {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace k E] [Module.Finite k E]
    [NormedAddCommGroup F] [NormedSpace k F] [Module.Finite k F]
    [NormedAddCommGroup G] [NormedSpace k G]
    (b : E →ₗ[k] F →ₗ[k] G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, ‖b x y‖ ≤ C * ‖x‖ * ‖y‖ := by
  let L := (LinearMap.toContinuousLinearMap (𝕜 := k) (E := E) (F' := F →L[k] G))
    (LinearMap.toContinuousLinearMap.toLinearMap.comp b)
  exact ⟨‖L‖, norm_nonneg L, fun x y ↦
    ((L x).le_opNorm y).trans (mul_le_mul_of_nonneg_right (L.le_opNorm x) (norm_nonneg _))⟩

lemma norm_bilinear_degree (B : MvPolynomial σ k →ₗ[k] Module.End k (MvPolynomial σ k))
    (d e : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : MvPolynomial σ k, p.totalDegree ≤ d →
      ∀ q : MvPolynomial σ k, q.totalDegree ≤ e → ‖B p q‖ ≤ C * ‖p‖ * ‖q‖ := by
  let V := restrictTotalDegree σ k d
  let W := restrictTotalDegree σ k e
  let b : V →ₗ[k] W →ₗ[k] MvPolynomial σ k :=
    ((B.comp V.subtype).flip.comp W.subtype).flip
  obtain ⟨C, hC, hb⟩ := norm_bilinear_fg (k := k) (E := V) (F := W) (G := MvPolynomial σ k) b
  exact ⟨C, hC, fun p hp q hq ↦
    hb ⟨p, (mem_restrictTotalDegree ..).mpr hp⟩ ⟨q, (mem_restrictTotalDegree ..).mpr hq⟩⟩

lemma norm_diff (k σ : Type*) [NontriviallyNormedField k] [CompleteSpace k] [Finite σ]
    (d e : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : MvPolynomial σ k, p.totalDegree ≤ d →
      ∀ q : MvPolynomial σ k, q.totalDegree ≤ e → ‖diff p q‖ ≤ C * ‖p‖ * ‖q‖ :=
  norm_bilinear_degree diff.toLinearMap d e

theorem Determining.norm_eval_diff (hS : Determining S)
    {T : Set (σ → k)} (hT : IsCompact T) (d e : ℕ) :
    ∃ (s : Finset (σ → k)), (↑s : Set _) ⊆ S ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ (A p : MvPolynomial σ k), A.totalDegree ≤ d → p.totalDegree ≤ e →
        ∀ M : ℝ, 0 ≤ M → (∀ x ∈ s, ‖eval x p‖ ≤ M) →
        ∀ y ∈ T, ‖eval y (diff A p)‖ ≤ C * ‖A‖ * M := by
  obtain ⟨s, hs, C₁, h₁, hp⟩ := hS.norm_le_samples e
  obtain ⟨C₂, h₂, hd⟩ := norm_diff k σ d e
  obtain ⟨C₃, h₃, he⟩ := norm_eval_compact hT e
  refine ⟨s, hs, C₃ * C₂ * C₁, mul_nonneg (mul_nonneg h₃ h₂) h₁,
    fun A p hA hpe M hM hMp y hy ↦ ?_⟩
  calc
    _ ≤ C₃ * ‖diff A p‖ := he _ ((totalDegree_diff_le ..).trans hpe) _ hy
    _ ≤ C₃ * (C₂ * ‖A‖ * (C₁ * M)) :=
      mul_le_mul_of_nonneg_left ((hd A hA p hpe).trans
        (mul_le_mul_of_nonneg_left (hp p hpe M hM hMp) (mul_nonneg h₂ (norm_nonneg _)))) h₃
    _ = _ := by ac_rfl

end OAI.NumberTheory.Langlands.Euler
