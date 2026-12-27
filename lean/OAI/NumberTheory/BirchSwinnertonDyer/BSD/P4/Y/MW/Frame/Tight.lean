module

public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Torsion tight frames I: extraction

Finite-dimensional spectral step. Given D² unitary operators on a
D-dimensional space, orthogonal in trace, the translates of a *single*
unit vector form a tight frame. Keeping any s of the translates gives a
subspace of dimension ≥ s/D − 1 on which each unit vector is controlled
by them.
Also provides the Gaussian peak via projective angle.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Y.MW.Frame

open Finset Module
open scoped InnerProductSpace

variable {V I : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [Fintype I] {D : ℕ}

private theorem balancedExpansion {E : Type*} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] (h : finrank ℂ E = Fintype.card I)
    {d : ℂ} (hd : d ≠ 0) (v : I → E) (c : I → E →ₗ[ℂ] ℂ)
    (diag : ∀ i, c i (v i) = d) (off : ∀ i j, i ≠ j → c i (v j) = 0)
    (x : E) :
    ∑ i, c i x • v i = d • x := by
  let C := LinearMap.pi c
  have ev (z : I → ℂ) (i : I) : C (∑ j, z j • v j) i = d * z i := by
    change c i _ = _
    rw [map_sum, sum_eq_single_of_mem i (mem_univ i)]
    · rw [map_smul, diag, smul_eq_mul, mul_comm]
    · intro j _ hj
      rw [map_smul, off i j hj.symm, smul_zero]
  have hinj : Function.Injective C := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (h.trans (finrank_pi ℂ).symm)).mpr
    intro y
    refine ⟨∑ j, (d⁻¹ * y j) • v j, ?_⟩
    funext i
    exact (ev (fun j => d⁻¹ * y j) i).trans (mul_inv_cancel_left₀ hd _)
  apply hinj
  rw [map_smul]
  funext i
  exact ev _ _

/-- Tight-frame resolution, by expanding rank-one operators in
the trace-orthogonal basis. Does not require projective group action! -/
theorem unitaryResolution
    (hd : 0 < D) (dim : finrank ℂ V = D) (size : Fintype.card I = D ^ 2)
    (U : I → V ≃ₗᵢ[ℂ] V)
    (trace : ∀ i j, i ≠ j →
      LinearMap.trace ℂ V ((U i).toLinearEquiv.symm.toLinearMap ∘ₗ
        (U j).toLinearEquiv.toLinearMap) = 0)
    (p : V) (hp : ‖p‖ = 1) (x : V) :
    ∑ i, ⟪U i p, x⟫_ℂ • U i p = (D : ℂ) • x := by
  let u (i : I) := (U i).toLinearEquiv.toLinearMap
  let u' (i : I) := (U i).toLinearEquiv.symm.toLinearMap
  let c (i : I) : (V →ₗ[ℂ] V) →ₗ[ℂ] ℂ :=
    LinearMap.trace ℂ V ∘ₗ LinearMap.llcomp ℂ V V V (u' i)
  have diag (i : I) : c i (u i) = D := by
    change LinearMap.trace ℂ V (u' i ∘ₗ u i) = D
    dsimp only [u', u]
    rw [LinearEquiv.symm_comp, LinearMap.trace_id, dim]
  have sz : finrank ℂ (V →ₗ[ℂ] V) = Fintype.card I := by
    rw [finrank_linearMap, dim, size, sq]
  let ℓ := innerₛₗ ℂ p
  let A := ℓ.smulRight x
  have key := balancedExpansion sz (by exact_mod_cast hd.ne') u c diag trace A
  have App : A p = x := by
    change ⟪p, p⟫_ℂ • x = x
    simp [inner_self_eq_norm_sq_to_K, hp]
  have cA (i : I) : c i A = ⟪U i p, x⟫_ℂ := by
    have e : u' i ∘ₗ A = ℓ.smulRight (u' i x) := by
      ext z
      simp only [A, LinearMap.comp_apply, LinearMap.smulRight_apply, map_smul]
    change LinearMap.trace ℂ V (u' i ∘ₗ A) = _
    rw [e, LinearMap.trace_smulRight, LinearIsometryEquiv.inner_map_eq_flip]
    rfl
  have h := LinearMap.congr_fun key p
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, cA, App] at h
  exact h

/-- Sum of unnormalized rank-one operators of retained vectors. -/
private def sumOp (f : I → V) (s : Finset I) : V →ₗ[ℂ] V :=
  ∑ i ∈ s, (innerₛₗ ℂ (f i)).smulRight (f i)

section
omit [Fintype I] [FiniteDimensional ℂ V]

private theorem sumOp_apply (f : I → V) (s : Finset I) (x : V) :
    sumOp f s x = ∑ i ∈ s, ⟪f i, x⟫_ℂ • f i := by
  rw [sumOp, LinearMap.sum_apply]
  rfl

private theorem sumOp_sym (f : I → V) (s : Finset I) : (sumOp f s).IsSymmetric := by
  intro x y
  rw [sumOp_apply, sumOp_apply, sum_inner, inner_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [inner_smul_left, inner_smul_right, inner_conj_symm, mul_comm]

private theorem sumOp_energy (f : I → V) (s : Finset I) (x : V) :
    (⟪sumOp f s x, x⟫_ℂ).re = ∑ i ∈ s, ‖⟪f i, x⟫_ℂ‖ ^ 2 := by
  simp only [sumOp_apply, sum_inner, inner_smul_left, Complex.conj_mul',
    ← Complex.ofReal_pow, ← Complex.ofReal_sum, Complex.ofReal_re]

end

private theorem sumOp_spectral
    (dim : finrank ℂ V = D)
    (f : I → V) (fn : ∀ i, ‖f i‖ = 1)
    (tight : ∀ x : V, ∑ i, ⟪f i, x⟫_ℂ • f i = (D : ℂ) • x)
    (s : Finset I) :
    ∃ (b : OrthonormalBasis (Fin D) ℂ V) (e : Fin D → ℝ),
      (∀ j, sumOp f s (b j) = (e j : ℂ) • b j) ∧
      ∑ j, e j = s.card ∧ (∀ j, e j ≤ D) := by
  have sym := sumOp_sym f s
  let b := sym.eigenvectorBasis dim
  let e := sym.eigenvalues dim
  have eig (j : Fin D) : sumOp f s (b j) = (e j : ℂ) • b j :=
    sym.apply_eigenvectorBasis dim j
  refine ⟨b, e, eig, (sym.re_trace_eq_sum_eigenvalues dim).symm.trans ?_, ?_⟩
  · simp only [sumOp, map_sum, LinearMap.trace_smulRight]
    change ∑ i ∈ s, (⟪f i, f i⟫_ℂ).re = _
    simp [inner_self_eq_norm_sq_to_K, fn]
  · intro j
    have h : (⟪sumOp f s (b j), b j⟫_ℂ).re ≤
        (⟪sumOp f univ (b j), b j⟫_ℂ).re := by
      rw [sumOp_energy, sumOp_energy]
      exact sum_le_sum_of_subset_of_nonneg s.subset_univ fun i _ _ => sq_nonneg _
    rw [eig, sumOp_apply, tight, inner_smul_left, inner_smul_left] at h
    simpa [inner_self_eq_norm_sq_to_K] using h

omit [FiniteDimensional ℂ V] in
private theorem eval_high
    (size : Fintype.card I = D ^ 2)
    (f : I → V) (fn : ∀ i, ‖f i‖ = 1)
    (s : Finset I)
    (ℓ : V →ₗ[ℂ] ℂ) {C : ℝ} (c : 0 ≤ C) (bound : ∀ i ∈ s, ‖ℓ (f i)‖ ≤ C)
    (x : V) (xn : ‖x‖ = 1) {r : ℝ} (hr : 1 ≤ r)
    (eig : sumOp f s x = (r : ℂ) • x) :
    ‖ℓ x‖ ≤ D ^ 2 * C := by
  calc
    _ ≤ r * ‖ℓ x‖ := le_mul_of_one_le_left (norm_nonneg _) hr
    _ = ‖ℓ (sumOp f s x)‖ := by
      rw [eig, map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    _ ≤ ∑ _i ∈ s, C := by
      rw [sumOp_apply, map_sum]
      refine norm_sum_le_of_le _ fun i hi => ?_
      rw [map_smul, norm_smul]
      have h : ‖⟪f i, x⟫_ℂ‖ ≤ 1 := by
        simpa [fn, xn] using (norm_inner_le_norm (𝕜 := ℂ) (f i) x)
      exact (mul_le_of_le_one_left (norm_nonneg _) h).trans (bound i hi)
    _ = s.card * C := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by
      exact_mod_cast s.card_le_univ.trans size.le) c

/-- Retain enough high spectrum of the partial frame sum;
any linear reading there is controlled by readings on the kept family. -/
theorem extract
    (dim : finrank ℂ V = D) (size : Fintype.card I = D ^ 2)
    (f : I → V) (fn : ∀ i, ‖f i‖ = 1)
    (tight : ∀ x : V, ∑ i, ⟪f i, x⟫_ℂ • f i = (D : ℂ) • x)
    (s : Finset I) :
    ∃ W : Submodule ℂ V, s.card ≤ D * (finrank ℂ W + 1) ∧
      ∀ (ℓ : V →ₗ[ℂ] ℂ) (C : ℝ), 0 ≤ C → (∀ i ∈ s, ‖ℓ (f i)‖ ≤ C) →
        ∀ x ∈ W, ‖ℓ x‖ ≤ D ^ 3 * C * ‖x‖ := by
  obtain ⟨b, e, eig, trace, top⟩ := sumOp_spectral dim f fn tight s
  let t := univ.filter fun j => 1 ≤ e j
  let W := Submodule.span ℂ (Set.range (fun j : t => b j))
  have rank : finrank ℂ W = t.card := by
    have h := b.orthonormal.linearIndependent.comp (fun j : t => j.val) Subtype.val_injective
    exact (finrank_span_eq_card h).trans (Fintype.card_coe _)
  refine ⟨W, ?_, ?_⟩
  · have trace' : (s.card : ℝ) ≤ D * ((t.card : ℝ) + 1) := calc
      _ = ∑ j, e j := trace.symm
      _ ≤ ∑ j, ((if 1 ≤ e j then (D : ℝ) else 0) + 1) := by
        refine sum_le_sum fun j _ => ?_
        split <;> linarith [top j]
      _ = _ := by
        rw [sum_add_distrib, ← sum_filter]
        simp only [t, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    rw [rank]
    exact_mod_cast trace'
  · intro ℓ C c bound x hx
    calc
      _ = ‖∑ j, ℓ (⟪b j, x⟫_ℂ • b j)‖ := by rw [← map_sum, b.sum_repr']
      _ ≤ ∑ _j : Fin D, ‖x‖ * (D ^ 2 * C) := by
        refine norm_sum_le_of_le _ fun j _ => ?_
        by_cases hj : j ∈ t
        · rw [map_smul, norm_smul]
          have hc : ‖⟪b j, x⟫_ℂ‖ ≤ ‖x‖ := by
            simpa using (norm_inner_le_norm (𝕜 := ℂ) (b j) x)
          exact mul_le_mul hc
            (eval_high size f fn s ℓ c bound (b j) (b.norm_eq_one j)
              (mem_filter.mp hj).2 (eig j))
            (norm_nonneg _) (norm_nonneg _)
        · have annihilate : W ≤ LinearMap.ker (innerₛₗ ℂ (b j)) := by
            refine Submodule.span_le.mpr ?_
            rintro _ ⟨i, rfl⟩
            exact b.orthonormal.inner_eq_zero (ne_of_mem_of_not_mem i.property hj).symm
          have h0 : ⟪b j, x⟫_ℂ = 0 := annihilate hx
          rw [h0, zero_smul, map_zero, norm_zero]
          positivity
      _ = _ := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-! ### Translation-covariant sampling

Evaluation functionals `ev x` needn't vary coherently in x: only the
absolute values are geometric.
-/

variable {E T : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup T]

/-- For t we can find D sampling points, stable under +t, detecting sections. -/
@[expose] def HasSample (ev : T → E →ₗ[ℂ] ℂ) (D : ℕ) (t : T) : Prop :=
  ∃ s : Finset T, s.card = D ∧ (∀ x ∈ s, x + t ∈ s) ∧
    (∀ v, (∀ x ∈ s, ev x v = 0) → v = 0)

/-- An operator covering a fixed-point-free permutation has zero trace. -/
theorem HasSample.trace_zero [FiniteDimensional ℂ E]
    (dim : finrank ℂ E = D) {ev : T → E →ₗ[ℂ] ℂ}
    {t : T} (h : HasSample ev D t) (ht : t ≠ 0)
    (A : E →ₗ[ℂ] E) (he : ∀ x v, ‖ev x (A v)‖ = ‖ev (x+t) v‖) :
    LinearMap.trace ℂ E A = 0 := by
  classical
  obtain ⟨s, hs, stable, detect⟩ := h
  let F := LinearMap.pi (fun x : s => ev x)
  have hi : Function.Injective F := by
    rw [injective_iff_map_eq_zero F]
    intro v hv
    exact detect v fun x hx => congrFun hv ⟨x, hx⟩
  let e : E ≃ₗ[ℂ] (s → ℂ) := LinearEquiv.ofBijective F ⟨hi, by
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [dim, finrank_pi, Fintype.card_coe, hs])).mp hi⟩
  rw [← LinearMap.trace_conj' A e,
    LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ s), Matrix.trace]
  refine sum_eq_zero fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply]
  let j : s := ⟨i+t, stable i i.property⟩
  have ji : j ≠ i := by
    intro hj
    exact ht (add_left_cancel ((congrArg Subtype.val hj).trans (add_zero _).symm))
  apply norm_eq_zero.mp
  change ‖ev i (A (e.symm (Pi.single i 1)))‖ = 0
  rw [he]
  change ‖e (e.symm (Pi.single i 1)) j‖ = 0
  rw [LinearEquiv.apply_symm_apply, Pi.single_eq_of_ne ji, norm_zero]

variable {H : AddSubgroup T} [Fintype H]

private theorem lift_one (ev : T → V →ₗ[ℂ] ℂ)
    (z : T) (norm : ∀ v : V, ‖v‖ ^ 2 = ∑ t : H, ‖ev (z+t) v‖ ^ 2)
    (t : H) (A : V →ₗ[ℂ] V) (ha : ∀ x v, ‖ev x (A v)‖ = ‖ev (x-t) v‖) :
    ∃ U : V ≃ₗᵢ[ℂ] V, ∀ x v, ‖ev x (U v)‖ = ‖ev (x-t) v‖ := by
  have n (v : V) : ‖A v‖ = ‖v‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm, norm]
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight (-t)) (fun u : H => ‖ev (z+u) v‖ ^ 2))
    exact sum_congr rfl fun u _ => by
      rw [ha, sub_eq_add_neg, add_assoc]
      rfl
  let u : V →ₗᵢ[ℂ] V := ⟨A, n⟩
  exact ⟨u.toLinearIsometryEquiv rfl, ha⟩

omit [Fintype H] in
private theorem lift_trace
    (dim : finrank ℂ V = D) (ev : T → V →ₗ[ℂ] ℂ)
    (sample : ∀ t : H, (t : T) ≠ 0 → HasSample ev D t)
    (U : H → V ≃ₗᵢ[ℂ] V) (ha : ∀ t x v, ‖ev x (U t v)‖ = ‖ev (x-t) v‖)
    (i j : H) (hne : i ≠ j) :
    LinearMap.trace ℂ V ((U i).toLinearEquiv.symm.toLinearMap ∘ₗ
      (U j).toLinearEquiv.toLinearMap) = 0 := by
  have hn : ((i-j : H) : T) ≠ 0 :=
    fun h => hne (Subtype.ext (sub_eq_zero.mp h))
  refine HasSample.trace_zero dim (sample (i-j) hn) hn _ fun x v => ?_
  change ‖ev x ((U i).symm (U j v))‖ = ‖ev (x+(i-j : T)) v‖
  have inv (w : V) : ‖ev x ((U i).symm w)‖ = ‖ev (x+i) w‖ := by
    simpa using (ha i (x+i) ((U i).symm w)).symm
  rw [inv, ha, add_sub_assoc]

private theorem extract_sample_aux
    (hd : 0 < D) (dim : finrank ℂ V = D) (size : Fintype.card H = D ^ 2)
    (ev : T → V →ₗ[ℂ] ℂ) (z : T)
    (sample : ∀ t : H, (t : T) ≠ 0 → HasSample ev D t)
    (norm : ∀ v : V, ‖v‖ ^ 2 = ∑ t : H, ‖ev (z+t) v‖ ^ 2)
    (lift : ∀ t : H, ∃ A : V →ₗ[ℂ] V, ∀ x v, ‖ev x (A v)‖ = ‖ev (x-t) v‖)
    (p : V) (hp : ‖ev z p‖ = 1) (s : Finset H) :
    ∃ W : Submodule ℂ V, s.card ≤ D * (finrank ℂ W + 1) ∧
      ∀ (v) (_ : v ∈ W) (M : ℝ), (∀ x, ‖ev x v‖ ≤ M) →
        ∀ (x : T) (C : ℝ), 0 ≤ C → (∀ t ∈ s, ‖ev (x-t) p‖ ≤ C) →
          ‖ev x v‖ ≤ D ^ 4 * C * M := by
  choose A ha using lift
  choose U hu using fun t => lift_one ev z norm t (A t) (ha t)
  have low : 1 ≤ ‖p‖ := by
    apply (sq_le_sq₀ zero_le_one (norm_nonneg _)).mp
    rw [norm]
    simpa [hp] using (single_le_sum
      (f := fun t : H => ‖ev (z+t) p‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ 0))
  let q := (‖p‖ : ℂ)⁻¹ • p
  have qn : ‖q‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg p),
      inv_mul_cancel₀ (show ‖p‖ ≠ 0 by linarith)]
  obtain ⟨W, rank, bound⟩ := extract dim size
    (fun t => U t q) (fun t => ((U t).norm_map q).trans qn)
    (unitaryResolution hd dim size U (lift_trace dim ev sample U hu) q qn) s
  refine ⟨W, rank, fun v hv M hM x C c hc => ?_⟩
  have hM0 := (norm_nonneg _).trans (hM x)
  have nv : ‖v‖ ≤ D * M := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [norm]
    calc
      _ ≤ ∑ _t : H, M ^ 2 := sum_le_sum fun t _ =>
        (sq_le_sq₀ (norm_nonneg _) hM0).mpr (hM _)
      _ = _ := by simp [size, mul_pow]
  have tiny (t : H) (ht : t ∈ s) : ‖ev x (U t q)‖ ≤ C := by
    rw [hu, map_smul, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg p)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ low)).trans (hc t ht)
  calc
    _ ≤ _ := bound (ev x) C c tiny v hv
    _ ≤ D ^ 3 * C * (D * M) := mul_le_mul_of_nonneg_left nv (by positivity)
    _ = _ := by ring

theorem localize [FiniteDimensional ℂ E]
    (hd : 0 < D) (dim : finrank ℂ E = D) (size : Fintype.card H = D ^ 2)
    (ev : T → E →ₗ[ℂ] ℂ) (z : T)
    (sample : ∀ t : H, (t : T) ≠ 0 → HasSample ev D t)
    (detect : ∀ v : E, (∀ t : H, ev (z+t) v = 0) → v = 0)
    (lift : ∀ t : H, ∃ A : E →ₗ[ℂ] E, ∀ x v, ‖ev x (A v)‖ = ‖ev (x-t) v‖)
    (p : E) (hp : ‖ev z p‖ = 1) (s : Finset H) :
    ∃ W : Submodule ℂ E, s.card ≤ D * (finrank ℂ W + 1) ∧
      ∀ (v) (_ : v ∈ W) (M : ℝ), (∀ x, ‖ev x v‖ ≤ M) →
        ∀ (x : T) (C : ℝ), 0 ≤ C → (∀ t ∈ s, ‖ev (x-t) p‖ ≤ C) →
          ‖ev x v‖ ≤ D ^ 4 * C * M := by
  let lp := (WithLp.linearEquiv 2 ℂ (H → ℂ)).symm
  let F : E →ₗ[ℂ] EuclideanSpace ℂ H :=
    lp.toLinearMap ∘ₗ LinearMap.pi (fun t : H => ev (z+t))
  have hi : Function.Injective F := by
    rw [injective_iff_map_eq_zero F]
    intro v hv
    have e : LinearMap.pi (fun t : H => ev (z+t)) v = 0 :=
      lp.injective (hv.trans (map_zero lp).symm)
    exact detect v (congrFun e)
  let : NormedAddCommGroup E := NormedAddCommGroup.induced E _ F hi
  let : InnerProductSpace ℂ E := InnerProductSpace.induced F
  have norm (v : E) : ‖v‖ ^ 2 = ∑ t : H, ‖ev (z+t) v‖ ^ 2 :=
    EuclideanSpace.norm_sq_eq (F v)
  exact extract_sample_aux hd dim size ev z sample norm lift p hp s

end BSD.P4.Y.MW.Frame

/-! ### Gaussian peak section by projective angle -/

namespace BSD.P4.Y.MW.Frame

open Finset Module
open scoped InnerProductSpace ComplexConjugate

variable {T E : Type*} [AddCommGroup E] [Module ℂ E]

/-- Normalize Euclidean coordinates so the maximizing evaluation vector
has norm one. -/
private theorem normalized [TopologicalSpace T] [CompactSpace T]
    (ev : T → E →ₗ[ℂ] ℂ) (cont : ∀ v, Continuous fun x => ‖ev x v‖)
    (nz : ∃ x v, ev x v ≠ 0)
    {I : Type*} [Fintype I] (b : Basis I ℂ E) :
    ∃ (C : EuclideanSpace ℂ I ≃ₗ[ℂ] E) (u : T → EuclideanSpace ℂ I) (z : T),
      (∀ x v, ev x (C v) = ⟪u x, v⟫_ℂ) ∧
      (∀ x, ‖u x‖ ≤ 1) ∧ ‖u z‖ = 1 := by
  let B : EuclideanSpace ℂ I ≃ₗ[ℂ] E :=
    (WithLp.linearEquiv 2 ℂ (I → ℂ)).trans b.equivFun.symm
  let w (x : T) : EuclideanSpace ℂ I :=
    WithLp.toLp 2 (fun i => conj (ev x (b i)))
  have pair (x : T) (v : EuclideanSpace ℂ I) : ev x (B v) = ⟪w x, v⟫_ℂ := by
    change ev x (b.equivFun.symm v.ofLp) = _
    simp [Basis.equivFun_symm_apply, PiLp.inner_apply, RCLike.inner_apply, w]
  have cw : Continuous (fun x => ‖w x‖) := by
    simp only [EuclideanSpace.norm_eq, w, Complex.norm_conj]
    exact (continuous_finsetSum _ fun i _ => (cont (b i)).pow 2).sqrt
  obtain ⟨y, a, ha⟩ := nz
  obtain ⟨z, _, hz⟩ := isCompact_univ.exists_isMaxOn ⟨y, Set.mem_univ _⟩ cw.continuousOn
  have wy : w y ≠ 0 := by
    intro h
    apply ha
    simpa [h] using pair y (B.symm a)
  let r := ‖w z‖⁻¹
  have wz : 0 < ‖w z‖ := (norm_pos_iff.mpr wy).trans_le (hz (Set.mem_univ y))
  have hr : 0 < r := inv_pos.mpr wz
  have rn : ‖(r : ℂ) • w z‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact inv_mul_cancel₀ wz.ne'
  let C := B.trans (LinearEquiv.smulOfNeZero ℂ E (r : ℂ) (by exact_mod_cast hr.ne'))
  refine ⟨C, fun x => (r : ℂ) • w x, z, fun x v => ?_, fun x => ?_, rn⟩
  · change ev x ((r : ℂ) • B v) = _
    rw [map_smul, pair, inner_smul_left, Complex.conj_ofReal, smul_eq_mul]
  · rw [← rn, norm_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left (hz (Set.mem_univ x)) (norm_nonneg _)

private theorem cosine {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (e v : V) (he : ‖e‖ = 1) (hv : ‖v‖ ≤ 1)
    (p : V) (ortho : ⟪e, p⟫_ℂ = 0)
    {B c d : ℝ} (hB : 0 < B) (hp : ‖p‖ ≤ B) (hc : 0 < c) (hd : 0 ≤ d)
    (sep : c * d ≤ ‖⟪v, p⟫_ℂ‖) :
    ‖⟪v, e⟫_ℂ‖ ≤ Real.exp (-((c/B)^2/2) * d^2) := by
  let w := v - ⟪e, v⟫_ℂ • e
  have test : ⟪w, p⟫_ℂ = ⟪v, p⟫_ℂ := by
    rw [inner_sub_left, inner_smul_left, ortho, mul_zero, sub_zero]
  have low : (c/B) * d ≤ ‖w‖ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hB]
    rw [← test] at sep
    exact sep.trans ((norm_inner_le_norm ..).trans
      (mul_le_mul_of_nonneg_left hp (norm_nonneg _)))
  have defect : ‖w‖ ^ 2 = ‖v‖ ^ 2 - ‖⟪v, e⟫_ℂ‖ ^ 2 := by
    rw [norm_sub_sq (𝕜 := ℂ), inner_smul_right, norm_smul, he, mul_one,
      ← inner_conj_symm e v, Complex.conj_mul', Complex.norm_conj,
      ← Complex.ofReal_pow, RCLike.re_to_complex, Complex.ofReal_re]
    ring
  refine le_trans ?_ (Real.add_one_le_exp _)
  have vl := pow_le_pow_left₀ (norm_nonneg _) hv 2
  have wl := pow_le_pow_left₀ (by positivity) low 2
  linarith only [vl, wl, defect, sq_nonneg (‖⟪v, e⟫_ℂ‖ - 1)]

/-- A Gaussian peak assuming quantitative projective separation.

`ρ x z` measures distance. For each z, `sep` supplies finitely many
test sections; for each x we can find one vanishing at z but separating
it from x at scale `ρ x z`. -/
theorem exists_peak [TopologicalSpace T] [CompactSpace T] [FiniteDimensional ℂ E]
    (ev : T → E →ₗ[ℂ] ℂ) (cont : ∀ v, Continuous fun x => ‖ev x v‖)
    (nz : ∃ x v, ev x v ≠ 0)
    (ρ : T → T → ℝ) (nn : ∀ x z, 0 ≤ ρ x z)
    (sep : ∀ z, ∃ (s : Finset E) (c : ℝ), 0 < c ∧
      ∀ x, ∃ p ∈ s, ev z p = 0 ∧ c * ρ x z ≤ ‖ev x p‖) :
    ∃ (z : T) (q : E) (a : ℝ), 0 < a ∧ ‖ev z q‖ = 1 ∧
      ∀ x, ‖ev x q‖ ≤ Real.exp (-a * ρ x z ^ 2) := by
  obtain ⟨C, u, z, pair, norm, top⟩ := normalized ev cont nz (finBasis ℂ E)
  obtain ⟨s, c, hc, test⟩ := sep z
  let B := (∑ p ∈ s, ‖C.symm p‖) + 1
  have hB : 0 < B :=
    add_pos_of_nonneg_of_pos (sum_nonneg fun _ _ => norm_nonneg _) zero_lt_one
  refine ⟨z, C (u z), (c/B)^2/2, half_pos (pow_pos (div_pos hc hB) _), ?_, ?_⟩
  · simp [pair, inner_self_eq_norm_sq_to_K, top]
  · intro x
    obtain ⟨p, hp, hp0, gap⟩ := test x
    have bound : ‖C.symm p‖ ≤ B :=
      (single_le_sum (f := fun p => ‖C.symm p‖) (fun _ _ => norm_nonneg _) hp).trans
        (le_add_of_nonneg_right zero_le_one)
    rw [pair]
    apply cosine (u z) (u x) top (norm x) (C.symm p) _ hB bound hc (nn x z)
    · rwa [← pair, C.apply_symm_apply]
    · rwa [← pair, C.apply_symm_apply]

end BSD.P4.Y.MW.Frame

end OAI.NumberTheory.BirchSwinnertonDyer
