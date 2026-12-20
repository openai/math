module
public import OAI.NumberTheory.BSD.C05.Gauss.FrameLaw
import OAI.NumberTheory.BSD.C05.Gauss.Cov

/-!
# Gaussian moments

* Wick fourth moments for arbitrary bilinear maps, via a rotation.
* Moment bounds for linear and bilinear maps.
* Radial moments.
-/

public section
noncomputable section
set_option autoImplicit false
open ProbabilityTheory MeasureTheory
namespace OAI.NumberTheory.BSD
set_option synthInstance.maxSize 512

section Wick

section variance

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
  (μ : Measure X) [Tame μ] [IsProbabilityMeasure μ]
  {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [PseudoMetricSpace X] [Tame μ] in
theorem av_bilin_center (D : U →ₗ[ℝ] V →ₗ[ℝ] ℝ) (f : X → U) (g : X → V) :
    av μ (fun x => D (f x - av μ f) (g x - av μ g)) =
      av μ (fun x => D (f x) (g x)) - D (av μ f) (av μ g) := by
  simp only [map_sub, LinearMap.sub_apply, av_sub, av_const]
  rw [av_lm₂, av_lm]
  ring

theorem av_bilin_diff (D : U →ₗ[ℝ] V →ₗ[ℝ] ℝ) (f : X → U) (g : X → V)
    (hf : Slow f := by fun_prop) (hg : Slow g := by fun_prop) :
    av (μ.prod μ) (fun z => D (f z.1 - f z.2) (g z.1 - g z.2)) =
      2 * (av μ (fun x => D (f x) (g x)) - D (av μ f) (av μ g)) := by
  have aux : av (μ.prod μ) (fun z => D (f z.2) (g z.1)) = D (av μ f) (av μ g) :=
    av_bilin_prod D.flip g f hg hf
  simp only [map_sub, LinearMap.sub_apply, av_sub]
  rw [aux, av_bilin_prod D f g hf hg,
    av_comp measurePreserving_fst (fun x => D (f x) (g x)),
    av_comp measurePreserving_snd (fun x => D (f x) (g x))]
  ring

end variance

theorem av_norm_center {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (f : Ω → E) :
    av μ (fun x => ‖f x - av μ f‖ ^ 2) =
      av μ (fun x => ‖f x‖ ^ 2) - ‖av μ f‖ ^ 2 := by
  simp only [norm_sub_sq_real, av_add, av_sub, av_const, av_const_mul, av_inner_const,
    real_inner_self_eq_norm_sq]
  ring

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [IsGaussian μ] [Centered μ]
  {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

private noncomputable def hadC : ℝ := √(1/2 : ℝ)

private def hadPair (z : E × E) : E × E :=
  (hadC • (z.1 + z.2), hadC • (z.1 - z.2))

private theorem hadSq : hadC * hadC = 1 / 2 := by
  rw [← sq, hadC, Real.sq_sqrt (by norm_num)]

private theorem hadMP : MeasurePreserving hadPair (μ.prod μ) (μ.prod μ) := by
  unfold hadPair
  simpa only [smul_add, smul_sub, neg_smul, ← sub_eq_add_neg] using gaussian_mix_pair μ
    (a := hadC) (b := hadC) (c := hadC) (d := -hadC)
    (by rw [sq, hadSq]; norm_num) (by rw [neg_sq, sq, hadSq]; norm_num) (by ring)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
     [FiniteDimensional ℝ U] in
private theorem hadDiff (B : E →ₗ[ℝ] E →ₗ[ℝ] U) (z : E × E) :
    B (hadPair z).1 (hadPair z).1 - B (hadPair z).2 (hadPair z).2 =
    B z.1 z.2 + B z.2 z.1 := by
  simp only [hadPair, map_smul, LinearMap.smul_apply, smul_smul, hadSq]
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
  module

omit [FiniteDimensional ℝ U] in
/-- Decouple a quadratic expression (difference of two independent copies). -/
theorem av_bilin_decouple (B : E →ₗ[ℝ] E →ₗ[ℝ] U) (f : U → V)
    (hf : Slow f := by fun_prop) :
    av (μ.prod μ) (fun z => f (B z.1 z.1 - B z.2 z.2)) =
      av (μ.prod μ) (fun z => f (B z.1 z.2 + B z.2 z.1)) := by
  rw [← av_comp (hadMP μ) _]
  simp only [hadDiff]

theorem gaussian_wick (B : E →ₗ[ℝ] E →ₗ[ℝ] U) (C : E →ₗ[ℝ] E →ₗ[ℝ] V)
    (D : U →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    av μ (fun x => D (B x x) (C x x)) =
      D (av μ (fun x => B x x)) (av μ (fun x => C x x)) +
        av (μ.prod μ) (fun z => D (B z.1 z.2) (C z.1 z.2)) +
        av (μ.prod μ) (fun z => D (B z.1 z.2) (C z.2 z.1)) := by
  have h := av_bilin_diff μ D (fun x => B x x) (fun x => C x x)
  rw [← av_comp (hadMP μ) _] at h
  simp only [hadDiff, map_add, LinearMap.add_apply, av_add] at h
  have hs (f : E × E → ℝ) (hf : Slow f) :
      av (μ.prod μ) (fun z => f z.swap) = av (μ.prod μ) f :=
    av_comp Measure.measurePreserving_swap f hf
  rw [show av (μ.prod μ) (fun z => D (B z.2 z.1) (C z.2 z.1)) = _
         from hs (fun z => D (B z.1 z.2) (C z.1 z.2)) (by fun_prop),
      show av (μ.prod μ) (fun z => D (B z.2 z.1) (C z.1 z.2)) = _
         from hs (fun z => D (B z.1 z.2) (C z.2 z.1)) (by fun_prop)] at h
  linarith

theorem gaussian_wick_symm (B : E →ₗ[ℝ] E →ₗ[ℝ] U) (C : E →ₗ[ℝ] E →ₗ[ℝ] V)
    (D : U →ₗ[ℝ] V →ₗ[ℝ] ℝ) (h : ∀ x y, C x y = C y x) :
    av μ (fun x => D (B x x) (C x x)) =
      D (av μ (fun x => B x x)) (av μ (fun x => C x x)) +
        2 * av (μ.prod μ) (fun z => D (B z.1 z.2) (C z.1 z.2)) := by
  rw [gaussian_wick, two_mul, ← add_assoc]
  congr 1
  exact av_congr fun _ => by rw [h]

theorem gaussian_wick_quad (Q : QuadraticMap ℝ E U) (P : QuadraticMap ℝ E V)
    (D : U →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    av μ (fun x => D (Q x) (P x)) =
      D (av μ Q) (av μ P) +
        2 * av (μ.prod μ) (fun z =>
          D (QuadraticMap.associated Q z.1 z.2) (QuadraticMap.associated P z.1 z.2)) := by
  have h := gaussian_wick_symm μ (QuadraticMap.associatedHom ℝ Q)
    (QuadraticMap.associatedHom ℝ P) D (P.associated_isSymm ℝ)
  simp only [QuadraticMap.associated_eq_self_apply] at h
  exact h

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

theorem gaussian_wick_norm (B : E →ₗ[ℝ] E →ₗ[ℝ] H) (h : ∀ x y, B x y = B y x) :
    av μ (fun x => ‖B x x‖ ^ 2) =
      ‖av μ (fun x => B x x)‖ ^ 2 + 2 * av (μ.prod μ) (fun z => ‖B z.1 z.2‖ ^ 2) := by
  simp only [← real_inner_self_eq_norm_sq]
  exact gaussian_wick_symm μ B B (innerₗ H) h

theorem gaussian_wick_norm_le (B : E →ₗ[ℝ] E →ₗ[ℝ] H) :
    av μ (fun x => ‖B x x‖ ^ 2) ≤
      ‖av μ (fun x => B x x)‖ ^ 2 + 2 * av (μ.prod μ) (fun z => ‖B z.1 z.2‖ ^ 2) := by
  have h := av_sq_nonneg (μ := μ.prod μ) (f := fun z => ‖B z.1 z.2 - B z.2 z.1‖)
  simp only [norm_sub_sq_real, av_add, av_sub, av_const_mul] at h
  have he :
      av (μ.prod μ) (fun z => ‖B z.2 z.1‖ ^ 2) =
        av (μ.prod μ) (fun z => ‖B z.1 z.2‖ ^ 2) :=
    av_comp Measure.measurePreserving_swap (fun z => ‖B z.1 z.2‖ ^ 2)
  rw [he] at h
  have hw := gaussian_wick μ B B (innerₗ H)
  simp only [innerₗ_apply_apply, real_inner_self_eq_norm_sq] at hw
  rw [hw]; linarith

end Wick

/-! ### Linear moments by rotation recursion

Differentiate an average of a polynomial family in a purely algebraic
manner (the scalar derivative just accesses the linear coefficient).
-/

section formal

variable {X : Type*} [MeasurableSpace X]

private def AvD (μ : Measure X) (f : ℝ → X → ℝ) (d : X → ℝ) : Prop :=
  ∀ g : X → ℝ,
    HasDerivAt (fun t => av μ (fun x => f t x * g x)) (av μ (fun x => d x * g x)) 0

variable {μ : Measure X} {f : ℝ → X → ℝ} {d : X → ℝ}

private theorem AvD.mul (hf : AvD μ f d) (a b c : X → ℝ) :
    AvD μ (fun t x => f t x * (a x + t * (b x + t * c x)))
      (fun x => d x * a x + f 0 x * b x) := by
  intro g
  have e (t : ℝ) :
      av μ (fun x => f t x * (a x + t * (b x + t * c x)) * g x) =
        av μ (fun x => f t x * (a x * g x)) +
          t * (av μ (fun x => f t x * (b x * g x)) +
            t * av μ (fun x => f t x * (c x * g x))) := by
    rw [← av_const_mul, ← av_add, ← av_const_mul, ← av_add]
    exact av_congr (fun x => by ring)
  simp_rw [e]
  have ht := hasDerivAt_id' (0 : ℝ)
  simp only [add_mul, mul_assoc, av_add]
  simpa using! ((hf (fun x => a x * g x)).add
    (ht.mul ((hf (fun x => b x * g x)).add (ht.mul (hf (fun x => c x * g x))))))

private theorem AvD.power (a b c : X → ℝ) (k : ℕ) :
    AvD μ (fun t x => (a x + t * (b x + t * c x)) ^ k)
      (fun x => k * a x ^ (k - 1) * b x) := by
  induction k with
  | zero =>
    intro g
    simp only [pow_zero, Nat.cast_zero, zero_mul, av_zero]
    exact hasDerivAt_const _ _
  | succ k ih =>
    simp only [pow_succ, Nat.add_sub_cancel]
    convert ih.mul a b c using 1
    funext x
    simp only [zero_mul, add_zero, Nat.cast_succ]
    cases k <;> simp
    ring

private theorem AvD.zero (hf : AvD μ f d) (hz : ∀ t, av μ (f t) = 0) : av μ d = 0 := by
  have h := hf (fun _ => 1)
  simp only [mul_one, hz] at h
  exact h.unique (hasDerivAt_const _ _)

end formal

section linear

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [IsGaussian μ] [Centered μ]

/-- Rotation recursion for moments of a quadratic form. -/
theorem gaussian_quad_step (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hs : ∀ x y, B x y = B y x) (k : ℕ) :
    av μ (fun x => B x x ^ (k+1)) =
      av μ (fun x => B x x ^ k) * av μ (fun x => B x x) +
      2 * k * av (μ.prod μ) (fun z => B z.1 z.1 ^ (k-1) * B z.1 z.2 ^ 2) := by
  let φ (x y : E) := B x x ^ k * B x y
  -- Rotating x,y anticorrelates cross term.
  have hzero (t : ℝ) :
      av (μ.prod μ) (fun z => φ (z.1 - t • z.2) (t • z.1 + z.2)) = 0 := by
    let c := √(1^2 + t^2)
    have hrot := av_identDistrib (gaussian_rotate_scaled μ
      (show 1^2 + t^2 = c^2 from (Real.sq_sqrt (by positivity)).symm))
      (fun z => φ z.1 z.2) (by unfold φ; fun_prop)
    simp only [one_smul] at hrot
    rw [hrot, av_fubini _ (by unfold φ; fun_prop)]
    simp only [φ, map_smul, av_const_mul, smul_eq_mul, Centered.linear, mul_zero, av_zero]
  let a (z : E × E) := B z.1 z.1
  let b (z : E × E) := B z.2 z.2
  let r (z : E × E) := B z.1 z.2
  have h := ((AvD.power (μ := μ.prod μ) a (fun z => -2 * r z) b k).mul r
    (fun z => a z - b z) (fun z => -r z)).zero (fun t => by
      rw [← hzero t]
      apply av_congr
      intro z
      unfold a b r φ
      simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply,
        smul_eq_mul, hs z.2 z.1]
      ring)
  have h' :
      av (μ.prod μ) (fun z => (a z ^ (k+1) - a z ^ k * b z) -
        (2 * k) * (a z ^ (k-1) * r z ^ 2)) = 0 := by
    rw [← h]
    exact av_congr (fun z => by ring)
  unfold a b r at h'
  rw [av_sub, av_sub, av_const_mul,
      av_comp measurePreserving_fst (fun x => B x x ^ (k+1)), av_fubini _] at h'
  simp only [av_const_mul, av_mul_const] at h'
  linarith

private theorem psd_cs {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hs : ∀ x y, B x y = B y x)
    (hp : ∀ x, 0 ≤ B x x) (x y : V) :
    B x y ^ 2 ≤ B x x * B y y := by
  have h : discrim (B x x) (2 * B x y) (B y y) ≤ 0 := by
    apply discrim_le_zero; intro t
    have := hp (t • x + y)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hs y x] at this
    linarith
  unfold discrim at h
  linarith

theorem gaussian_psd_moment (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hs : ∀ x y, B x y = B y x) (hp : ∀ x, 0 ≤ B x x) (k : ℕ) :
    av μ (fun x => B x x ^ k) ≤ (2 * k * av μ (fun x => B x x)) ^ k := by
  let q (x) := B x x
  let M := av μ q
  have hq : Slow q := by unfold q; fun_prop
  have hM : 0 ≤ M := av_nonneg hp hq
  change _ ≤ (2*k*M)^k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [gaussian_quad_step μ B hs k]
    calc
      _ ≤ (1 + 2*k) * (av μ (fun x => q x ^ k) * M) := by
        rw [add_mul, one_mul]
        apply add_le_add le_rfl
        by_cases hz : k = 0
        · simp [hz]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc
          _ ≤ av (μ.prod μ) (fun z => q z.1 ^ k * q z.2) := by
            refine av_mono (fun z => ?_)
            exact (mul_le_mul_of_nonneg_left (psd_cs B hs hp _ _) (pow_nonneg (hp _) _)).trans
              (by rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hz)])
          _ = _ := by rw [av_fubini _]; simp only [M, av_const_mul, av_mul_const]
      _ ≤ (1 + 2*k) * ((2*k*M)^k * M) := by gcongr
      _ = ((1 + 2*k)*M) * (2*k*M)^k := by ring
      _ ≤ _ := by
        rw [pow_succ']
        push_cast
        gcongr <;> linarith

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem gaussian_linear_moment (L : E →ₗ[ℝ] H) (k : ℕ) :
    av μ (fun x => ‖L x‖ ^ (2*k)) ≤
      (2 * k * av μ (fun x => ‖L x‖ ^ 2)) ^ k := by
  simp only [pow_mul, ← real_inner_self_eq_norm_sq]
  exact gaussian_psd_moment μ ((innerₗ H).compl₁₂ L L)
    (fun x y => real_inner_comm (L y) (L x))
    (fun x => show 0 ≤ inner ℝ (L x) (L x) from real_inner_self_nonneg) k

end linear

section bilinear

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  (μ : Measure E) [IsGaussian μ] [Centered μ]
  (ν : Measure F) [IsGaussian ν] [Centered ν]
  {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem gaussian_bilin_moment (B : E →ₗ[ℝ] F →ₗ[ℝ] H) (k : ℕ) :
    av (μ.prod ν) (fun z => ‖B z.1 z.2‖ ^ (2*k)) ≤
      ((2 * k)^2 * av (μ.prod ν) (fun z => ‖B z.1 z.2‖ ^ 2)) ^ k := by
  let P := av ν (fun y => (innerₗ H).compl₁₂ (B.flip y) (B.flip y))
  have p (x x') : P x x' = av ν (fun y => inner ℝ (B x y) (B x' y)) := by
    unfold P
    rw [av_apply_lm, av_apply_lm]
    rfl
  have hs (x x') : P x x' = P x' x := by
    rw [p, p]; exact av_congr (fun _ => real_inner_comm _ _)
  have d (x) : P x x = av ν (fun y => ‖B x y‖ ^ 2) := by
    simp only [p, real_inner_self_eq_norm_sq]
  have hp (x) : 0 ≤ P x x := by rw [d]; exact av_sq_nonneg
  have h := gaussian_psd_moment μ P hs hp k
  have hP : Slow (fun x => P x x) := Slow.bilin P Slow.id Slow.id
  calc
    _ ≤ av μ (fun x => (2 * k)^k * P x x ^ k) := by
      rw [av_fubini _]
      refine av_mono (fun x => ?_) (hg := (Slow.const _).mul (hP.pow k))
      rw [d, ← mul_pow]; exact gaussian_linear_moment ν (B x) k
    _ ≤ (2*k)^k * ((2*k) * av μ (fun x => P x x))^k := by
      rw [av_const_mul]; gcongr
    _ = _ := by
      rw [← mul_pow, ← mul_assoc, ← sq, av_fubini _]
      simp_rw [d]

end bilinear

/-! ### Radial moments -/

section radial

variable {ι : Type*} [Fintype ι]

theorem av_white_dot_mul_dot (u v : ι → ℝ) :
    av (white ι) (fun x => dotProduct u x * dotProduct v x) = dotProduct u v := by
  classical
  have term (i j : ι) :
      av (white ι) (fun x => (u i * x i) * (v j * x j)) = if j = i then u i * v j else 0 := by
    rw [av_congr (g := fun x => (u i * v j) * (x j * x i)) (fun x => by ring),
      av_const_mul, av_white_mul]
    simp
  simp [dotProduct, Finset.sum_mul, Finset.mul_sum, av_sum, term]

theorem av_white_sq_dot (u : ι → ℝ) :
    av (white ι) (fun x => dotProduct u x ^ 2) = dotProduct u u := by
  simp only [sq, av_white_dot_mul_dot]

variable (ι)

theorem av_white_dot :
    av (white ι) (fun x => dotProduct x x) = Fintype.card ι := by
  classical
  simp [dotProduct, av_white_mul]

theorem av_white_radial_step (k : ℕ) :
    av (white ι) (fun x => dotProduct x x ^ (k+1)) =
      (Fintype.card ι + (2:ℝ) * k) * av (white ι) (fun x => dotProduct x x ^ k) := by
  cases k with
  | zero => simp [av_white_dot]
  | succ k =>
    let B : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] ℝ := dotProductBilin ℝ ℝ
    have eb (x y) : B x y = dotProduct x y := rfl
    have h := gaussian_quad_step (white ι) B dotProduct_comm (k+1)
    simp only [eb, av_white_dot, Nat.add_sub_cancel] at h
    rw [h, av_fubini _]
    simp only [av_const_mul, av_white_sq_dot, ← pow_succ]
    ring

theorem av_white_dot_sq :
    av (white ι) (fun x => dotProduct x x ^ 2) =
      (Fintype.card ι + (2:ℝ)) * Fintype.card ι := by
  simpa [av_white_dot] using av_white_radial_step ι 1

open Filter Topology

theorem tendsto_white_radial (k : ℕ) :
    Tendsto (fun m : ℕ => av (white (Fin m)) (fun x => (dotProduct x x / m)^k))
      atTop (𝓝 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := ((tendsto_const_div_atTop_nhds_zero_nat ((2:ℝ)*k)).const_add 1).mul ih
    rw [add_zero, one_mul] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
    simp only [div_pow, av_div_const, av_white_radial_step, Fintype.card_fin]
    have hm' : (m:ℝ) ≠ 0 := by positivity
    rw [pow_succ]
    field_simp

end radial
end OAI.NumberTheory.BSD
