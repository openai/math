module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Moving.Band
public import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-!
# From one direction to all directions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Moving

open Set MeasureTheory Filter Choir
open scoped Topology

open scoped InnerProductSpace ComplexConjugate

section
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

structure Quarter (D : Finset E) : Prop where
  unit (y) : y ∈ D → ‖y‖ = 1
  near (x) : ‖x‖ = 1 → ∃ y ∈ D, ‖x-y‖ ≤ 1/4


theorem quarter_exists [FiniteDimensional ℂ E] : ∃ D : Finset E, Quarter D := by
  obtain ⟨t,h,f,v⟩ := (isCompact_sphere (0 : E) 1).finite_cover_balls
    (by norm_num : (0:ℝ) < 1/4)
  refine ⟨f.toFinset,fun y hy => ?_,fun x hx => ?_⟩
  · simpa using h (f.mem_toFinset.mp hy)
  · obtain ⟨y,hy,b⟩ := mem_iUnion₂.mp (v (show x ∈ _ by simpa using hx))
    exact ⟨y,f.mem_toFinset.mpr hy,(show ‖x-y‖ < 1/4 by rwa [← dist_eq_norm]).le⟩

variable {D : Finset E}

open ContinuousLinearMap

private lemma cross (T : E →L[ℂ] E) (x y : E) :
    ‖⟪T x,y⟫_ℂ‖ ≤ ‖T‖ * ‖x‖ * ‖y‖ :=
  (norm_inner_le_norm ..).trans
    (mul_le_mul_of_nonneg_right (T.le_opNorm _) (norm_nonneg _))

private lemma drift (T : E →L[ℂ] E) {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hd : ‖x-y‖ ≤ 1/4) :
    |(⟪T x,x⟫_ℂ).re - (⟪T y,y⟫_ℂ).re| ≤ ‖T‖/2 := by
  rw [← Complex.sub_re]
  grw [Complex.abs_re_le_norm, norm_sub_le_norm_sub_add_norm_sub _ (⟪T y,x⟫_ℂ),
    ← inner_sub_left, ← map_sub, ← inner_sub_right, cross, cross, hd,hx,hy]
  exact le_of_eq (by ring)

private lemma reach (T : E →L[ℂ] E) (hT : T.IsSymmetric) {ε : ℝ} (he : 0 ≤ ε)
    (hd : Quarter D) (h : ∀ y ∈ D, |(⟪T y,y⟫_ℂ).re| ≤ ε) :
    ‖T‖ ≤ 2 * ε := by
  suffices ‖T‖ ≤ ‖T‖/2 + ε by linarith
  refine (T.norm_eq_iSup_rayleighQuotient hT).le.trans (ciSup_le fun z => ?_)
  by_cases hz : z = 0
  · rw [hz, rayleighQuotient_apply_zero, abs_zero]
    positivity
  have e := (T.image_rayleigh_eq_image_rayleigh_sphere zero_lt_one).le
    (mem_image_of_mem T.rayleighQuotient (show z ∈ ({0}ᶜ : Set E) from hz))
  obtain ⟨x,hx,hxz⟩ := e
  have xu : ‖x‖ = 1 := by simpa using hx
  obtain ⟨y,hy,d⟩ := hd.near x xu
  rw [← hxz, rayleighQuotient, reApplyInnerSelf_apply, xu, one_pow, div_one]
  change |(⟪T x,x⟫_ℂ).re| ≤ _
  conv_lhs => rw [← sub_add_cancel (⟪T x,x⟫_ℂ).re (⟪T y,y⟫_ℂ).re]
  exact (abs_add_le ..).trans (add_le_add (drift T xu (hd.unit y hy) d) (h y hy))

theorem quarter_inner [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace E] [CompleteSpace F] (A : E →L[ℂ] F)
    {ε : ℝ} (he : 0 ≤ ε) (hd : Quarter D)
    (h : ∀ y ∈ D, |‖A y‖^2 - 1| ≤ ε) (x y : E) :
    ‖⟪A x,A y⟫_ℂ - ⟪x,y⟫_ℂ‖ ≤ 2*ε * ‖x‖ * ‖y‖ := by
  let T := (adjoint A).comp A - ContinuousLinearMap.id ℂ E
  have t (x y) : ⟪T x,y⟫_ℂ = ⟪A x,A y⟫_ℂ - ⟪x,y⟫_ℂ := by
    simp [T,inner_sub_left,adjoint_inner_left]
  rw [← t]
  grw [cross, reach T _ he hd]
  · intro z hz
    rw [t,Complex.sub_re]
    simpa [inner_self_eq_norm_sq_to_K, sq, hd.unit z hz] using h z hz
  · intro u v
    change ⟪T u,v⟫_ℂ = ⟪u,T v⟫_ℂ
    rw [t]
    simp [T,inner_sub_right,adjoint_inner_right]

private lemma radial (f : E → ℝ) (hs : ∀ (z : ℂ) (x : E), f (z • x) = ‖z‖ * f x)
    (K : ℝ) (h : ∀ y, ‖y‖ = 1 → f y ≤ K) (x : E) : f x ≤ K * ‖x‖ := by
  by_cases hx : x = 0
  · subst x
    have := hs 0 0
    simp_all
  have g := h ((↑‖x‖ : ℂ)⁻¹ • x) (norm_smul_inv_norm (𝕜 := ℂ) hx)
  rwa [hs, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      inv_mul_le_iff₀ (norm_pos_iff.mpr hx), mul_comm] at g

theorem quarter_seminorm [FiniteDimensional ℂ E]
    (f : E → ℝ) (hs : ∀ (z : ℂ) (x : E), f (z • x) = ‖z‖ * f x)
    (add : ∀ x y, f (x+y) ≤ f x + f y) (hc : Continuous f)
    (hd : Quarter D) (h : ∀ y ∈ D, f y ≤ 4) (x : E) :
    f x ≤ 16/3 * ‖x‖ := by
  apply radial f hs
  intro v hv
  have vu : v ∈ Metric.sphere (0:E) 1 := by simpa using hv
  obtain ⟨w,hw,b⟩ := (isCompact_sphere _ _).exists_isMaxOn ⟨v,vu⟩ hc.continuousOn
  refine (b vu).trans ?_
  by_cases neg : f w < 0
  · linarith
  obtain ⟨y,hy,d⟩ := hd.near w (by simpa using hw)
  have l := radial f hs _ (fun u hu => b (by simpa using hu)) (w-y)
  have a := (add (w-y) y).trans (add_le_add
    (l.trans (mul_le_mul_of_nonneg_left d (not_lt.mp neg))) (h y hy))
  rw [sub_add_cancel] at a
  linarith
end

section
variable {n : ℕ}

private def plain : Sq n →ₗ[ℂ] EuclideanSpace ℂ (Fin n × Fin n) where
  toFun M := WithLp.toLp 2 (fun p => M p.1 p.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def flatMap : Sq n →ₗ[ℂ] EuclideanSpace ℂ (Fin n × Fin n) :=
  (Real.sqrt n)⁻¹ • plain

private theorem corr_inner (M A : Sq n) : corr M A = ⟪flatMap A, flatMap M⟫_ℂ := by
  rw [flatMap, LinearMap.smul_apply, LinearMap.smul_apply]
  rw [← Complex.coe_smul (Real.sqrt n)⁻¹, ← Complex.coe_smul (Real.sqrt n)⁻¹,
    inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_ofReal,
    ← Complex.ofReal_mul, ← sq, inv_pow, Real.sq_sqrt (by positivity)]
  simp [PiLp.inner_apply, Fintype.sum_prod_type, plain, corr, div_eq_inv_mul]

theorem corr_self (M : Sq n) : corr M M = (↑(power M / n):ℂ) := by
  simp [corr, Complex.mul_conj, Complex.normSq_eq_norm_sq, power]

private lemma flat_sq (M : Sq n) : ‖flatMap M‖ ^ 2 = power M / n := by
  apply Complex.ofReal_injective
  rw [← corr_self, corr_inner, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
  rfl
end

variable {I : Type} [Fintype I]
variable (P : Profile) (J : ℝ) (q : Pitch) (X : I → Voice) (y : ℝ)

/-- Good on a net. -/
def Locks : Prop :=
  ∃ D : Finset (Notes X), Quarter D ∧ ∀ x ∈ D,
    let M := model P J q y (mix X (readNotes X x))
    |power M / N J q - 1| ≤ loss q ∧ flux M / N J q ≤ 4^4

variable {P J q}

omit [Fintype I] in
theorem array_linear {f : (I → ℂ) → ℝ → ℂ}
    (H : Range P J q)
    (h : ∀ u ∈ q.range, IsLinearMap ℂ fun a => f a u) :
    IsLinearMap ℂ (fun a => array J q (f a)) := by
  refine ⟨fun a b => ?_, fun z a => ?_⟩
  · ext i j : 2
    simp only [array, Matrix.of_apply, Matrix.add_apply, ← mul_add]
    congr 1
    exact (h _ (H.test_pos i j)).map_add ..
  · ext i j : 2
    have hz : ∀ u ∈ q.range, f (z • a) u = z * f a u := fun _ hu => (h _ hu).map_smul ..
    simp only [array, Matrix.of_apply, Matrix.smul_apply, hz _ (H.test_pos i j), smul_eq_mul]
    exact mul_left_comm ..

def models (H : Range P J q) : (I → ℂ) →ₗ[ℂ] Sq (N J q) :=
  IsLinearMap.mk' (fun a => model P J q y (mix X a))
    (array_linear H (fun _ hu => Z_linear P X H.valid hu y))

variable {X y}

theorem Locks.reference (g : Locks P J q X y) (H : Range P J q) (a b : I → ℂ) :
    ‖corr (model P J q y (mix X a)) (model P J q y (mix X b)) - pairing X a b‖ ≤
      2 * h X a * h X b * loss q := by
  obtain ⟨D,hd,d⟩ := g
  let F := LinearMap.toContinuousLinearMap (flatMap ∘ₗ models X y H ∘ₗ readNotes X)
  rw [corr_inner, pairing_write, ← mix_patch X a, ← mix_patch X b]
  refine (quarter_inner F (loss_pos H.valid).le hd ?_ (writeNotes X b)
    (writeNotes X a)).trans ?_
  · intro x hx
    change |‖flatMap _‖^2 - 1| ≤ _
    rw [flat_sq]
    exact (d x hx).1
  · rw [h_write,h_write]
    exact le_of_eq (by ring)

theorem Locks.high (g : Locks P J q X y) (H : Range P J q)
    (f : Sq (N J q) → ℝ) (hc : Continuous f)
    (hs : ∀ (z : ℂ) M, f (z • M) = ‖z‖ * f M)
    (add : ∀ A B, f (A+B) ≤ f A + f B)
    (four : ∀ A, f A ^ 4 = flux A / N J q)
    (a : I → ℂ) : f (model P J q y (mix X a)) ≤ 16/3 * h X a := by
  obtain ⟨D,hd,d⟩ := g
  let F := models X y H ∘ₗ readNotes X
  rw [← mix_patch, ← h_write]
  refine quarter_seminorm (fun x => f (F x)) ?_ ?_ ?_ hd ?_ _
  · intro z x
    rw [map_smul,hs]
  · intro u v
    rw [map_add]
    exact add ..
  · exact hc.comp F.continuous_of_finiteDimensional
  · intro x hx
    have s : f (F x)^4 ≤ 4^4 := by rw [four]; exact (d x hx).2
    exact le_of_not_gt fun e => s.not_gt (pow_lt_pow_left₀ e (by norm_num) (by decide))

def lengthAt (θ : ℝ) (m : ℕ) (T : ℝ) := θ * Real.log T / (20*m)

variable {θ T : ℝ} {m : ℕ}

lemma length_tend (ht : 0 < θ) (hm : 0 < m) : Tendsto (lengthAt θ m) atTop atTop :=
  (Real.tendsto_log_atTop.const_mul_atTop ht).atTop_div_const (by positivity)

lemma length_ratio (ht : 0 < θ) (hm : 0 < m) (hT : 1 < T) :
    Real.log T / lengthAt θ m T = 20*m / θ := by
  have := Real.log_pos hT
  unfold lengthAt
  field_simp

lemma length_order (hm : 0 < m) (hT : 0 < T) :
    Real.exp (5 * (↑(4*m : ℕ) : ℝ) * lengthAt θ m T) = T ^ θ := by
  rw [Real.rpow_def_of_pos hT,lengthAt]
  congr 1
  push_cast
  field_simp
  ring

private lemma bounded_play (X : I → Voice) : ∃ A : ℝ, ∀ x : Notes X, ‖x‖ = 1 →
    ∀ i, ‖readNotes X x i‖ ≤ A := by
  let F := LinearMap.toContinuousLinearMap (readNotes X)
  refine ⟨‖F‖,fun x hx i => (norm_le_pi_norm _ _).trans ((F.le_opNorm x).trans ?_)⟩
  rw [hx, mul_one]

theorem locks_event (hs : Spacing P J) (X : I → Voice) (ht : 0 < θ)
    (hm : 0 < m) (he : Even m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T in atTop, ∀ q : Pitch,
      q.L = lengthAt θ m T → Regime P J q →
      Outside (ordinates T (T ^ θ)) (C * loss q ^ m) (Locks P J q X) := by
  obtain ⟨k,rfl⟩ : ∃ k, m = 2*k := even_iff_exists_two_mul.mp he
  obtain ⟨D,hd⟩ := quarter_exists (E := Notes X)
  obtain ⟨A,hA⟩ := bounded_play X
  have := cardFee_nonneg hs.j_pos k
  refine ⟨Fintype.card D * cardFee J k,by positivity,?_⟩
  have law := twin_law (gaussian.realized P I X).mixed A (4*(2*k)) k
  filter_upwards [(length_tend ht hm).eventually law, eventually_gt_atTop 0] with T g hT q hq H
  have tw := g q hq H.valid T (T ^ θ) (by rw [hq, length_order hm hT])
  rw [mul_assoc]
  refine (outside_all (fun x : D => band_event X H
    ((h_read X x).trans (hd.unit _ x.2)) (hA _ (hd.unit _ x.2)) tw)).weaken le_rfl ?_
  exact fun y hy => ⟨D,hd,fun x hx => hy ⟨x,hx⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Moving
