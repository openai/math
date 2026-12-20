module
public import OAI.NumberTheory.BSD.C09.Spread.Defs
import OAI.NumberTheory.BSD.C09.Spread.Test
import OAI.NumberTheory.BSD.C09.Quaternion.SchurDet

/-!
# Structural properties of mixed volumes and exit bounds

* elimination of a partition of the spread indices;
* reindexing and factorization;
* rescaling of the spread or background-free ordinary indices;
* vanishing, including `exitBound_eq_zero` with all indices spread.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped Matrix Matrix.Norms.Frobenius Quaternion RealInnerProductSpace Topology

namespace OAI.NumberTheory.BSD.C09.Numerics

open Sum Function Filter QHerm

variable {ι κ η σ : Type} [Fintype ι] [Fintype κ] [Fintype η] [Fintype σ]
variable (N : Numerics) (P : WGraph ι)

section Eliminate
variable {D : QHerm (ι ⊕ κ)} {f : η → κ} {g : σ → κ}

/-- Elimination of a spread subblock. -/
theorem mixedV_schur (h : Bijective (Sum.elim f g))
    (hf : (D.submatrix (inr ∘ f)).PD) :
    N.mixedV P D =
      (D.submatrix (inr ∘ f)).det ^ N.a *
        N.mixedV P (D.schur (inr ∘ f) (Sum.map id g)) := by
  let S := D.schur (inr ∘ f) (Sum.map id g)
  have he : S.submatrix inr = (D.submatrix inr).schur f g :=
    submatrix_schur ..
  have he' : (D.submatrix inr).PD ↔ (S.submatrix inr).PD :=
    he ▸ pd_iff_schur_of_pd h hf
  change _ = _ * N.mixedV P S
  by_cases hp : (D.submatrix inr).PD
  · rw [N.mixedV_of_PD P hp, N.mixedV_of_PD P (he'.mp hp)]
    have e : S.schur inr inl = D.schur inr inl := by
      rw [schur_schur' hf (he'.mp hp)]
      rw [show Sum.elim (inr ∘ f) (Sum.map (@id ι) g ∘ inr) = inr ∘ Sum.elim f g by
        ext (i|i) : 1 <;> rfl, schur_comp_bijective D _ _ h]
      rfl
    rw [det_schur (D := D.submatrix inr) h hf, mul_pow, mul_assoc, he, e]
    rfl
  · rw [N.mixedV_of_not_PD P hp, N.mixedV_of_not_PD P (he'.not.mp hp), mul_zero]

theorem exitBound_schur (h : Bijective (Sum.elim f g))
    (hf : (D.submatrix (inr ∘ f)).PD) (b : σ) (r x : ℝ) :
    N.exitBound P D (g b) r x =
      (D.submatrix (inr ∘ f)).det ^ N.a *
        N.exitBound P (D.schur (inr ∘ f) (Sum.map id g)) b r x := by
  have hsub := submatrix_exitTest D (g b) r x
    (fun i => (Sum.elim_injective.mp h.injective).2.2 i b)
  rw [exitBound, exitBound, N.mixedV_schur _ h (show
    ((D.exitTest (g b) r x).submatrix (inr ∘ f)).PD from hsub ▸ hf),
    hsub, schur_exitTest D h.injective, mul_left_comm]

end Eliminate

section Reindex

variable [N.CenterBasic]
variable (D : QHerm (ι ⊕ κ))

theorem mixedV_reindex (e : η ≃ ι) (f : σ ≃ κ) :
    N.mixedV (P.sub e) (D.submatrix (Sum.map e f)) = N.mixedV P D := by
  let E := D.submatrix (Sum.map e f)
  have he : E.submatrix inr = (D.submatrix inr).submatrix f := rfl
  have hp : (E.submatrix inr).PD ↔ (D.submatrix inr).PD :=
    by rw [he, submatrix_pd_iff f.bijective]
  have hs : E.schur inr inl = (D.schur inr inl).submatrix e := by
    rw [submatrix_schur]
    exact schur_comp_bijective D inr (inl ∘ e) f.bijective
  change N.mixedV _ E = _
  by_cases h : (E.submatrix inr).PD
  · rw [N.mixedV_of_PD _ h, N.mixedV_of_PD P (hp.mp h), hs, he,
      det_submatrix_equiv, N.V_reindex]
  · rw [N.mixedV_of_not_PD _ h, N.mixedV_of_not_PD P (hp.not.mp h)]

theorem mixedV_bijective {e : η → ι} {f : σ → κ} (he : Bijective e) (hf : Bijective f) :
    N.mixedV (P.sub e) (D.submatrix (Sum.map e f)) = N.mixedV P D :=
  N.mixedV_reindex P D (Equiv.ofBijective e he) (Equiv.ofBijective f hf)

theorem exitBound_bijective {e : η → ι} {f : σ → κ}
    (he : Bijective e) (hf : Bijective f) (b : σ) (r x : ℝ) :
    N.exitBound (P.sub e) (D.submatrix (Sum.map e f)) b r x =
      N.exitBound P D (f b) r x := by
  have he' : (P.sub e).join 0 = (P.join 0).sub (Sum.map e (@id Unit)) :=
    Edges.ext (by rintro (i|i) (j|j) <;> rfl)
  rw [exitBound, exitBound, exitTest_submatrix D e hf.injective, he',
    N.mixedV_bijective _ _ (he.sumMap bijective_id) hf]

theorem exitBound_reindex (e : η ≃ ι) (f : σ ≃ κ) (b : σ) (r x : ℝ) :
    N.exitBound (P.sub e) (D.submatrix (Sum.map e f)) b r x =
      N.exitBound P D (f b) r x :=
  N.exitBound_bijective _ _ e.bijective f.bijective b r x

end Reindex

section Scale

theorem mixedV_weight [N.CenterBasic] (D : QHerm (ι ⊕ κ))
    {u : ι → ℝ} {w : κ → ℝ} (hu : ∀ i, 0 < u i) (hw : ∀ i, w i ≠ 0)
    (h : ∀ i j, u i ≠ 1 → P i j = 0) :
    N.mixedV P (D.weight (Sum.elim u w)) =
      (∏ i, u i ^ 2) * (∏ i, w i ^ 2) ^ N.a * N.mixedV P D := by
  let E := D.weight (Sum.elim u w)
  have he : E.submatrix inr = (D.submatrix inr).weight w := rfl
  have hp : (E.submatrix inr).PD ↔ (D.submatrix inr).PD := by
    rw [he, weight_pd_iff _ hw]
  change N.mixedV P E = _
  by_cases hd : (D.submatrix inr).PD
  · rw [N.mixedV_of_PD P hd, N.mixedV_of_PD P (hp.mpr hd),
      he, det_weight, mul_pow]
    have hs : E.schur inr inl = (D.schur inr inl).weight u :=
      schur_weight D inr inl (w := Sum.elim u w) hw
    rw [hs, N.V_weight _ _ hu h, ← Finset.prod_pow]
    ring
  · rw [N.mixedV_of_not_PD P (hp.not.mpr hd), N.mixedV_of_not_PD P hd, mul_zero]

variable [N.CenterBasic]

theorem mixedV_weight_ord (D : QHerm (ι ⊕ κ)) {u : ι → ℝ} (hu : ∀ i, 0 < u i)
    (h : ∀ i j, u i ≠ 1 → P i j = 0) :
    N.mixedV P (D.weight (Sum.elim u 1)) =
      (∏ i, u i ^ 2) * N.mixedV P D := by
  rw [N.mixedV_weight P D hu (by simp) h]; simp

theorem mixedV_weight_spread (D : QHerm (ι ⊕ κ)) {w : κ → ℝ}
    (hw : ∀ i, w i ≠ 0) :
    N.mixedV P (D.weight (Sum.elim 1 w)) =
      (∏ i, w i ^ 2) ^ N.a * N.mixedV P D := by
  rw [N.mixedV_weight P D (by simp) hw (by simp)]; simp

theorem exitBound_weight (D : QHerm (ι ⊕ κ)) (b : κ) (r x : ℝ)
    {w : κ → ℝ} (hw : ∀ i, 0 < w i) :
    N.exitBound P (D.weight (Sum.elim 1 w)) b (w b ^ 2 * r) x =
      (∏ i, w i ^ 2) ^ N.a * N.exitBound P D b r x := by
  classical
  have hne (i) : update w b 1 i ≠ 0 := by
    by_cases h : i = b
    · simp [h]
    · rw [update_of_ne h]; exact (hw i).ne'
  have he : ∏ i, w i = w b * ∏ i ∈ Finset.univ \ {b}, w i := by
    simpa using Finset.prod_update_of_mem (Finset.mem_univ b) w (w b)
  rw [exitBound, exitBound, exitTest_weight D b _ _ w (hw b),
    N.mixedV_weight_spread _ _ hne, Finset.prod_pow, Finset.prod_pow, he,
    Finset.prod_update_of_mem (Finset.mem_univ b), one_mul,
    mul_pow, mul_pow, mul_pow]
  ring

end Scale

theorem mixedV_empty [IsEmpty κ] (D : QHerm (ι ⊕ κ)) :
    N.mixedV P D = N.V P (D.submatrix inl) := by
  rw [N.mixedV_of_PD P (pd_isEmpty _), det_isEmpty, one_pow, one_mul, schur_empty]

section Bounds

variable [N.CenterBasic]

theorem mixedV_nonneg (D : QHerm (ι ⊕ κ)) : 0 ≤ N.mixedV P D := by
  by_cases hp : (D.submatrix inr).PD
  · rw [N.mixedV_of_PD P hp]
    exact mul_nonneg (pow_nonneg (det_nonneg _) _) (N.V_nonneg ..)
  · rw [N.mixedV_of_not_PD P hp]

theorem exitBound_nonneg (D : QHerm (ι ⊕ κ)) (b : κ) {r : ℝ} (hr : 0 ≤ r) (x : ℝ) :
    0 ≤ N.exitBound P D b r x :=
  mul_nonneg (pow_nonneg hr _) (N.mixedV_nonneg ..)

theorem exitError_nonneg [DecidableEq κ] (D : QHerm (ι ⊕ κ)) (b : κ)
    {r : ℝ} (hr : 0 < r) (n : ℕ) :
    0 ≤ N.exitError P D b r n :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (N.V_nonneg ..)
    (Finset.prod_nonneg fun _ _ => (exitLength_pos _ hr _).le)

variable {D : QHerm (ι ⊕ κ)}

/-- Mixed volume must vanish unless the spread block plus any one
individual is positive definite. -/
theorem pd_of_mixedV [Subsingleton η] (h : N.mixedV P D ≠ 0) (e : η → ι) :
    (D.submatrix (Sum.map e id)).PD := by
  have hp : (D.submatrix inr).PD := by
    by_contra h'
    exact h (N.mixedV_of_not_PD P h')
  rw [pd_iff_schur bij_rl]
  refine ⟨hp, ?_⟩
  rw [schur_submatrix,
    show Sum.map e (@id κ) ∘ inr = inr by rfl,
    show Sum.map e (@id κ) ∘ inl = inl ∘ e by rfl, ← submatrix_schur]
  let S := D.schur inr inl
  classical
  have he : S.submatrix e = diagonal (S.diag ∘ e) := by
    ext i j : 2
    simp [Subsingleton.elim i j]
  change (S.submatrix e).PD
  rw [he]
  apply pd_diagonal
  intro i
  by_contra! hn
  apply h
  rw [N.mixedV_of_PD P hp, N.V_eq_zero P (i := e i), mul_zero]
  exact mul_nonpos_of_nonneg_of_nonpos (N.a_pos.le) hn

theorem mixedV_eq_zero [Subsingleton ι] (h : ¬ D.PD) :
    N.mixedV P D = 0 := by
  by_contra! hn
  exact h (by simpa using N.pd_of_mixedV P hn id)

theorem exitBound_eq_zero' (b : κ) {r : ℝ} (hr : 0 < r)
    (h : ¬ (D.submatrix inr - spike b r).PD) (x : ℝ) :
    N.exitBound P D b r x = 0 := by
  apply mul_eq_zero_of_right
  by_contra hn
  let e : Empty → ι := isEmptyElim
  have : Subsingleton (Empty ⊕ Unit) :=
    ⟨by rintro (i|i) (j|j) <;> first | exact isEmptyElim i | exact isEmptyElim j | rfl⟩
  have hp : ((D.submatrix (Sum.map e id)).exitTest b r x).PD := by
    rw [exitTest_submatrix D e injective_id]
    exact N.pd_of_mixedV _ hn _
  have hq := (pd_of_exitTest hr hp).submatrix (f := inr) inr_injective
  rw [submatrix_sub, submatrix_spike b r inr_injective] at hq
  exact h hq

theorem exitBound_eq_zero [IsEmpty ι] (b : κ) {r : ℝ} (hr : 0 < r)
    (h : ¬ (D - spike (inr b) r).PD) (x : ℝ) :
    N.exitBound P D b r x = 0 := by
  have hb : Bijective (inr : κ → ι ⊕ κ) :=
    ⟨inr_injective, by rintro (i|i); exact isEmptyElim i; exact ⟨i,rfl⟩⟩
  rw [← submatrix_pd_iff hb, submatrix_sub,
    submatrix_spike b r inr_injective] at h
  exact N.exitBound_eq_zero' P b hr h x

theorem mixedV_allSpread [IsEmpty ι] (hp : (D.submatrix inr).PD) :
    N.mixedV P D = (D.submatrix inr).det ^ N.a := by
  classical
  have he : D.schur inr inl = diagonal 0 := by ext i : 2; exact isEmptyElim i
  rw [N.mixedV_of_PD P hp, he, Subsingleton.elim P 0, N.V_zero_diagonal]
  simp

theorem mixedV_allSpread' [IsEmpty ι] (h : D.PD) :
    N.mixedV P D = D.det ^ N.a := by
  have hb : Bijective (inr : κ → ι ⊕ κ) :=
    ⟨inr_injective, by rintro (i|i); exact isEmptyElim i; exact ⟨i,rfl⟩⟩
  rw [N.mixedV_allSpread P (h.submatrix inr_injective), det_submatrix_bijective D hb]

end Bounds

section Continuous
variable [N.SpreadBase]

theorem mixedV_continuous : Continuous (N.mixedV (κ := κ) P) :=
  (N.mixedV_lipschitz P).continuous

theorem exitBound_tendsto (b : κ) {α : Type*} {l : Filter α}
    {D : α → QHerm (ι ⊕ κ)} {D₀} {r x : α → ℝ} {r₀ x₀}
    (hD : Tendsto D l (𝓝 D₀)) (hr₀ : 0 < r₀)
    (hr : Tendsto r l (𝓝 r₀)) (hx : Tendsto x l (𝓝 x₀)) :
    Tendsto (fun i => N.exitBound P (D i) b (r i) (x i)) l (𝓝 (N.exitBound P D₀ b r₀ x₀)) :=
  (hr.pow _).mul (((N.mixedV_continuous _).tendsto _).comp (tendsto_exitTest b hD hr₀ hr hx))

theorem exitBound_continuous (D : QHerm (ι ⊕ κ)) (b : κ) {r : ℝ} (hr : 0 < r) :
    Continuous (N.exitBound P D b r) :=
  continuous_iff_continuousAt.mpr fun _ =>
    N.exitBound_tendsto P b tendsto_const_nhds hr tendsto_const_nhds tendsto_id

end Continuous

section Join
variable [N.CenterBasic]

theorem mixedV_join (Q : WGraph η) (D : QHerm (ι ⊕ κ)) (E : QHerm (η ⊕ σ)) :
    N.mixedV (P.join Q) ((D.block 0 E).submatrix (Equiv.sumSumSumComm ι η κ σ)) =
      N.mixedV P D * N.mixedV Q E := by
  classical
  let H := (D.block 0 E).submatrix (Equiv.sumSumSumComm ι η κ σ)
  change N.mixedV _ H = _
  have hl : H.submatrix inl = (D.submatrix inl).block 0 (E.submatrix inl) := by
    ext (i|i) (j|j) : 2 <;> rfl
  have hr : H.submatrix inr = (D.submatrix inr).block 0 (E.submatrix inr) := by
    ext (i|i) (j|j) : 2 <;> rfl
  have hm : H.off inl inr = Matrix.fromBlocks (D.off inl inr) 0 0 (E.off inl inr) := by
    ext (i|i) (j|j) : 1 <;> first | rfl | exact star_zero _
  by_cases hp : (H.submatrix inr).PD
  · obtain ⟨hd, he⟩ : (D.submatrix inr).PD ∧ (E.submatrix inr).PD :=
      block_zero_pd.mp (hr ▸ hp)
    have hs : H.schur inr inl = (D.schur inr inl).block 0 (E.schur inr inl) := by
      rw [schur_eq, schur_eq, schur_eq, hl, hr, hm, inv_block_zero hd.isUnit he.isUnit,
        cong_block, Matrix.mul_zero, Matrix.zero_mul, ← block_sub, sub_zero]
    rw [N.mixedV_of_PD _ hp, N.mixedV_of_PD _ hd, N.mixedV_of_PD _ he,
      hr, det_block_zero, mul_pow, hs, N.V_join]
    ring
  · rw [N.mixedV_of_not_PD _ hp]
    rw [hr, block_zero_pd, not_and_or] at hp
    rcases hp with h | h
    · rw [N.mixedV_of_not_PD _ h, zero_mul]
    · rw [N.mixedV_of_not_PD _ h, mul_zero]

end Join

section Shear
variable [DecidableEq ι] [DecidableEq κ]

/-- Adding spread inputs into ordinary coordinates by a shear does not change
mixed volume. -/
theorem mixedV_shear (D : QHerm (ι ⊕ κ)) (X : Matrix ι κ ℍ) :
    N.mixedV P (D.cong (Matrix.fromBlocks 1 X 0 (1 : Matrix κ κ ℍ))) = N.mixedV P D := by
  let E := D.cong (Matrix.fromBlocks 1 X 0 (1 : Matrix κ κ ℍ))
  let e := Equiv.sumComm κ ι
  have hM : (Matrix.fromBlocks 1 X 0 (1 : Matrix κ κ ℍ)).submatrix e e = shear X := by
    ext (i|i) (j|j) : 1 <;> rfl
  have he : E.submatrix e = (D.submatrix e).cong (shear X) := by
    apply ext
    dsimp only [E]
    rw [submatrix_m, cong_m, cong_m, submatrix_m, ← hM, Matrix.conjTranspose_submatrix,
      Matrix.submatrix_mul _ _ _ _ _ e.bijective,
      Matrix.submatrix_mul _ _ _ _ _ e.bijective]
  have hr : E.submatrix inr = D.submatrix inr := by
    change (E.submatrix e).submatrix inl = _
    rw [he, submatrix_cong_shear]; rfl
  change N.mixedV P E = _
  by_cases hp : (D.submatrix inr).PD
  · have hp' : (E.submatrix inr).PD := by rw [hr]; exact hp
    have hs : E.schur inr inl = D.schur inr inl := by
      change (E.submatrix e).schur inl inr = _
      rw [he, schur_cong_shear]
      · rfl
      · exact hp.isUnit
    rw [N.mixedV_of_PD P hp', N.mixedV_of_PD P hp, hr, hs]
  · have hp' : ¬ (E.submatrix inr).PD := by rw [hr]; exact hp
    rw [N.mixedV_of_not_PD P hp', N.mixedV_of_not_PD P hp]

end Shear

end OAI.NumberTheory.BSD.C09.Numerics
