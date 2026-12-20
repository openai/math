module
public import OAI.NumberTheory.BSD.C09.Quaternion.Defs

/-!
## Basic properties of quaternionic Hermitian matrices

Topology (basic maps continuous), order and positive definiteness,
rank one matrices, congruence and principal restriction, diagonals and
weighting. Unit and inverse properties for positive definite matrices.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped Matrix Matrix.Norms.Frobenius Quaternion RealInnerProductSpace
open Function

variable {ι κ η : Type*}

namespace OAI.NumberTheory.BSD

@[fun_prop]
theorem QCol.continuous_ofFun : Continuous (ofFun (ι := ι)) :=
  continuous_matrix fun i _ => continuous_apply i

theorem QCol.e_ne_zero [DecidableEq ι] (i : ι) : e i ≠ 0 := by
  intro h
  simpa using congrArg (fun x : QCol ι => x i ()) h

@[simp] theorem QCol.norm_e [Fintype ι] [DecidableEq ι] (i : ι) : ‖e i‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Matrix.frobenius_norm_sq]
  simp [apply_ite (‖·‖), ite_pow]

namespace QHerm

section Continuous
variable [Fintype ι]

@[fun_prop] theorem continuous_off (f : κ → ι) (g : η → ι) :
    Continuous (fun A : QHerm ι => A.off f g) :=
  continuous_m.matrix_submatrix f g

@[fun_prop] theorem continuous_submatrix [Fintype κ] (f : κ → ι) :
    Continuous (fun A : QHerm ι => A.submatrix f) :=
  continuous_iff.mpr (continuous_off f f)

@[fun_prop] theorem continuous_diag : Continuous (diag (ι := ι)) :=
  continuous_pi fun i => Quaternion.continuous_re.comp (continuous_m.matrix_elem i i)

@[fun_prop] theorem continuous_diagonal [DecidableEq ι] :
    Continuous (diagonal (ι := ι)) :=
  continuous_iff.mpr (Continuous.matrix_diagonal
    (continuous_pi fun i => Quaternion.continuous_coe.comp (continuous_apply i)))

@[fun_prop] theorem continuous_scalar : Continuous scalar :=
  continuous_iff.mpr (continuous_matrix fun _ _ => Quaternion.continuous_coe)

@[fun_prop] theorem continuous_rankOne : Continuous (rankOne (ι := ι)) :=
  continuous_iff.mpr (continuous_id'.matrix_mul continuous_id'.matrix_conjTranspose)

@[fun_prop] theorem continuous_trace : Continuous (trace (ι := ι)) :=
  Quaternion.continuous_re.comp continuous_m.matrix_trace

@[fun_prop] theorem continuous_weight :
    Continuous (fun p : QHerm ι × (ι → ℝ) => p.1.weight p.2) :=
  continuous_iff.mpr (continuous_matrix fun i j =>
    (((continuous_apply i).comp continuous_snd).mul ((continuous_apply j).comp continuous_snd)).smul
      ((continuous_m.matrix_elem i j).comp continuous_fst))

@[fun_prop] theorem continuous_block [Fintype κ] :
    Continuous (fun p : QHerm ι × Matrix ι κ ℍ × QHerm κ => p.1.block p.2.1 p.2.2) :=
  continuous_iff.mpr ((continuous_m.comp continuous_fst).matrix_fromBlocks
    continuous_snd.fst continuous_snd.fst.matrix_conjTranspose (continuous_m.comp continuous_snd.snd))

@[fun_prop] theorem continuous_aug :
    Continuous (fun p : QHerm ι × QCol ι × ℝ => p.1.aug p.2.1 p.2.2) := by
  unfold aug
  fun_prop

@[fun_prop] theorem continuous_cong [Fintype κ] :
    Continuous (fun p : QHerm ι × Matrix κ ι ℍ => p.1.cong p.2) :=
  continuous_iff.mpr ((continuous_snd.matrix_mul (continuous_m.comp continuous_fst)).matrix_mul
    continuous_snd.matrix_conjTranspose)

@[fun_prop] theorem continuous_eval :
    Continuous (fun p : QHerm ι × QCol ι => p.1.eval p.2) :=
  continuous_snd.inner ((continuous_m.comp continuous_fst).matrix_mul continuous_snd)

end Continuous

section RankOne

theorem rankOne_apply (x : QCol ι) (i j : ι) :
    rankOne x i j = x i () * star (x j ()) := by
  simp [Matrix.mul_apply]

@[simp] theorem diag_rankOne (x : QCol ι) (i : ι) :
    (rankOne x).diag i = ‖x i ()‖ ^ 2 := by
  rw [diag, rankOne_apply, Quaternion.self_mul_star, Quaternion.re_coe,
    Quaternion.normSq_eq_norm_mul_self, sq]

@[simp] theorem rankOne_zero : rankOne (0 : QCol ι) = 0 := by
  apply ext; simp

@[simp] theorem rankOne_neg (x : QCol ι) : rankOne (-x) = rankOne x := by
  apply ext; simp

theorem rankOne_smul (r : ℝ) (x : QCol ι) :
    rankOne (r • x) = r ^ 2 • rankOne x := by
  apply ext
  simp [smul_smul, sq]

variable [Fintype ι]

theorem eval_rankOne (x y : QCol ι) :
    (rankOne x).eval y = ‖xᴴ * y‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.qInner_mul_left, Matrix.conjTranspose_conjTranspose,
    ← Matrix.mul_assoc, eval, rankOne_m]

theorem rankOne_nonneg (x : QCol ι) : 0 ≤ rankOne x :=
  nonneg_iff.mpr fun y => by rw [eval_rankOne]; exact sq_nonneg _

@[simp] theorem norm_rankOne (x : QCol ι) : ‖rankOne x‖ = ‖x‖ ^ 2 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (sq_nonneg _), ← norm_m,
    Matrix.frobenius_norm_sq, Matrix.frobenius_norm_sq]
  simp only [rankOne_apply, norm_mul, norm_star, mul_pow, Fintype.sum_unique]
  rw [sq (∑ _, _), Finset.sum_mul_sum]

@[simp] theorem inner_one [DecidableEq ι] (A : QHerm ι) :
    ⟪A, 1⟫ = A.trace := by
  simp [inner_eq_qtr, trace]

@[simp] theorem trace_rankOne (x : QCol ι) : (rankOne x).trace = ‖x‖ ^ 2 := by
  classical
  rw [← inner_one, rankOne_inner, eval_one]

end RankOne

section Bounds
variable [Fintype ι] {A B : QHerm ι} {r : ℝ}

theorem PD.mono (ha : A.PD) (hab : A ≤ B) : B.PD :=
  fun x hx => (ha x hx).trans_le (hab x)

theorem PD.add_nonneg (ha : A.PD) (hb : 0 ≤ B) : (A + B).PD :=
  ha.mono (le_add_of_nonneg_right hb)

theorem PD.nonneg_add (hb : B.PD) (ha : 0 ≤ A) : (A + B).PD :=
  hb.mono (le_add_of_nonneg_left ha)

theorem PD.add (ha : A.PD) (hb : B.PD) : (A + B).PD :=
  ha.add_nonneg hb.nonneg

theorem PD.smul (ha : A.PD) (hr : 0 < r) : (r • A).PD := by
  intro x hx
  rw [eval_smul]
  exact mul_pos hr (ha x hx)

theorem abs_eval_le (A : QHerm ι) (x : QCol ι) :
    |A.eval x| ≤ ‖A‖ * ‖x‖ ^ 2 := by
  rw [← inner_rankOne, ← norm_rankOne]
  exact abs_real_inner_le_norm ..

theorem le_norm_smul [DecidableEq ι] (A : QHerm ι) : A ≤ ‖A‖ • (1 : QHerm ι) := by
  intro x
  rw [eval_smul, eval_one]
  exact le_trans (le_abs_self _) (abs_eval_le A x)

theorem eval_smul_vec (A : QHerm ι) (r : ℝ) (x : QCol ι) :
    A.eval (r • x) = r ^ 2 * A.eval x := by
  rw [← inner_rankOne, rankOne_smul, real_inner_smul_right, inner_rankOne]

theorem le_iff_unit : A ≤ B ↔ ∀ x : QCol ι, ‖x‖ = 1 → A.eval x ≤ B.eval x := by
  refine ⟨fun h x _ => h x, fun h x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have he := h (‖x‖⁻¹ • x) (by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hp.ne'])
  rw [eval_smul_vec, eval_smul_vec] at he
  exact le_of_mul_le_mul_left he (by positivity)

theorem PD.lower_bound [DecidableEq ι] (ha : A.PD) :
    ∃ r : ℝ, 0 < r ∧ r • (1 : QHerm ι) ≤ A := by
  by_cases hs : (Metric.sphere (0 : QCol ι) 1).Nonempty
  · obtain ⟨x, hx, h⟩ := (isCompact_sphere _ _).exists_isMinOn hs
      (f := A.eval) (by fun_prop)
    rw [mem_sphere_zero_iff_norm] at hx
    refine ⟨A.eval x, ha x (norm_pos_iff.mp (hx ▸ ?_)), le_iff_unit.mpr ?_⟩
    · exact zero_lt_one
    intro y hy
    rw [eval_smul, eval_one, hy, one_pow, mul_one]
    exact h (mem_sphere_zero_iff_norm.mpr hy)
  · exact ⟨1, zero_lt_one, le_iff_unit.mpr fun x hx =>
      (hs ⟨x, mem_sphere_zero_iff_norm.mpr hx⟩).elim⟩

theorem isOpen_pd : IsOpen {A : QHerm ι | A.PD} := by
  classical
  rw [Metric.isOpen_iff]
  intro A ha
  obtain ⟨r, hr, h⟩ := PD.lower_bound ha
  refine ⟨r, hr, fun B hb => ?_⟩
  rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hb
  apply (pd_one.smul (sub_pos.mpr hb)).mono
  rw [sub_smul]
  exact (sub_le_sub_right h _).trans (sub_le_comm.mp (le_norm_smul (A - B)))

open scoped Topology in
theorem PD.eventually (ha : A.PD) : ∀ᶠ B in 𝓝 A, B.PD :=
  isOpen_pd.mem_nhds ha

end Bounds

theorem span_range_rankOne [Fintype ι] :
    Submodule.span ℝ (Set.range (rankOne (ι := ι))) = ⊤ := by
  rw [← Submodule.orthogonal_eq_bot_iff]
  apply bot_unique
  intro A hA
  rw [Submodule.mem_orthogonal] at hA
  rw [Submodule.mem_bot]
  apply ext_eval
  intro x
  rw [eval_zero, ← rankOne_inner]
  exact hA _ (Submodule.subset_span (Set.mem_range_self _))

section Cong
variable [Fintype ι] {A B : QHerm ι}

@[simp] theorem cong_zero (M : Matrix κ ι ℍ) : (0 : QHerm ι).cong M = 0 := by
  apply ext; simp

theorem cong_add (A B : QHerm ι) (M : Matrix κ ι ℍ) :
    (A + B).cong M = A.cong M + B.cong M := by
  apply ext; simp [Matrix.mul_add, Matrix.add_mul]

theorem cong_sub (A B : QHerm ι) (M : Matrix κ ι ℍ) :
    (A - B).cong M = A.cong M - B.cong M := by
  apply ext; simp [Matrix.mul_sub, Matrix.sub_mul]

theorem cong_smul (r : ℝ) (A : QHerm ι) (M : Matrix κ ι ℍ) :
    (r • A).cong M = r • A.cong M := by
  apply ext; simp

@[simp] theorem cong_one [DecidableEq ι] (A : QHerm ι) : A.cong 1 = A := by
  apply ext; simp

theorem cong_rankOne (x : QCol ι) (M : Matrix κ ι ℍ) :
    (rankOne x).cong M = rankOne (M * x) := by
  apply ext; simp [Matrix.mul_assoc]

variable [Fintype κ]

theorem cong_cong (A : QHerm ι) (M : Matrix κ ι ℍ) (N : Matrix η κ ℍ) :
    (A.cong M).cong N = A.cong (N * M) := by
  apply ext; simp [Matrix.mul_assoc]

theorem inner_cong_left (A : QHerm ι) (M : Matrix κ ι ℍ) (B : QHerm κ) :
    ⟪A.cong M, B⟫ = ⟪A, B.cong (Mᴴ)⟫ := by
  rw [← inner_m, cong_m, Matrix.qInner_mul_right, Matrix.qInner_mul_left, ← inner_m, cong_m,
    Matrix.mul_assoc]

theorem inner_cong_right (A : QHerm κ) (B : QHerm ι) (M : Matrix κ ι ℍ) :
    ⟪A, B.cong M⟫ = ⟪A.cong (Mᴴ), B⟫ := by
  rw [inner_cong_left, Matrix.conjTranspose_conjTranspose]

theorem eval_cong (A : QHerm ι) (M : Matrix κ ι ℍ) (x : QCol κ) :
    (A.cong M).eval x = A.eval (Mᴴ * x) := by
  rw [← inner_rankOne, inner_cong_left, cong_rankOne, inner_rankOne]

@[gcongr]
theorem cong_le (h : A ≤ B) (M : Matrix κ ι ℍ) : A.cong M ≤ B.cong M := by
  intro x
  rw [eval_cong, eval_cong]
  exact h _

theorem cong_nonneg (ha : 0 ≤ A) (M : Matrix κ ι ℍ) : 0 ≤ A.cong M := by
  simpa using cong_le ha M

theorem PD.cong_of_rightInverse [DecidableEq κ] (ha : A.PD)
    {M : Matrix κ ι ℍ} (N : Matrix ι κ ℍ) (h : M * N = 1) :
    (A.cong M).PD := by
  intro x hx
  rw [eval_cong]
  apply ha
  intro he
  apply hx
  calc x
    _ = Nᴴ * (Mᴴ * x) := by
      rw [← Matrix.mul_assoc, ← Matrix.conjTranspose_mul, h]
      simp
    _ = 0 := by rw [he, Matrix.mul_zero]

variable [DecidableEq ι] {M : Matrix ι ι ℍ}

theorem PD.cong (ha : A.PD) (h : IsUnit M) :
    (A.cong M).PD :=
  ha.cong_of_rightInverse _ (Ring.mul_inverse_cancel _ h)

theorem cong_pd_iff (h : IsUnit M) : (A.cong M).PD ↔ A.PD := by
  refine ⟨fun ha => ?_, fun ha => ha.cong h⟩
  simpa only [cong_cong, Ring.inverse_mul_cancel _ h, cong_one] using
    ha.cong_of_rightInverse _ (Ring.inverse_mul_cancel _ h)

theorem cong_le_iff (h : IsUnit M) : A.cong M ≤ B.cong M ↔ A ≤ B := by
  refine ⟨fun ha => ?_, fun ha => cong_le ha _⟩
  simpa only [cong_cong, Ring.inverse_mul_cancel _ h, cong_one] using
    cong_le ha (Ring.inverse M)

theorem cong_nonneg_iff (h : IsUnit M) : 0 ≤ A.cong M ↔ 0 ≤ A := by
  simpa only [cong_zero] using (cong_le_iff h (A := 0) (B := A))

end Cong

end QHerm
end OAI.NumberTheory.BSD

namespace Matrix
open OAI.NumberTheory.BSD

/-- Criterion for invertibility: no nonzero column in the kernel. -/
theorem isUnit_iff_mul_qCol [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℍ) :
    IsUnit M ↔ ∀ x : QCol ι, M * x = 0 → x = 0 := by
  constructor
  · intro h x hx
    rw [← Matrix.one_mul x, ← Ring.inverse_mul_cancel _ h, Matrix.mul_assoc,
      hx, Matrix.mul_zero]
  intro h
  have hi : Injective (LinearMap.mulLeft ℝ M) := by
    rw [injective_iff_map_eq_zero]
    intro X hX
    change M * X = 0 at hX
    apply Matrix.ext; intro i j
    have hcol : X * QCol.e j = 0 := h _ (by
      rw [← Matrix.mul_assoc, hX, Matrix.zero_mul])
    simpa using congrArg (fun x => x i ()) hcol
  obtain ⟨N, hN⟩ := LinearMap.injective_iff_surjective.mp hi 1
  change M * N = 1 at hN
  exact isUnit_iff_exists.mpr ⟨N, hN, hi (by
    change M * (N * M) = M * 1
    rw [← mul_assoc, hN, one_mul, mul_one])⟩

end Matrix

namespace OAI.NumberTheory.BSD.QHerm
section Inverse
variable [Fintype ι]

theorem isometry_m : Isometry (m (ι := ι)) := fun _ _ => rfl

variable [DecidableEq ι] {A : QHerm ι}

theorem PD.isUnit (ha : A.PD) : IsUnit A.m := by
  rw [Matrix.isUnit_iff_mul_qCol]
  intro x hx
  by_contra h
  have hp := ha x h
  rw [eval, hx, inner_zero_right] at hp
  exact lt_irrefl _ hp

theorem PD.mul_inv (ha : A.PD) : A.m * (A⁻¹).m = 1 :=
  Ring.mul_inverse_cancel _ ha.isUnit

theorem PD.inv_mul (ha : A.PD) : (A⁻¹).m * A.m = 1 :=
  Ring.inverse_mul_cancel _ ha.isUnit

theorem PD.inv_inv (ha : A.PD) : A⁻¹⁻¹ = A :=
  ext (Ring.inverse_inverse ha.isUnit)

theorem PD.inv (ha : A.PD) : (A⁻¹).PD := by
  have h : A.cong (A⁻¹).m = A⁻¹ := by
    apply ext; rw [cong_m, ha.inv_mul, Matrix.one_mul, herm]
  exact h ▸ ha.cong_of_rightInverse _ ha.inv_mul

theorem inv_nonneg (ha : 0 ≤ A) : 0 ≤ A⁻¹ := by
  by_cases hu : IsUnit A.m
  · have h : A.cong (A⁻¹).m = A⁻¹ := by
      apply ext; rw [cong_m, herm, inv_m, Ring.inverse_mul_cancel _ hu, Matrix.one_mul]
    exact h ▸ cong_nonneg ha _
  · exact (show A⁻¹ = 0 from ext (Ring.inverse_non_unit _ hu)).ge

theorem continuousAt_inv (ha : IsUnit A.m) : ContinuousAt (·⁻¹) A := by
  let : NormedRing (Matrix ι ι ℍ) :=
    { Matrix.frobeniusNormedAddCommGroup, Matrix.instRing with norm_mul_le := Matrix.frobenius_norm_mul_le }
  apply isometry_m.isEmbedding.isInducing.continuousAt_iff.mpr
  change ContinuousAt (Ring.inverse ∘ m) A
  exact ContinuousAt.comp (f := m) (x := A) (NormedRing.inverse_continuousAt ha.unit) continuous_m.continuousAt

theorem PD.continuousAt_inv (ha : A.PD) : ContinuousAt (·⁻¹) A :=
  QHerm.continuousAt_inv ha.isUnit

end Inverse
end OAI.NumberTheory.BSD.QHerm

theorem OAI.NumberTheory.BSD.ringEquiv_map_inverse {R S : Type*} [Semiring R] [Semiring S]
    (e : R ≃+* S) (x : R) :
    e (Ring.inverse x) = Ring.inverse (e x) := by
  by_cases h : IsUnit x
  · apply (h.map e).mul_right_inj.mp
    rw [← map_mul, Ring.mul_inverse_cancel _ h, map_one, Ring.mul_inverse_cancel _ (h.map e)]
  · have h' : ¬ IsUnit (e x) := fun g => h (by simpa using g.map e.symm)
    rw [Ring.inverse_non_unit _ h, Ring.inverse_non_unit _ h', map_zero]

namespace OAI.NumberTheory.BSD.QHerm
section Submatrix

@[simp] theorem submatrix_zero (f : κ → ι) :
    (0 : QHerm ι).submatrix f = 0 := rfl

@[simp] theorem submatrix_id (A : QHerm ι) : A.submatrix id = A := rfl

theorem submatrix_submatrix (A : QHerm ι) (f : κ → ι) (g : η → κ) :
    (A.submatrix f).submatrix g = A.submatrix (f ∘ g) := rfl

theorem submatrix_add (A B : QHerm ι) (f : κ → ι) :
    (A + B).submatrix f = A.submatrix f + B.submatrix f := rfl

theorem submatrix_sub (A B : QHerm ι) (f : κ → ι) :
    (A - B).submatrix f = A.submatrix f - B.submatrix f := rfl

theorem submatrix_smul (r : ℝ) (A : QHerm ι) (f : κ → ι) :
    (r • A).submatrix f = r • A.submatrix f := rfl

theorem diag_submatrix (A : QHerm ι) (f : κ → ι) :
    (A.submatrix f).diag = A.diag ∘ f := rfl

theorem submatrix_rankOne (x : QCol ι) (f : κ → ι) :
    (rankOne x).submatrix f = rankOne (x.submatrix f id) := rfl

theorem submatrix_one [DecidableEq ι] [DecidableEq κ] (f : κ → ι) (hf : Injective f) :
    (1 : QHerm ι).submatrix f = 1 :=
  ext (Matrix.submatrix_one f hf)

variable [Fintype ι]

theorem submatrix_eq_cong_one [DecidableEq ι] (A : QHerm ι) (f : κ → ι) :
    A.submatrix f = A.cong ((1 : Matrix ι ι ℍ).submatrix f id) := by
  apply ext
  rw [submatrix_m, cong_m, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one,
    show (id : ι → ι) = ⇑(Equiv.refl _) from rfl,
    Matrix.one_submatrix_mul, Matrix.mul_submatrix_one]
  rfl

variable [Fintype κ] {A B : QHerm ι}

theorem submatrix_inv [DecidableEq ι] [DecidableEq κ] (A : QHerm ι) (e : κ ≃ ι) :
    (A⁻¹).submatrix e = (A.submatrix e)⁻¹ :=
  ext (ringEquiv_map_inverse (Matrix.reindexRingEquiv ℍ e.symm) A.m)

@[gcongr]
theorem submatrix_le (h : A ≤ B) (f : κ → ι) : A.submatrix f ≤ B.submatrix f := by
  classical
  rw [submatrix_eq_cong_one, submatrix_eq_cong_one]
  exact cong_le h _

theorem submatrix_nonneg (ha : 0 ≤ A) (f : κ → ι) : 0 ≤ A.submatrix f :=
  submatrix_le ha f

theorem PD.submatrix (ha : A.PD) {f : κ → ι} (hf : Injective f) : (A.submatrix f).PD := by
  classical
  obtain ⟨r, hr, h⟩ := ha.lower_bound
  have h' := submatrix_le h f
  rw [submatrix_smul, submatrix_one f hf] at h'
  exact (pd_one.smul hr).mono h'

theorem submatrix_pd_iff {f : κ → ι} (hf : Bijective f) :
    (A.submatrix f).PD ↔ A.PD := by
  refine ⟨fun h => ?_, fun h => h.submatrix hf.1⟩
  obtain ⟨g, hg⟩ := hf.2.hasRightInverse
  simpa only [submatrix_submatrix, show f ∘ g = id from funext hg, submatrix_id] using
    h.submatrix hg.injective

theorem submatrix_le_iff {f : κ → ι} (hf : Surjective f) :
    A.submatrix f ≤ B.submatrix f ↔ A ≤ B := by
  refine ⟨fun h => ?_, fun h => submatrix_le h f⟩
  obtain ⟨g, hg⟩ := hf.hasRightInverse
  simpa only [submatrix_submatrix, show f ∘ g = id from funext hg, submatrix_id] using
    submatrix_le h g

theorem submatrix_nonneg_iff {f : κ → ι} (hf : Surjective f) :
    0 ≤ A.submatrix f ↔ 0 ≤ A :=
  submatrix_le_iff (A := 0) hf

end Submatrix

section Diag

@[simp] theorem diag_zero : (0 : QHerm ι).diag = 0 := rfl
theorem diag_add (A B : QHerm ι) : (A + B).diag = A.diag + B.diag := rfl
theorem diag_sub (A B : QHerm ι) : (A - B).diag = A.diag - B.diag := rfl
theorem diag_smul (r : ℝ) (A : QHerm ι) : (r • A).diag = r • A.diag := rfl

theorem norm_diag (A : QHerm ι) (i : ι) : ‖A i i‖ = |A.diag i| := by
  rw [← coe_diag, Quaternion.norm_coe, Real.norm_eq_abs]

variable [Fintype ι] {A B : QHerm ι}

@[simp] theorem eval_e [DecidableEq ι] (A : QHerm ι) (i : ι) :
    A.eval (QCol.e i) = A.diag i := by
  rw [eval, Matrix.inner_eq_qtr', Matrix.qtr_sum_diag, Fintype.sum_unique]
  rw [Matrix.mul_apply]
  simp [diag, apply_ite star]

@[gcongr] theorem diag_le (h : A ≤ B) : A.diag ≤ B.diag := by
  classical
  intro i
  simpa using h (QCol.e i)

theorem diag_nonneg (ha : 0 ≤ A) (i : ι) : 0 ≤ A.diag i :=
  diag_le ha i

theorem PD.diag_pos (ha : A.PD) (i : ι) : 0 < A.diag i := by
  classical
  simpa using ha (QCol.e i) (QCol.e_ne_zero i)

theorem abs_diag_le (A : QHerm ι) (i : ι) : |A.diag i| ≤ ‖A‖ := by
  rw [← norm_diag]
  exact Matrix.norm_apply_le_frobenius ..

theorem trace_eq_sum_diag (A : QHerm ι) : A.trace = ∑ i, A.diag i :=
  Matrix.qtr_sum_diag _

@[gcongr] theorem trace_le (h : A ≤ B) : A.trace ≤ B.trace := by
  rw [trace_eq_sum_diag, trace_eq_sum_diag]
  exact Finset.sum_le_sum fun i _ => diag_le h i

@[simp] theorem trace_zero : (0 : QHerm ι).trace = 0 := by
  simp [trace_eq_sum_diag]

theorem trace_nonneg (ha : 0 ≤ A) : 0 ≤ A.trace := by
  simpa using trace_le ha

theorem trace_add (A B : QHerm ι) : (A + B).trace = A.trace + B.trace := by
  classical
  rw [← inner_one, inner_add_left, inner_one, inner_one]

theorem trace_smul (r : ℝ) (A : QHerm ι) : (r • A).trace = r * A.trace := by
  classical
  rw [← inner_one, real_inner_smul_left, inner_one]

end Diag

section Diagonal
variable [DecidableEq ι]

@[simp] theorem diagonal_zero : diagonal (0 : ι → ℝ) = 0 := by
  ext i j : 2; by_cases h : i = j <;> simp [h]

@[simp] theorem diagonal_one : diagonal (1 : ι → ℝ) = 1 := by
  ext i j : 2; by_cases h : i = j <;> simp [h]

theorem diagonal_add (d e : ι → ℝ) :
    diagonal (d + e) = diagonal d + diagonal e := by
  ext i j : 2; by_cases h : i = j <;> simp [h]

theorem diagonal_sub (d e : ι → ℝ) :
    diagonal (d - e) = diagonal d - diagonal e := by
  ext i j : 2; by_cases h : i = j <;> simp [h]

theorem diagonal_smul (r : ℝ) (d : ι → ℝ) :
    diagonal (r • d) = r • diagonal d := by
  ext i j : 2; by_cases h : i = j <;> simp [h, Quaternion.coe_mul_eq_smul]

theorem diagonal_const (r : ℝ) :
    diagonal (fun _ : ι => r) = r • (1 : QHerm ι) := by
  simpa [show r • (1 : ι → ℝ) = fun _ => r from funext fun _ => mul_one r] using
    diagonal_smul r (1 : ι → ℝ)

theorem diagonal_single (i : ι) (r : ℝ) :
    diagonal (Pi.single i r) = r • rankOne (QCol.e i) := by
  ext j k : 2
  rw [smul_m, Matrix.smul_apply, rankOne_apply]
  by_cases h : j = k
  · subst k; by_cases g : j = i <;> simp [g, ← Quaternion.coe_mul_eq_smul]
  · by_cases g : k = i
    · subst k; simp [h]
    · simp [h, g]

theorem submatrix_diagonal [DecidableEq κ] (d : ι → ℝ) (f : κ → ι) (hf : Injective f) :
    (diagonal d).submatrix f = diagonal (d ∘ f) := by
  ext i j : 2
  by_cases h : i = j
  · simp [h]
  · simp [h, hf.ne h]

variable [Fintype ι]

theorem inner_diagonal (A : QHerm ι) (d : ι → ℝ) :
    ⟪A, diagonal d⟫ = ∑ i, d i * A.diag i := by
  simp [inner_eq_qtr, Matrix.qtr_sum_diag, Quaternion.mul_coe_eq_smul, diag]

theorem diagonal_eq_sum (d : ι → ℝ) :
    diagonal d = ∑ i, d i • rankOne (QCol.e i) := by
  apply ext_inner_left ℝ
  intro A
  simp [inner_diagonal, inner_sum, real_inner_smul_right]

theorem eval_diagonal (d : ι → ℝ) (x : QCol ι) :
    (diagonal d).eval x = ∑ i, d i * ‖x i ()‖ ^ 2 := by
  simp only [← rankOne_inner, inner_diagonal, diag_rankOne]

variable {d e : ι → ℝ}

theorem diagonal_le_iff : diagonal d ≤ diagonal e ↔ d ≤ e := by
  constructor
  · intro h; simpa using diag_le h
  · intro h x
    rw [eval_diagonal, eval_diagonal]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)

@[gcongr] theorem diagonal_le (h : d ≤ e) : diagonal d ≤ diagonal e :=
  diagonal_le_iff.mpr h

theorem diagonal_nonneg_iff : 0 ≤ diagonal d ↔ 0 ≤ d := by
  rw [← diagonal_le_iff, diagonal_zero]

theorem diagonal_nonneg (h : 0 ≤ d) : 0 ≤ diagonal d :=
  diagonal_nonneg_iff.mpr h

theorem pd_diagonal (h : ∀ i, 0 < d i) : (diagonal d).PD := by
  intro x hx
  rw [eval_diagonal]
  obtain ⟨i, hi⟩ : ∃ i, x i () ≠ 0 := by
    by_contra! hh
    exact hx (Matrix.ext fun i _ => hh i)
  exact Finset.sum_pos' (fun j _ => mul_nonneg (h j).le (sq_nonneg _))
    ⟨i, Finset.mem_univ _, mul_pos (h i) (pow_pos (norm_pos_iff.mpr hi) _)⟩

theorem diagonal_pd_iff : (diagonal d).PD ↔ ∀ i, 0 < d i :=
  ⟨fun h i => by simpa using h.diag_pos i, pd_diagonal⟩

theorem diagonal_mul (d e : ι → ℝ) :
    (diagonal (d * e)).m = (diagonal d).m * (diagonal e).m := by
  simp [Matrix.diagonal_mul_diagonal]

theorem isUnit_diagonal (h : ∀ i, d i ≠ 0) : IsUnit (diagonal d).m := by
  refine isUnit_iff_exists.mpr ⟨(diagonal d⁻¹).m, ?_, ?_⟩
  · rw [← diagonal_mul, show d * d⁻¹ = 1 from funext fun i => mul_inv_cancel₀ (h i)]
    simp
  · rw [← diagonal_mul, show d⁻¹ * d = 1 from funext fun i => inv_mul_cancel₀ (h i)]
    simp

end Diagonal

section Weight

theorem weight_weight (A : QHerm ι) (w v : ι → ℝ) :
    (A.weight w).weight v = A.weight (w * v) := by
  ext i j : 2
  simp only [weight_apply, smul_smul, Pi.mul_apply]
  congr 1; ring

@[simp] theorem weight_one (A : QHerm ι) : A.weight 1 = A := by
  ext i j : 2; simp

@[simp] theorem zero_weight (w : ι → ℝ) : (0 : QHerm ι).weight w = 0 := by
  ext i j : 2; simp

theorem submatrix_weight (A : QHerm ι) (w : ι → ℝ) (f : κ → ι) :
    (A.weight w).submatrix f = (A.submatrix f).weight (w ∘ f) := rfl

variable [Fintype ι] {A B : QHerm ι}

theorem weight_eq_cong [DecidableEq ι] (A : QHerm ι) (w : ι → ℝ) :
    A.weight w = A.cong (diagonal w).m := by
  ext i j : 2
  rw [weight_apply, cong_m, herm, diagonal_m, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Quaternion.coe_mul_eq_smul, Quaternion.mul_coe_eq_smul, smul_smul, mul_comm]

@[gcongr] theorem weight_le (h : A ≤ B) (w : ι → ℝ) :
    A.weight w ≤ B.weight w := by
  classical
  rw [weight_eq_cong, weight_eq_cong]
  exact cong_le h _

theorem weight_nonneg (ha : 0 ≤ A) (w : ι → ℝ) : 0 ≤ A.weight w := by
  simpa using weight_le ha w

theorem PD.weight (ha : A.PD) {w : ι → ℝ} (hw : ∀ i, w i ≠ 0) : (A.weight w).PD := by
  classical
  rw [weight_eq_cong]
  exact ha.cong (isUnit_diagonal hw)

end Weight

section Scalar

theorem scalar_eq_diagonal (d : ℝ) : scalar d = diagonal (fun _ => d) := by
  ext ⟨⟩ ⟨⟩ : 2; simp

theorem scalar_eq_smul (d : ℝ) : scalar d = d • (1 : QHerm Unit) := by
  rw [scalar_eq_diagonal, diagonal_const]

@[simp] theorem scalar_zero : scalar 0 = 0 := by simp [scalar_eq_smul]
@[simp] theorem scalar_one : scalar 1 = 1 := by simp [scalar_eq_smul]
@[simp] theorem diag_scalar (d : ℝ) (i : Unit) : (scalar d).diag i = d := rfl

theorem eq_scalar (A : QHerm Unit) : A = scalar (A.diag ()) := by
  ext ⟨⟩ ⟨⟩ : 2; simp

@[simp] theorem scalar_pd {d : ℝ} : (scalar d).PD ↔ 0 < d := by
  simp [scalar_eq_diagonal, diagonal_pd_iff]

@[simp] theorem scalar_le_scalar {d e : ℝ} : scalar d ≤ scalar e ↔ d ≤ e := by
  simp [scalar_eq_diagonal, diagonal_le_iff, Pi.le_def]

@[simp] theorem scalar_nonneg {d : ℝ} : 0 ≤ scalar d ↔ 0 ≤ d := by
  rw [← scalar_zero, scalar_le_scalar]

theorem scalar_mul (d e : ℝ) : (scalar (d * e)).m = (scalar d).m * (scalar e).m := by
  ext i j : 1; simp [Matrix.mul_apply]

@[simp] theorem inv_scalar (d : ℝ) : (scalar d)⁻¹ = scalar d⁻¹ := by
  rcases eq_or_ne d 0 with rfl | hd
  · apply ext; simp [inv_m]
  have hu : IsUnit (scalar d).m := by
    rw [scalar_eq_diagonal]; exact isUnit_diagonal fun _ => hd
  apply ext
  apply hu.mul_right_inj.mp
  rw [← scalar_mul, inv_m, Ring.mul_inverse_cancel _ hu,
    mul_inv_cancel₀ hd, scalar_one, one_m]

theorem mul_scalar (x : QCol ι) (d : ℝ) : x * (scalar d).m = d • x := by
  simp [scalar_eq_smul]

theorem cong_scalar (d : ℝ) (x : QCol ι) :
    (scalar d).cong x = d • rankOne x := by
  apply ext; simp [mul_scalar]

theorem cong_col [Fintype ι] (A : QHerm ι) (x : QCol ι) :
    A.cong (xᴴ) = scalar (A.eval x) := by
  ext ⟨⟩ ⟨⟩ : 2; simp [coe_eval]

end Scalar


section Aug

theorem aug_add (A B : QHerm ι) (x y : QCol ι) (d e : ℝ) :
    (A + B).aug (x + y) (d + e) = A.aug x d + B.aug y e := by
  ext (i|i) (j|j) : 2 <;> simp

theorem aug_sub (A B : QHerm ι) (x y : QCol ι) (d e : ℝ) :
    (A - B).aug (x - y) (d - e) = A.aug x d - B.aug y e := by
  ext (i|i) (j|j) : 2 <;> simp

theorem aug_smul (r : ℝ) (A : QHerm ι) (x : QCol ι) (d : ℝ) :
    (r • A).aug (r • x) (r * d) = r • A.aug x d := by
  ext (i|i) (j|j) : 2 <;> simp [Quaternion.coe_mul_eq_smul]

end Aug

end OAI.NumberTheory.BSD.QHerm
