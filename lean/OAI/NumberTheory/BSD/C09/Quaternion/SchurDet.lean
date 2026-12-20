module
public import OAI.NumberTheory.BSD.C09.Quaternion.Schur
public import OAI.NumberTheory.BSD.C09.Quaternion.Det

/-!
# Quaternionic determinants of Schur complements

Also: approximating semidefinite matrices from the PD cone.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped Matrix Matrix.Norms.Frobenius Quaternion RealInnerProductSpace Topology

namespace OAI.NumberTheory.BSD.QHerm

open Function Sum Filter
variable {ι κ η : Type*} [Fintype κ] [Fintype η]

section Boundary

variable {A B : QHerm κ}

/-- Positive definite matrices absorb arbitrary Hermitians. -/
theorem PD.eventually_shift (hb : B.PD) (A : QHerm κ) :
    ∀ᶠ t : ℝ in atTop, (A + t • B).PD := by
  have hs : Tendsto (fun t : ℝ => t⁻¹ • A + B) atTop (𝓝 B) := by
    simpa using ((tendsto_inv_atTop_zero : Tendsto (·⁻¹) atTop (𝓝 (0 : ℝ))).smul_const A).add_const B
  filter_upwards [hs.eventually hb.eventually, eventually_gt_atTop 0] with t h ht
  simpa only [smul_add, smul_inv_smul₀ ht.ne'] using h.smul ht

/-- Move to the boundary along a given positive definite direction. -/
theorem exists_boundary_shift (ha : ¬ A.PD) (hb : B.PD) :
    ∃ t : ℝ, 0 ≤ t ∧ 0 ≤ A + t • B ∧ ¬ (A + t • B).PD := by
  obtain ⟨s, hs, hs'⟩ := ((eventually_ge_atTop 0).and (hb.eventually_shift A)).exists
  have hc := (isPreconnected_Ici (a := (0 : ℝ))).image
    (fun t => A + t • B) (by fun_prop)
  obtain ⟨_, ⟨t, ht, rfl⟩, hp, hn⟩ := isPreconnected_closed_iff.mp hc
    (Set.Ici 0) {D | D.PD}ᶜ isClosed_Ici isOpen_pd.isClosed_compl
    (fun D _ => (em D.PD).imp_left fun h => h.nonneg)
    ⟨_, ⟨s, hs, rfl⟩, hs'.nonneg⟩
    ⟨_, ⟨0, Set.self_mem_Ici, by simp⟩, ha⟩
  exact ⟨t, ht, hp, hn⟩

theorem det_eq_zero_boundary (ha : 0 ≤ A) (h : ¬ A.PD) : A.det = 0 :=
  A.det_nonneg.eq_or_lt.resolve_right (fun h' => h (pd_iff_nonneg_det_pos.mpr ⟨ha, h'⟩)) |>.symm

/-- Any Hermitian matrix outside the PD cone can be shifted into the cone
along a given PD direction, with arbitrarily small determinant. -/
theorem exists_shift_det_lt (ha : ¬ A.PD) (hb : B.PD) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ (A + t • B).PD ∧ (A + t • B).det < ε := by
  obtain ⟨s, hs, hp, hn⟩ := exists_boundary_shift ha hb
  have hc : Continuous (fun t : ℝ => (A + t • B).det) := by fun_prop
  have h₀ : (A + s • B).det < ε := (det_eq_zero_boundary hp hn).trans_lt hε
  obtain ⟨t, ht, ht'⟩ := ((show ∀ᶠ t in 𝓝[>] s, s < t from self_mem_nhdsWithin).and
    ((hc.tendsto s).mono_left nhdsWithin_le_nhds |>.eventually
      (gt_mem_nhds h₀)) : ∀ᶠ t in 𝓝[>] s, s < t ∧ (A + t • B).det < ε).exists
  refine ⟨t, hs.trans_lt ht, ?_, ht'⟩
  rw [← add_sub_cancel s t]
  rw [add_smul, ← add_assoc]
  exact (hb.smul (sub_pos.mpr ht)).nonneg_add hp

end Boundary

theorem qdet_shear [DecidableEq κ] [DecidableEq η] (X : Matrix η κ ℍ) :
    (shear X).qdet = 1 := by simp [shear, Matrix.qdet_fromBlocks_zero₁₂]

theorem det_block_zero (A : QHerm κ) (C : QHerm η) :
    (A.block 0 C).det = A.det * C.det :=
  Matrix.qdet_fromBlocks_zero₁₂ ..

theorem det_submatrix_bijective (A : QHerm κ) {f : η → κ} (hf : Bijective f) :
    (A.submatrix f).det = A.det :=
  det_submatrix_equiv _ (Equiv.ofBijective f hf)

theorem det_isEmpty [IsEmpty κ] (A : QHerm κ) : A.det = 1 := Matrix.qdet_isEmpty _

theorem pd_isEmpty [IsEmpty κ] (A : QHerm κ) : A.PD := by
  intro x hx
  exact (hx (Matrix.ext fun i => isEmptyElim i)).elim

section Factor
variable {D : QHerm ι} {f : κ → ι} {g : η → ι}

theorem det_submatrix_elim_of_unit [DecidableEq κ] (hf : IsUnit (D.submatrix f).m) (g : η → ι) :
    (D.submatrix (Sum.elim f g)).det = (D.submatrix f).det * (D.schur f g).det := by
  classical
  rw [schur_factor hf, det_cong, qdet_shear, one_pow, one_mul, det_block_zero]

theorem det_submatrix_elim (hf : (D.submatrix f).PD) (g : η → ι) :
    (D.submatrix (Sum.elim f g)).det = (D.submatrix f).det * (D.schur f g).det := by
  classical
  exact det_submatrix_elim_of_unit hf.isUnit g

variable [Fintype ι]

theorem det_schur_of_unit [DecidableEq κ] (h : Bijective (Sum.elim f g))
    (hf : IsUnit (D.submatrix f).m) :
    D.det = (D.submatrix f).det * (D.schur f g).det :=
  (det_submatrix_bijective D h).symm.trans (det_submatrix_elim_of_unit hf g)

theorem det_schur (h : Bijective (Sum.elim f g)) (hf : (D.submatrix f).PD) :
    D.det = (D.submatrix f).det * (D.schur f g).det := by
  classical
  exact det_schur_of_unit h hf.isUnit

end Factor

section Blocks
variable {A : QHerm κ} {C : QHerm η}

theorem det_block_left [DecidableEq κ] (ha : A.PD) (B : Matrix κ η ℍ) (C : QHerm η) :
    (A.block B C).det = A.det * (C - A⁻¹.cong Bᴴ).det := by
  rw [det_schur (D := A.block B C) bij_lr ha, schur_block_inl]
  rfl

theorem det_block_right [DecidableEq η] (hc : C.PD) (A : QHerm κ) (B : Matrix κ η ℍ) :
    (A.block B C).det = C.det * (A - C⁻¹.cong B).det := by
  rw [det_schur (D := A.block B C) bij_rl hc, schur_block_inr]
  rfl

theorem det_aug_left [DecidableEq κ] (ha : A.PD) (x : QCol κ) (c : ℝ) :
    (A.aug x c).det = A.det * |c - A⁻¹.eval x| := by
  rw [det_schur (D := A.aug x c) bij_lr ha, schur_aug_left, det_scalar]
  rfl

theorem det_aug_right {c : ℝ} (hc : 0 < c) (A : QHerm κ) (x : QCol κ) :
    (A.aug x c).det = c * (A - c⁻¹ • rankOne x).det := by
  rw [aug, det_block_right (scalar_pd.mpr hc), det_scalar, abs_of_pos hc,
    inv_scalar, cong_scalar]

end Blocks

end OAI.NumberTheory.BSD.QHerm
