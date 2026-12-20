module
public import OAI.NumberTheory.BSD.C04.First.Chart
import OAI.NumberTheory.BSD.C04.ColRat

/-!
## Charts with prescribed rows

At every positive definite rational width, any prescribed column can be
put on a chart, and so can a family of columns orthogonal in the dual
quadratic form.
-/
public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C04.First.Chart

open scoped Matrix
variable {ι : Type} [Fintype ι]

private theorem next_col (B : Herm ι ℚ) (S : Finset ι) (v : ι → Col ι)
    {a : ι} (ha : a ∉ S) :
    ∃ c : Col ι, ∀ i ∈ S, (v i).vec ℚ ⬝ᵥ B.mat *ᵥ c.vec ℚ = 0 := by
  let V : Matrix S ι ℚ := Matrix.of fun i => (v i).vec ℚ
  let f := V.mulVecLin.comp B.mat.mulVecLin
  have h : ¬Function.Injective f := by
    intro hi
    have le := LinearMap.finrank_le_finrank_of_injective hi
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at le
    exact (Finset.card_lt_univ_of_notMem ha).not_ge le
  rw [injective_iff_map_eq_zero] at h
  push Not at h
  obtain ⟨x, hx, hx0⟩ := h
  obtain ⟨c, hc⟩ := Col.exists_col x hx0
  rw [← hc, map_smul] at hx
  have hz := (smul_eq_zero.mp hx).resolve_left (Col.content_pos hx0).ne'
  exact ⟨c, fun i hi => congrFun hz ⟨i,hi⟩⟩

private theorem orth_extend (B : Herm ι ℚ) (S : Finset ι) (v : ι → Col ι)
    (h : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      (v i).vec ℚ ⬝ᵥ B.mat *ᵥ (v j).vec ℚ = 0) :
    ∃ w : ι → Col ι, (∀ i ∈ S, w i = v i) ∧
      ∀ i j, i ≠ j → (w i).vec ℚ ⬝ᵥ B.mat *ᵥ (w j).vec ℚ = 0 := by
  classical
  induction S using (wellFounded_gt (α := Finset ι)).induction generalizing v with
  | h S ih =>
    by_cases hS : ∀ i, i ∈ S
    · exact ⟨v, fun _ _ => rfl, fun i j => h i (hS _) j (hS _)⟩
    obtain ⟨a, ha⟩ := not_forall.mp hS
    obtain ⟨c, hc⟩ := next_col B S v ha
    let u := Function.update v a c
    have eq {i : ι} (hi : i ∈ S) : u i = v i :=
      Function.update_of_ne (ne_of_mem_of_not_mem hi ha) _ _
    have eqa : u a = c := Function.update_self ..
    refine Exists.imp ?_ (ih _ (Finset.ssubset_insert ha) u ?_)
    · exact fun _ hw => ⟨fun i hi => (hw.1 i (Finset.mem_insert_of_mem hi)).trans (eq hi), hw.2⟩
    intro i hi0 j hj0 ne
    rcases Finset.mem_insert.mp hi0 with rfl | hi <;>
      rcases Finset.mem_insert.mp hj0 with rfl | hj
    · absurd ne; simp
    · rw [eqa, eq hj, Matrix.dotProduct_mulVec, dotProduct_comm,
          ← Matrix.mulVec_transpose, B.transpose_mat, hc j hj]
    · rw [eq hi, eqa, hc i hi]
    · rw [eq hi, eq hj, h i hi j hj ne]

variable [DecidableEq ι] {A : Herm ι ℚ}

/-- Prescribed mutually orthogonal columns extend to a chart. -/
theorem exists_extend (hA : A.PD) (S : Finset ι) (v : ι → Col ι)
    (h : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      (v i).vec ℚ ⬝ᵥ (A⁻¹).mat *ᵥ (v j).vec ℚ = 0) :
    ∃ c : Chart ι, c.A = A ∧ ∀ i ∈ S, c.v i = v i := by
  obtain ⟨w, hw, ort⟩ := orth_extend A⁻¹ S v h
  let V : Matrix ι ι ℚ := Matrix.of fun i => (w i).vec ℚ
  let d i := (A⁻¹).quad ((w i).vec ℚ)
  have hB : (A⁻¹).PD := by
    rw [Herm.pd_iff, Herm.mat_inv]
    exact (Herm.pd_iff.mp hA).inv
  have hd i : 0 < d i := hB.quad_pos ((w i).vec_ne_zero ℚ)
  let a := fun i => (d i)⁻¹
  let D := Matrix.diagonal a
  have eq : D * V * (A⁻¹).mat * Vᵀ = 1 := by
    ext i j
    rw [mul_assoc, mul_assoc, show D = Matrix.diagonal a from rfl, Matrix.diagonal_mul, Matrix.one_apply]
    change (d i)⁻¹ * ((w i).vec ℚ ⬝ᵥ (A⁻¹).mat *ᵥ (w j).vec ℚ) = _
    split
    · subst j
      simpa only [d, Herm.quad_eq, star_trivial] using inv_mul_cancel₀ (hd i).ne'
    · rw [ort _ _ ‹_›, mul_zero]
  have eq' := mul_eq_one_comm.mp eq
  have hV : V.det ≠ 0 := by
    have hdet := Matrix.isUnit_iff_isUnit_det _ |>.mp (IsUnit.of_mul_eq_one _ eq')
    rw [Matrix.det_transpose] at hdet
    exact hdet.ne_zero
  let c : Chart ι := {
    v := w
    a := a
    pos := fun i => inv_pos.mpr (hd i)
    det_ne := by
      intro hf
      have t := (Int.castRingHom ℚ).map_det (Matrix.of fun i j => w i j)
      rw [hf, map_zero] at t
      exact hV t.symm
  }
  refine ⟨c, Herm.mat_injective ?_, hw⟩
  rw [A_mat]
  change Vᵀ * D * V = _
  rw [← mul_assoc, ← mul_assoc, Herm.mat_inv] at eq'
  have hinv := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
    (Herm.pd_iff.mp hA).isUnit)
  calc
    _ = (Vᵀ * D * V * A.mat⁻¹) * A.mat := by rw [mul_assoc _ A.mat⁻¹, hinv, mul_one]
    _ = _ := by rw [eq', one_mul]

theorem exists_v (hA : A.PD) (i : ι) (v : Col ι) :
    ∃ c : Chart ι, c.A = A ∧ c.v i = v := by
  simpa using exists_extend hA {i} (fun _ => v) (by simp)

theorem exists_chart (hA : A.PD) : ∃ c : Chart ι, c.A = A := by
  simpa using exists_extend hA ∅ Col.axis (by simp)

/-- Diagonal widths give the coordinate chart. -/
theorem exists_diag (hA : A.PD) (hd : ∀ i j, i ≠ j → A i j = 0) :
    ∃ c : Chart ι, c.A = A ∧ c.v = Col.axis ∧ c.M = 1 := by
  have hp : ∀ i : ι, 0 < A i i := fun _ => (Herm.pd_iff.mp hA).diag_pos
  refine ⟨diag _ hp, ?_, rfl, diag_M ..⟩
  apply Herm.mat_injective
  rw [diag_A, Herm.mat_diag]
  ext i j
  rw [Matrix.diagonal_apply]
  split
  · subst j; rfl
  · exact (hd i j ‹_›).symm

/-- A diagonal submatrix of the dual form allows the corresponding axes. -/
theorem exists_block (hA : A.PD) (S : Finset ι)
    (hd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (A⁻¹) i j = 0) :
    ∃ c : Chart ι, c.A = A ∧
      ∀ i ∈ S, c.v i = Col.axis i ∧ c.a i = ((A⁻¹) i i)⁻¹ := by
  have e (i j : ι) :
      (Col.axis i).vec ℚ ⬝ᵥ (A⁻¹).mat *ᵥ (Col.axis j).vec ℚ = (A⁻¹) i j := by
    rw [Col.vec_axis, Col.vec_axis, Matrix.mulVec_single_one, single_dotProduct, one_mul]
    rfl
  obtain ⟨c, hc, hv⟩ := exists_extend hA S Col.axis (by simpa only [e] using hd)
  refine ⟨c, hc, fun i hi => ⟨hv i hi, ?_⟩⟩
  rw [← c.span, hc, hv i hi, Herm.span, Herm.quad_eq, star_trivial, e]

end OAI.NumberTheory.BSD.C04.First.Chart
