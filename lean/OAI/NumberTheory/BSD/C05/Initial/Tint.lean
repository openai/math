module

public import OAI.NumberTheory.BSD.C05.Var.Border.Cell
public import OAI.NumberTheory.BSD.C05.Initial.PermForm

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C05.Initial

open scoped Classical Matrix

variable {P α : Type}

/-- Sign corresponding to a layer: false = negative, true = positive. -/
def polarity (c : Bool) : ℝ := if c then 1 else -1

@[simp] theorem polarity_false : polarity false = -1 := rfl
@[simp] theorem polarity_true : polarity true = 1 := rfl
theorem polarity_sq (c) : polarity c ^ 2 = 1 := by cases c <;> simp

variable (P) [Fintype P]

/-- Squared scale of couplings. -/
def tintSq : ℝ := 4 / Real.sqrt (Fintype.card P)

def tint : ℝ := Real.sqrt (tintSq P)

theorem tint_sq : tint P ^ 2 = tintSq P :=
  Real.sq_sqrt (by unfold tintSq; positivity)

variable {P}

/-- Sector-independent data specifying the border. -/
structure Tint (P α : Type) where
  axes : P ⊕ P ≃ α
  left : P → Bool
  right : P → Bool

namespace Tint

variable (t : Tint P α)

def coeff (u : P ⊕ P) : ℝ := Sum.elim (fun i => polarity (t.left i)) (fun _ => 1) u

def correction (u : P ⊕ P) : ℝ :=
  polarity (Sum.elim t.left t.right u) / (2 * Real.sqrt (Fintype.card P))

def cell : Cell α (P ⊕ P) where
  A := (4 : ℝ) • 1
  C := Matrix.of (fun a u => if t.axes u = a then tint P * t.coeff u else 0)
  D := Herm.diag (fun u => tintSq P / 4 - t.correction u)

theorem C_axes [DecidableEq P] (u v) :
    t.cell.C (t.axes u) v = if v = u then tint P * t.coeff v else 0 := by
  simp [cell]

theorem C_mul (x : P ⊕ P → ℝ) (u) :
    (t.cell.C *ᵥ x) (t.axes u) = tint P * t.coeff u * x u := by
  simp [Matrix.mulVec, dotProduct, C_axes]

theorem CT_mul [Fintype α] (v : α → ℝ) (u) :
    (t.cell.Cᵀ *ᵥ v) u = tint P * t.coeff u * v (t.axes u) := by
  simp [Matrix.mulVec, dotProduct, cell]

omit [Fintype P] in
theorem coeff_sq (u) : t.coeff u ^ 2 = 1 := by cases u <;> simp [coeff, polarity_sq]

theorem push_C :
    (1 : Herm (P ⊕ P) ℝ).push t.cell.C = tintSq P • 1 := by
  ext a b
  obtain ⟨u,rfl⟩ := t.axes.surjective a
  obtain ⟨v,rfl⟩ := t.axes.surjective b
  simp [Herm.mat_push, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_apply,
    C_axes, Matrix.one_apply]
  split
  · rename_i h
    subst v
    rw [ite_eq_left rfl, ← sq, mul_pow, t.coeff_sq, mul_one, tint_sq]
  · rename_i h
    rw [ite_eq_right (Ne.symm h)]

def Compat (π : Equiv.Perm P) : Prop := ∀ i, t.left i = t.right (π i)

/-- Trace identity in a compatible record. -/
theorem trace_D {π : Equiv.Perm P} (h : t.Compat π) :
    t.cell.D.trace = (2 * Fintype.card P : ℝ) * tintSq P / 4 -
      (∑ i, polarity (t.left i)) / Real.sqrt (Fintype.card P) := by
  rw [Herm.trace_eq]
  simp [cell, Matrix.trace_diagonal, Fintype.sum_sum_type, Finset.sum_sub_distrib, correction,
    div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
  rw [← Equiv.sum_comp π (fun i => polarity (t.right i))]
  unfold Compat at h
  simp_rw [← h]
  ring

theorem D_mul (x : P ⊕ P → ℝ) (u) :
    (t.cell.D.mat *ᵥ x) u = (tintSq P / 4 - t.correction u) * x u := by
  simp [cell, Matrix.mulVec_diagonal]

variable (π : Equiv.Perm P)

def L (i : P) : α := t.axes (.inl i)
def R (i : P) : α := t.axes (.inr (π i))

/-- Normal of pair i. -/
def p (i : P) : α → ℝ :=
  Pi.single (t.L i) 1 + Pi.single (t.R π i) 1

omit [Fintype P] in
theorem p_L [DecidableEq P] (i j : P) :
    t.p π i (t.L j) = if i = j then 1 else 0 := by
  simp [p, Pi.single_apply, L, R, eq_comm]

omit [Fintype P] in
theorem p_R [DecidableEq P] (i j : P) :
    t.p π i (t.R π j) = if i = j then 1 else 0 := by
  simp [p, Pi.single_apply, L, R, eq_comm]

variable [Fintype α]

omit [Fintype P] in
theorem p_dot (i : P) (v : α → ℝ) :
    t.p π i ⬝ᵥ v = v (t.L i) + v (t.R π i) := by
  simp [p, add_dotProduct]

omit [Fintype P] in
theorem p_dot_p [DecidableEq P] (i j : P) :
    t.p π i ⬝ᵥ t.p π j = if j = i then 2 else 0 := by
  rw [p_dot, p_L, p_R]
  split <;> norm_num

/-- Width after lane offset. -/
def width : Herm α ℝ :=
  t.cell.A - ∑ i ∈ Finset.univ.filter (fun i => t.left i = false), Herm.outer (t.p π i)

theorem width_mul (v : α → ℝ) :
    (t.width π).mat *ᵥ v = (4 : ℝ) • v -
      ∑ i ∈ Finset.univ.filter (fun i => t.left i = false),
        (t.p π i ⬝ᵥ v) • t.p π i := by
  simp [width, cell, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.sum_mulVec,
    Matrix.vecMulVec_mulVec]

/-- Proposed effective inverse, acting on a vector. -/
def eff (v : α → ℝ) : α → ℝ :=
  (1 / 4 : ℝ) • v - ∑ i, (polarity (t.left i) / 8 * (t.p π i ⬝ᵥ v)) • t.p π i

theorem eff_L (v : α → ℝ) (i : P) :
    t.eff π v (t.L i) =
      (1 / 4) * v (t.L i) - polarity (t.left i) / 8 * (v (t.L i) + v (t.R π i)) := by
  simp [eff, p_dot, p_L]

theorem eff_R (v : α → ℝ) (i : P) :
    t.eff π v (t.R π i) =
      (1 / 4) * v (t.R π i) - polarity (t.left i) / 8 * (v (t.L i) + v (t.R π i)) := by
  simp [eff, p_dot, p_R]

theorem p_dot_eff (v : α → ℝ) (i : P) :
    t.p π i ⬝ᵥ t.eff π v = if t.left i then 0 else (t.p π i ⬝ᵥ v) / 2 := by
  rw [p_dot, eff_L, eff_R, p_dot]
  cases t.left i <;> simp <;> ring

theorem width_eff (v : α → ℝ) :
    (t.width π).mat *ᵥ t.eff π v = v -
      ∑ i ∈ Finset.univ.filter (fun i => t.left i = true), ((t.p π i ⬝ᵥ v) / 2) • t.p π i := by
  rw [width_mul]
  simp_rw [p_dot_eff]
  rw [eff, smul_sub, smul_smul]
  norm_num
  rw [sub_sub, Finset.smul_sum]
  congr 1
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_smul]
  cases t.left i <;> simp
  · rw [← add_smul]
    ring_nf
    simp
  · ring_nf

variable {τ : Type} [Fintype τ] (T : Matrix τ α ℝ)

theorem eff_eq (v : α → ℝ)
    (ann : ∀ i, t.left i = true → T *ᵥ t.p π i = 0)
    (span : ∀ w, (∀ i, t.left i = true → t.p π i ⬝ᵥ w = 0) → ∃ y, Tᵀ *ᵥ y = w)
    (pd : ((t.width π).push T).PD) :
    Tᵀ *ᵥ (((t.width π).push T)⁻¹.mat *ᵥ (T *ᵥ v)) = t.eff π v := by
  obtain ⟨y,hy⟩ := span (t.eff π v) (fun i h => by rw [p_dot_eff, ite_eq_left h])
  have h₁ : ((t.width π).push T).mat *ᵥ y = T *ᵥ v := by
    rw [Herm.mat_push, Matrix.conjTranspose_eq_transpose_of_trivial,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hy, width_eff, Matrix.mulVec_sub,
        Matrix.mulVec_sum]
    rw [Finset.sum_eq_zero (fun i hi => by
      rw [Matrix.mulVec_smul, ann i (Finset.mem_filter.mp hi).2, smul_zero]), sub_zero]
  have du : IsUnit ((t.width π).push T).mat.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Herm.pd_iff.mp pd).isUnit
  rw [← h₁, Herm.mat_inv, Matrix.mulVec_mulVec y, Matrix.nonsing_inv_mul _ du,
    Matrix.one_mulVec, hy]

theorem slope_eff (h : t.Compat π) (x : P ⊕ P → ℝ) :
    (t.cell.D.mat *ᵥ x) - t.cell.Cᵀ *ᵥ (t.eff π (t.cell.C *ᵥ x)) =
      (Sep.permForm π).mat *ᵥ x := by
  have scale : (Real.sqrt (Fintype.card P))⁻¹ = tint P ^ 2 / 4 := by
    rw [tint_sq, tintSq]
    ring
  ext (i | j)
  · rw [Pi.sub_apply, D_mul, CT_mul, ← L, eff_L, Sep.permForm_left]
    simp only [L,R,C_mul,correction,coeff,tintSq,Sum.elim_inl,Sum.elim_inr]
    cases t.left i <;> simp [div_eq_mul_inv, scale] <;> ring
  · obtain ⟨i,rfl⟩ := π.surjective j
    rw [Pi.sub_apply, D_mul, CT_mul, ← R, eff_R, Sep.permForm_right, Equiv.symm_apply_apply]
    simp only [L,R,C_mul,correction,coeff,tintSq,Sum.elim_inl,Sum.elim_inr,← h i]
    cases t.left i <;> simp [div_eq_mul_inv, scale] <;> ring

theorem slope (h : t.Compat π)
    (ann : ∀ i, t.left i = true → T *ᵥ t.p π i = 0)
    (span : ∀ w, (∀ i, t.left i = true → t.p π i ⬝ᵥ w = 0) → ∃ y, Tᵀ *ᵥ y = w)
    (pd : ((t.width π).push T).PD) :
    t.cell.D - (((t.width π).push T)⁻¹).push ((T * t.cell.C)ᵀ) = Sep.permForm π := by
  apply Herm.mat_injective
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [Herm.mat_sub, Matrix.sub_mulVec, Herm.mat_push, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_transpose, Matrix.transpose_mul]
  simp_rw [← Matrix.mulVec_mulVec]
  rw [eff_eq _ _ _ _ ann span pd, slope_eff _ _ h]

end Tint
end OAI.NumberTheory.BSD.C05.Initial
