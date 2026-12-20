module
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Width
public import OAI.NumberTheory.BSD.RADCOM.HMat.Basic

/-!
# Tint projection

`HMat.tintProj s` is orthogonal projection onto tinted widths supported on `s`.
Positive map: expressed as a sum of averages of congruences.
-/

noncomputable section

open scoped Quaternion RealInnerProductSpace

namespace OAI.NumberTheory.BSD.RADCOM

@[expose] public def Color.tint (c : Color) (x : ℍ) : ℍ :=
  match c with
  | .E => x.re
  | .M => x.re + x.imI * qi

public lemma Color.tint_mem (c : Color) (x : ℍ) : c.tint x ∈ c.tintCoeff := by
  cases c
  · exact coe_mem_qReal _
  · exact add_mem (coe_mem_qComplex _) (mul_mem (coe_mem_qComplex _) qi_mem_qComplex)

public lemma Color.tint_eq_self (c : Color) {x : ℍ} (hx : x ∈ c.tintCoeff) :
    c.tint x = x := by
  cases c
  · obtain ⟨a,rfl⟩ := mem_qReal.mp hx; rfl
  · obtain ⟨hj,hk⟩ := mem_qComplex_iff.mp hx
    ext <;> simp [Color.tint,hj,hk]

public lemma Color.inner_tint (c : Color) (x y : ℍ) :
    ⟪c.tint x, y⟫ = ⟪c.tint y, x⟫ := by
  cases c <;> simp [tint,Quaternion.inner_def,mul_comm]

namespace HMat

private def qc (s : Finset ℕ) (x : ℍ) : QMat ℕ ℕ :=
  QMat.of (fun i j => if i = j ∧ j ∈ s then x else 0) ⟨s,s,by
    intro i j h
    split at h
    · next h' => rw [h'.1]; exact ⟨h'.2,h'.2⟩
    · contradiction⟩

private lemma qc_pull (s : Finset ℕ) (x : ℍ) (A : HMat ℕ) (i j) :
    pullL (qc s x) A i j = if i ∈ s ∧ j ∈ s then star x * A i j * x else 0 := by
  rw [pullL_apply,mat_pull,QMat.mul_apply,finsum_eq_single _ j,
    QMat.mul_apply,finsum_eq_single _ i]
  · by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> simp [qc,hi,hj]
  · intro k hk; simp [qc,hk]
  · intro k hk; simp [qc,hk]

private def avg (s : Finset ℕ) : Color → (HMat ℕ →L[ℝ] HMat ℕ)
  | .E => (4:ℝ)⁻¹ • (pullL (qc s 1) + pullL (qc s qi) + pullL (qc s qj) + pullL (qc s qk))
  | .M => (2:ℝ)⁻¹ • (pullL (qc s 1) + pullL (qc s qi))

private lemma avg_nonneg (s : Finset ℕ) (c : Color) {A : HMat ℕ} (h : 0 ≤ A) :
    0 ≤ avg s c A := by
  cases c <;>
    simp only [avg, smul_apply, add_apply,
      pullL_apply] <;>
    apply smul_nonneg (by norm_num)
  · exact add_nonneg (add_nonneg (add_nonneg (pull_nonneg h _) (pull_nonneg h _))
      (pull_nonneg h _)) (pull_nonneg h _)
  · exact add_nonneg (pull_nonneg h _) (pull_nonneg h _)

private lemma tint_E (x : ℍ) :
    (4:ℝ)⁻¹ • (star (1:ℍ) * x * 1 + star qi * x * qi +
      star qj * x * qj + star qk * x * qk) = Color.E.tint x := by
  ext <;> simp [Color.tint]
  ring

private lemma tint_M (x : ℍ) :
    (2:ℝ)⁻¹ • (star (1:ℍ) * x * 1 + star qi * x * qi) = Color.M.tint x := by
  ext <;> simp [Color.tint] <;> ring

private lemma avg_entry (s : Finset ℕ) (c : Color) (A : HMat ℕ) (i j) :
    avg s c A i j = if i ∈ s ∧ j ∈ s then c.tint (A i j) else 0 := by
  cases c <;>
    simp only [avg, smul_apply, add_apply,
      mat_smul, QMat.smul_apply, mat_add, QMat.add_apply, qc_pull] <;>
    split
  · exact tint_E _
  · simp
  · exact tint_M _
  · simp

public section

/-- Orthogonal projection onto tinted widths on `s`. -/
def tintProj (s : Finset ℕ) : HMat ℕ →L[ℝ] HMat ℕ :=
  avg (s.filter (fun i => color i = .E)) .E + avg (s.filter (fun i => color i = .M)) .M

variable (s : Finset ℕ)

lemma tintProj_nonneg {A : HMat ℕ} (h : 0 ≤ A) : 0 ≤ tintProj s A :=
  add_nonneg (avg_nonneg _ _ h) (avg_nonneg _ _ h)

lemma tintProj_mono : Monotone (tintProj s) := by
  intro A B h
  simpa only [map_sub, sub_nonneg] using tintProj_nonneg s (sub_nonneg.mpr h)

variable (A : HMat ℕ)

lemma tintProj_entry (i j) :
    tintProj s A i j = if i ∈ s ∧ j ∈ s ∧ color i = color j then (color i).tint (A i j) else 0 := by
  simp only [tintProj,add_apply,mat_add,QMat.add_apply,avg_entry,Finset.mem_filter]
  cases color i <;> cases color j <;> simp

lemma tint_tintProj : (tintProj s A).Tint := by
  constructor
  · intro i j h
    rw [tintProj_entry] at h
    split at h
    · next h' => exact h'.2.2
    · contradiction
  · intro i j
    rw [tintProj_entry]
    split
    · exact Color.tint_mem _ _
    · exact zero_mem _

lemma on_tintProj : (tintProj s A).On s := by
  constructor <;> intro i j h <;> rw [tintProj_entry] at h <;> split at h
  · next h' => exact h'.1
  · contradiction
  · next h' => exact h'.2.1
  · contradiction

variable {A}

lemma tintProj_of_tint (hA : A.Tint) (i j) :
    tintProj s A i j = if i ∈ s ∧ j ∈ s then A i j else 0 := by
  rw [tintProj_entry,Color.tint_eq_self _ (hA.mem i j)]
  by_cases h : color i = color j
  · simp [h]
  · simp [h,hA.mat.eq_zero h]

lemma allowed_tintProj (hA : A.Allowed) : (tintProj s A).Allowed := by
  refine ⟨(tint_tintProj s A).mat.color, fun i j => ?_⟩
  rw [tintProj_of_tint s hA.tint]
  split
  · exact hA.mem i j
  · exact zero_mem _

lemma width_tintProj (hA : A.Allowed) : (tintProj s A).Width s :=
  ⟨allowed_tintProj s hA, on_tintProj s A⟩

variable {s}

lemma tintProj_eq_self (hA : A.Tint) (hs : A.On s) : tintProj s A = A := by
  apply ext_apply
  intro i j
  rw [tintProj_of_tint s hA]
  split
  · rfl
  · next h => exact (not_ne_iff.mp fun hn => h ⟨hs.1 hn,hs.2 hn⟩).symm

lemma tintProj_eq_self_iff : tintProj s A = A ↔ A.Tint ∧ A.On s :=
  ⟨fun h => h ▸ ⟨tint_tintProj s A, on_tintProj s A⟩, fun ⟨h,hs⟩ => tintProj_eq_self h hs⟩

variable (s A)

@[simp] lemma tintProj_idem : tintProj s (tintProj s A) = tintProj s A :=
  tintProj_eq_self (tint_tintProj _ _) (on_tintProj _ _)

lemma inner_tintProj (B : HMat ℕ) : ⟪tintProj s A, B⟫ = ⟪A, tintProj s B⟫ := by
  rw [← real_inner_comm A, ← inner_mat, ← inner_mat (tintProj s B),
    QMat.inner_eq_sum (on_tintProj s A).1 (on_tintProj s A).2,
    QMat.inner_eq_sum (on_tintProj s B).1 (on_tintProj s B).2]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [tintProj_entry,tintProj_entry]
  split
  · exact Color.inner_tint _ _ _
  · simp

lemma norm_tintProj_le : ‖tintProj s A‖ ≤ ‖A‖ := by
  rcases (norm_nonneg (tintProj s A)).eq_or_lt with h|h
  · exact h ▸ norm_nonneg _
  · apply le_of_mul_le_mul_right _ h
    rw [← pow_two, ← real_inner_self_eq_norm_sq, inner_tintProj, tintProj_idem]
    exact real_inner_le_norm _ _

end
end HMat
end OAI.NumberTheory.BSD.RADCOM
