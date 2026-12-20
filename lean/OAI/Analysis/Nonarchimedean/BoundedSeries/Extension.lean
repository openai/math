module

public import OAI.Analysis.Nonarchimedean.BoundedSeries.Substitution
public import OAI.Analysis.Nonarchimedean.ContractiveHom.Metric

/-!
# Extending coefficient maps that take values in series

A contractive homomorphism from the coefficient ring to bounded series extends
uniquely while fixing the variable. Extension preserves distances between maps.
If the constant term of the original map is the identity, its extension is an
isometric automorphism. We construct the inverse recursively by stripping off
successive coefficients.
-/

@[expose] public section

noncomputable section

namespace OAI.Analysis.Nonarchimedean.BoundedSeries

variable {R S T : Type*}
  [NormedCommRing R] [IsUltrametricDist R]
  [NormedCommRing S] [IsUltrametricDist S]
  [NormedCommRing T] [IsUltrametricDist T]

open OAI.RingTheory
open Filter
open scoped Topology

/-! ### Extension and distance -/

/-- Extend a map on coefficients to bounded power series, fixing `X`. -/
def extend [NormOneLeOne S] (φ : R →+*₁ BoundedSeries S) :
    BoundedSeries R →+*₁ BoundedSeries S :=
  reparam₂ φ X

section

variable [NormOneLeOne S] (φ ψ : R →+*₁ BoundedSeries S)

@[simp] theorem extend_C (a) : extend φ (C a) = φ a := reparam₂_C ..

@[simp] theorem extend_X : extend φ X = X :=
  reparam₂_X φ constantCoeff_X norm_X_le

@[simp] theorem constantCoeff_extend (f) :
    constantCoeff (extend φ f) = constantCoeff (φ (constantCoeff f)) :=
  constantCoeff_reparam₂ ..

@[simp] theorem extend_comp_C : (extend φ).comp C = φ :=
  ContractiveHom.ext (extend_C φ)

theorem extend_comp_C_of_X (F : BoundedSeries R →+*₁ BoundedSeries S) (h : F X = X) :
    extend (F.comp C) = F := by
  apply hom_ext_of_constantCoeff <;> simp [h]

theorem coeff_extend (f) (n) :
    coeff n (extend φ f) =
      ∑ i ∈ Finset.range (n+1), coeff n (φ (coeff i f) * X^i) :=
  coeff_reparam₂ _ constantCoeff_X norm_X_le f n

theorem norm_X_pow_le (n : ℕ) : ‖(X : BoundedSeries S)^n‖ ≤ 1 := by
  cases n with
  | zero => rw [pow_zero]; exact norm_one_le
  | succ n =>
    exact (norm_pow_le' _ (Nat.succ_pos n)).trans (pow_le_one₀ (norm_nonneg _) norm_X_le)

@[simp] theorem dist_extend : dist (extend φ) (extend ψ) = dist φ ψ := by
  apply le_antisymm
  · refine (ContractiveHom.dist_le_iff dist_nonneg).mpr fun f => norm_le_iff.mpr fun n => ?_
    rw [map_sub, coeff_extend, coeff_extend, ← Finset.sum_sub_distrib]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    intro i _
    rw [← map_sub, ← sub_mul]
    refine (norm_coeff_le ..).trans ((norm_mul_le ..).trans ?_)
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_X_pow_le i)).trans
      ((φ.norm_sub_le ψ _).trans (mul_le_mul_of_nonneg_left (norm_coeff_le ..) dist_nonneg))
  · simpa using ContractiveHom.dist_precomp_le C (extend φ) (extend ψ)

theorem dist_eq_comp_C {F G : BoundedSeries R →+*₁ BoundedSeries S}
    (hf : F X = X) (hg : G X = X) :
    dist F G = dist (F.comp C) (G.comp C) := by
  rw [← dist_extend (F.comp C), extend_comp_C_of_X _ hf, extend_comp_C_of_X _ hg]

end

@[simp] theorem extend_id [NormOneLeOne R] :
    extend C = ContractiveHom.id (BoundedSeries R) := by
  apply hom_ext_of_constantCoeff <;> simp

/-! ### Inverting based endomorphisms -/

section Inverse

variable (φ : R →+*₁ BoundedSeries R)

private def step (f : BoundedSeries R) : BoundedSeries R :=
  tail (f - φ (constantCoeff f))

private theorem norm_iter_step (n) (f) : ‖(step φ)^[n] f‖ ≤ ‖f‖ := by
  induction n generalizing f with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    refine (ih (step φ f)).trans ((tail_norm_le _).trans ?_)
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max ..).trans
      (max_le le_rfl (by rw [norm_neg]; exact (φ.norm_le _).trans (constantCoeff.norm_le _)))

private def solve (f : BoundedSeries R) : BoundedSeries R :=
  ofCoeff (fun n => constantCoeff ((step φ)^[n] f))
    ⟨_, fun n => (constantCoeff.norm_le _).trans (norm_iter_step φ n f)⟩

private theorem coeff_solve (f) (n) :
    coeff n (solve φ f) = constantCoeff ((step φ)^[n] f) :=
  coeff_ofCoeff ..

private theorem norm_solve_le (f) : ‖solve φ f‖ ≤ ‖f‖ := by
  refine norm_le_iff.mpr fun n => ?_
  rw [coeff_solve]
  exact (constantCoeff.norm_le _).trans (norm_iter_step φ n f)

private theorem constantCoeff_solve (f) : constantCoeff (solve φ f) = constantCoeff f := by
  rw [← coeff_zero_eq, coeff_solve]; rfl

private theorem tail_solve (f) : tail (solve φ f) = solve φ (step φ f) :=
  ext (by simp [coeff_solve, Function.iterate_succ_apply])

variable [NormOneLeOne R] (h : ∀ a, constantCoeff (φ a) = a)
include h

private theorem step_extend (f) :
    step φ (extend φ f) = extend φ (tail f) := by
  rw [step, constantCoeff_extend, h]
  have : extend φ f - φ (constantCoeff f) = X * extend φ (tail f) := by
    nth_rw 1 [eq_X_mul_tail_add_C f]
    rw [map_add, map_mul, extend_C, extend_X, add_sub_cancel_right]
  rw [this]
  exact ext (by simp [coeff_succ_X_mul])

private theorem solve_extend (f) : solve φ (extend φ f) = f := by
  apply ext
  intro n
  induction n generalizing f with
  | zero => simp [coeff_zero_eq, constantCoeff_solve, h]
  | succ n ih =>
    rw [← coeff_tail, tail_solve, step_extend φ h, ih, coeff_tail]

private theorem extend_solve (f) : extend φ (solve φ f) = f := by
  apply ext
  intro n
  induction n generalizing f with
  | zero => simp [coeff_zero_eq, constantCoeff_solve, h]
  | succ n ih =>
    rw [eq_X_mul_tail_add_C (solve φ f), tail_solve, constantCoeff_solve,
      map_add, map_mul, extend_X, extend_C,
      map_add, coeff_succ_X_mul, ih, step, coeff_tail, map_sub, sub_add_cancel]

theorem bijective_extend : Function.Bijective (extend φ) :=
  ⟨Function.LeftInverse.injective (solve_extend φ h),
    Function.RightInverse.surjective (extend_solve φ h)⟩

theorem norm_extend (f) : ‖extend φ f‖ = ‖f‖ := by
  apply le_antisymm ((extend φ).norm_le _)
  simpa only [solve_extend φ h] using norm_solve_le φ (extend φ f)

theorem isometry_extend : Isometry (extend φ) :=
  (AddMonoidHomClass.isometry_iff_norm _).mpr (norm_extend φ h)

/-- A based map extends to an isometric automorphism. -/
def extendEquiv (h : ∀ a, constantCoeff (φ a) = a) : BoundedSeries R ≃+*₁ BoundedSeries R :=
  .ofBijective (extend φ) (bijective_extend φ h) (isometry_extend φ h)

@[simp] theorem extendEquiv_apply (f) : extendEquiv φ h f = extend φ f := rfl

@[simp] theorem extendEquiv_hom : (extendEquiv φ h).hom = extend φ := rfl

end Inverse

theorem exists_inverse_of_based [NormOneLeOne R] (F : BoundedSeries R →+*₁ BoundedSeries R)
    (h : ∀ a, constantCoeff (F (C a)) = a) (hx : F X = X) :
    ∃ G : BoundedSeries R →+*₁ BoundedSeries R, Function.LeftInverse G F ∧ Function.RightInverse G F := by
  let e := extendEquiv (F.comp C) h
  have he : e.hom = F := extend_comp_C_of_X F hx
  use e.symm.hom
  rw [← he]
  exact ⟨e.symm_apply_apply, e.apply_symm_apply⟩

end OAI.Analysis.Nonarchimedean.BoundedSeries
