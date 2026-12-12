module

public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.NumberField

/-!
# Gain

Costs in a many-sorted model. The gain for a finite list of charts is the pointwise
maximum of log absolute value (e.g. of a Jacobian determinant) minus a
penalty for the chart. The penalty charges one value-group step in case
some coordinate has nonzero log absolute value.

By convention log absolute value is zero on zero; in intended applications,
coordinates and determinants are nonzero.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Transfer
open ManySortedModel

universe u
variable {C : Type u} {M : ManySortedModel C} [M.Basic] {F : Fam C}
variable [∀ c, Field (F c)] [∀ c, NumberField (F c)] [M.NumberFieldTheory F]
variable {I A : Type} [Fintype I] [Fintype A] [Nonempty A]

/-- One-step penalty. -/
def penalty (x : I → M.ty F) : M.Cost F :=
  Finset.univ.fold max 0 fun i => M.hit (x i)

/-- Gain. -/
def gain (J : A → M.ty F) (y : A → I → M.ty F) : M.Cost F :=
  Finset.univ.sup' Finset.univ_nonempty fun a => M.logAbs (J a) - penalty (y a)

section
variable (x : I → M.ty F) (v : M.Place F)

lemma penalty_apply :
    penalty x v = if ∀ i, M.logAbs (x i) v = 0 then 0 else v.step := by
  rw [penalty, Cost.fold_sup_apply, Cost.zero_apply]
  split
  next h =>
    apply le_antisymm
    · exact (Finset.fold_max_le _).2 ⟨le_rfl, fun i _ => by rw [hit_apply, ite_eq_left (h i)]⟩
    · exact (Finset.le_fold_max _).2 (.inl le_rfl)
  next h =>
    apply le_antisymm
    · exact (Finset.fold_max_le _).2 ⟨v.step_nonneg, fun i _ => v.hit_le_step _⟩
    · obtain ⟨i, hi⟩ := not_forall.mp h
      exact (Finset.le_fold_max _).2 (.inr ⟨i, Finset.mem_univ _, by rw [hit_apply, ite_eq_right hi]⟩)

lemma penalty_nonneg : 0 ≤ penalty x :=
  Cost.nonneg_iff.mpr fun v => by
    rw [penalty_apply]
    exact ite_nonneg le_rfl v.step_nonneg

lemma penalty_le_step : penalty x v ≤ v.step := by
  rw [penalty_apply]
  split
  · exact v.step_nonneg
  · exact le_rfl

end

variable (J : A → M.ty F) (y : A → I → M.ty F) (v : M.Place F)

lemma gain_apply :
    gain J y v = Finset.univ.sup' Finset.univ_nonempty
      fun a => M.logAbs (J a) v - penalty (y a) v := by
  simp only [gain, Cost.sup'_apply, Cost.sub_apply]

lemma exists_chart : ∃ a, gain J y v = M.logAbs (J a) v - penalty (y a) v := by
  rw [gain_apply]
  exact (Finset.exists_mem_eq_sup' ..).imp fun _ => And.right

lemma le_gain (a : A) : M.logAbs (J a) v - penalty (y a) v ≤ gain J y v := by
  rw [gain_apply]
  exact Finset.le_sup' (fun a => M.logAbs (J a) v - penalty (y a) v) (Finset.mem_univ a)

end OAI.NumberTheory.EffectiveVojta.Transfer
