module

public import OAI.NumberTheory.EffectiveVojta.Transfer.ArithmeticLimitData
public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldHomomorphism
public import OAI.NumberTheory.EffectiveVojta.Transfer.JacobianGain

/-!
# Gain costs are controlled

If finitely many charts and their Jacobians are represented by field elements
on the smaller internal field, the gain cost computed there is controlled after
pulling to the bigger internal field where the arithmetic limit is formed.
-/

public section

namespace OAI.NumberTheory.EffectiveVojta.Transfer

lemma Controlled.fold_sup {A : Type*} [AddCommGroup A] [Lattice A]
    [IsOrderedAddMonoid A] {d x : A} {ι : Type*} {s : Finset ι} {u : ι → A}
    (hx : Controlled d x) (hu : ∀ i ∈ s, Controlled d (u i)) :
    Controlled d (s.fold max x u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert i s hi ih =>
    rw [Finset.fold_insert hi]
    exact (hu i (Finset.mem_insert_self ..)).sup
      (ih fun j hj => hu j (Finset.mem_insert_of_mem hj))

namespace Limit

variable {C : Type*} {M : ManySortedModel C} [M.Basic]
variable {N : Fam C} [∀ c, Field (N c)] [∀ c, NumberField (N c)] [M.NumberFieldTheory N]
variable {E : Type} [Field E] {H : M.R} {φ : E →+* M.ty N} (ℓ : Limit H φ)
variable {F : Fam C} [∀ c, Field (F c)] [∀ c, NumberField (F c)] [M.NumberFieldTheory F]
variable [Embeds F N] [M.NFHom F N] (σ : M.Hom F N)

lemma ctrl_pull_logAbs {x} (h : ∃ z, φ z = σ x) :
    Controlled ℓ.scl (σ.pull (M.logAbs x)) := by
  obtain ⟨z, hz⟩ := h
  rw [σ.pull_logAbs, ← hz]
  exact ℓ.ctrl z

lemma ctrl_pull_hit {x} (h : ∃ z, φ z = σ x) :
    Controlled ℓ.scl (σ.pull (M.hit x)) := by
  refine (ℓ.ctrl_pull_logAbs σ h).abs.of_le ?_ ?_
  · rw [← σ.pull_zero]
    exact σ.pull_mono (M.hit_nonneg x)
  · rw [← σ.pull_abs]
    exact σ.pull_mono (M.hit_le_abs_logAbs x)

variable {I A : Type} [Fintype I] [Fintype A] [Nonempty A]

lemma ctrl_pull_penalty {x : I → M.ty F} (h : ∀ i, ∃ z, φ z = σ (x i)) :
    Controlled ℓ.scl (σ.pull (penalty x)) := by
  rw [penalty, σ.pull_fold_sup, σ.pull_zero]
  exact .fold_sup .zero fun i _ => ℓ.ctrl_pull_hit σ (h i)

lemma ctrl_pull_gain {J : A → M.ty F} {y : A → I → M.ty F}
    (hJ : ∀ a, ∃ z, φ z = σ (J a))
    (hy : ∀ a i, ∃ z, φ z = σ (y a i)) :
    Controlled ℓ.scl (σ.pull (gain J y)) := by
  rw [gain, σ.pull_sup']
  refine .sup' _ fun a _ => ?_
  rw [σ.pull_sub]
  exact (ℓ.ctrl_pull_logAbs σ (hJ a)).sub (ℓ.ctrl_pull_penalty σ (hy a))

end Limit

end OAI.NumberTheory.EffectiveVojta.Transfer
