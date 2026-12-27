module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Column
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Linear

/-!
# Installing a column projector on a power

Combines the column with the multiplicative label action in a preadditive category.
Proves idempotence directly (by applying Hom). Includes its coordinate description
in any additive realization, for use on points and Tate modules.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory
open scoped TensorProduct

attribute [local instance 1100] intEndAlgebra

variable {C : Type*} [Category* C] [Preadditive C]

/-- Data presenting `Y` as a power of `X`. -/
structure Amplification (ι : Type*) [Fintype ι] (X Y : C) where
  inj : ι → (X ⟶ Y)
  pr : ι → (Y ⟶ X)
  inj_pr (i) : inj i ≫ pr i = 𝟙 X
  inj_pr_ne {i j} : i ≠ j → inj i ≫ pr j = 0
  sum_pr_inj : ∑ i, pr i ≫ inj i = 𝟙 Y

namespace Amplification

variable {k G T ι : Type*} [Field k] [Group G] [Fintype G] [AddCommGroup T] [Module k T]
variable [Fintype ι] {τ : Representation k G T}
variable {X Y : C} (a : Amplification ι X Y) (c : Column τ ι) (f : G → k ⊗[ℤ] End X)

/-- No amplification necessary for singleton index. -/
def single (X : C) : Amplification Unit X X where
  inj _ := 𝟙 X
  pr _ := 𝟙 X
  inj_pr _ := Category.id_comp _
  inj_pr_ne h := (h (Subsingleton.elim ..)).elim
  sum_pr_inj := by simp

/-- Universal row, a column sum valued in `Hom(Y, X)`. -/
def row : T →ₗ[k] k ⊗[ℤ] (Y ⟶ X) :=
  c.sum fun i g => tcomp (endAsHom (f g)) (1 ⊗ₜ a.pr i)

/-- The projector using label action `f`. -/
def proj : k ⊗[ℤ] End Y :=
  endAsHom.symm (∑ i, tcomp (1 ⊗ₜ a.inj i) (a.row c f (c.gen i)))

theorem pr_proj (i : ι) :
    tcomp (1 ⊗ₜ a.pr i) (endAsHom (a.proj c f)) = a.row c f (c.gen i) := by
  rw [proj, LinearEquiv.apply_symm_apply, map_sum]
  simp only [← tcomp_assoc, tcomp_tmul, one_mul]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _), a.inj_pr i, id_tcomp]
  exact fun j _ h => by rw [a.inj_pr_ne h]; simp

section

variable (hf : ∀ g h, f g * f h = f (g * h))
include hf

theorem row_act (t : T) (g : G) :
    tcomp (endAsHom (f g)) (a.row c f t) = a.row c f (τ g t) := by
  rw [row, c.map_sum, c.sum_act]
  simp only [← tcomp_assoc, ← endAsHom_mul, hf]

theorem row_proj (t : T) :
    tcomp (a.row c f t) (endAsHom (a.proj c f)) = a.row c f t := by
  change tcomp.flip _ (a.row c f t) = _
  conv_lhs =>
    rw [row, c.map_sum]
    simp only [LinearMap.flip_apply, tcomp_assoc, pr_proj, row_act _ _ _ hf]
  exact c.sample _ _

theorem proj_idem : IsIdempotentElem (a.proj c f) := by
  apply endAsHom.injective
  rw [endAsHom_mul]
  generalize hm : endAsHom (a.proj c f) = m
  conv_lhs =>
    arg 1
    rw [← hm, proj, LinearEquiv.apply_symm_apply]
  simp only [map_sum, LinearMap.sum_apply, tcomp_assoc, ← hm, row_proj _ _ _ hf]
  rw [proj, LinearEquiv.apply_symm_apply]

end

theorem proj_single (c : Column τ Unit) :
    (single X).proj c f = ∑ g : G, c.read () (τ g⁻¹ (c.gen ())) • f g := by
  apply endAsHom.injective
  rw [proj, LinearEquiv.apply_symm_apply, Fintype.sum_unique, row, Column.sum_apply,
    Fintype.sum_unique]
  simp [single]

variable {V : C → Type*} [∀ X, AddCommGroup (V X)] [∀ X, Module k (V X)]
variable (r : CoeffRealization k V)

/-- A power also after realization. -/
def pi : V Y ≃ₗ[k] (ι → V X) where
  toFun y i := r.map (a.pr i) y
  invFun x := ∑ i, r.map (a.inj i) (x i)
  left_inv y := by
    simp only [← LinearMap.comp_apply, ← r.map_comp, ← LinearMap.sum_apply,
      ← map_sum, sum_pr_inj, r.map_id, LinearMap.id_apply]
  right_inv x := by
    funext i
    simp only [map_sum, ← LinearMap.comp_apply, ← r.map_comp]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _), a.inj_pr, r.map_id, LinearMap.id_apply]
    exact fun j _ h => by rw [a.inj_pr_ne h]; simp
  map_add' _ _ := funext fun i => (r.map (a.pr i)).map_add _ _
  map_smul' _ _ := funext fun i => (r.map (a.pr i)).map_smul _ _

variable {M : Type*} [AddCommGroup M] [Module k M] (E : V X ≃ₗ[k] M)

/-- Compose with an auxiliary equivalence (for restriction of scalars). -/
def arrays : V Y ≃ₗ[k] (ι → M) :=
  (a.pi r).trans (LinearEquiv.piCongrRight fun _ => E)

theorem arrays_proj (s : G → M → M) (hs : ∀ g x, E (r.endAct (f g) x) = s g (E x))
    (y : V Y) (i : ι) :
    a.arrays r E (r.endAct (a.proj c f) y) i =
      c.sum (fun j g => s g (a.arrays r E y j)) (c.gen i) := by
  have aux : r.map (a.pr i) = r.act (1 ⊗ₜ a.pr i) := by simp
  change E (r.map (a.pr i) _) = _
  rw [aux, r.endAct_eq, ← LinearMap.comp_apply, ← r.act_comp, pr_proj]
  change (E.toLinearMap ∘ₗ r.act.flip y) _ = _
  rw [row, c.map_sum]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.flip_apply, r.act_comp,
    r.act_tmul, one_smul, ← r.endAct_eq, hs]
  rfl

end Amplification
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
