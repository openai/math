module

public import OAI.NumberTheory.BSD.C02.Win.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import OAI.NumberTheory.BSD.C02.Win.Matrix
import OAI.NumberTheory.BSD.C02.Win.Basic

/-!
# Duality for window representations

The annihilator of a subspace of `V^I` is taken inside `(V*)^I` via
coordinate pairing. This exchanges joins and meets, is injective (even
in infinite dimension), commutes with blocks and permutations, and
intertwines matrix actions contragrediently.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.HeckeWeil G
open scoped Matrix

namespace OAI.NumberTheory.BSD.C02.Win

variable (I J : Slots)

/-- Inverse transpose on slot mixes. -/
def contra (g : I.GLQ) : I.GLQ where
  __ := act ℚ (mat I g.symm)ᵀ
  invFun := act ℚ (mat I g)ᵀ
  left_inv x := by
    classical
    change act _ _ (act ℚ (mat I g.symm)ᵀ x) = _
    rw [← act_mul, ← Matrix.transpose_mul, mat_symm_mul, Matrix.transpose_one, act_one]
  right_inv x := by
    classical
    change act ℚ (mat I g.symm)ᵀ _ = _
    rw [← act_mul, ← Matrix.transpose_mul, mat_mul_symm, Matrix.transpose_one, act_one]

lemma mat_contra (g : I.GLQ) : mat I (contra I g) = (mat I g.symm)ᵀ :=
  matrix_ext fun x => act_rat_mat I _ x

lemma mat_contra_symm (g : I.GLQ) : mat I (contra I g).symm = (mat I g)ᵀ :=
  matrix_ext fun x => act_rat_mat I _ x

lemma contra_refl : contra I (.refl ..) = .refl .. := by
  classical
  apply mat_injective
  rw [mat_contra, LinearEquiv.refl_symm, mat_refl, Matrix.transpose_one]

lemma contra_trans (g h : I.GLQ) :
    contra I (g.trans h) = (contra I g).trans (contra I h) := by
  apply mat_injective
  rw [mat_contra, show (g.trans h).symm = h.symm.trans g.symm from
        LinearEquiv.ext fun _ => rfl,
      mat_trans, mat_trans, mat_contra, mat_contra, Matrix.transpose_mul]

lemma contra_contra (g : I.GLQ) : contra I (contra I g) = g := by
  apply mat_injective
  rw [mat_contra, mat_contra_symm, Matrix.transpose_transpose]

private lemma mat_outer [DecidableEq J] (g : I.GLQ) (i k : I) (j l : J) :
    mat (I.prod J) (outer I J g) (i,j) (k,l) =
      if j = l then mat I g i k else 0 := by
  classical
  rw [mat_apply, mat_apply]
  change g (fun a => (I.prod J).only (k,l) 1 0 (a,j)) i = _
  split
  · subst l
    apply congrArg (fun x => g x i)
    funext
    simp [Slots.only]
  · rename_i h
    rw [show (fun a => (I.prod J).only (k,l) (1 : ℚ) 0 (a,j)) = 0 by
          funext; simp [Slots.only, h],
        map_zero]
    rfl

lemma contra_outer (g : I.GLQ) :
    contra (I.prod J) (outer I J g) = outer I J (contra I g) := by
  classical
  apply mat_injective
  rw [mat_contra, show (outer I J g).symm = outer I J g.symm from LinearEquiv.ext fun _ => rfl]
  ext ⟨i,j⟩ ⟨k,l⟩
  rw [Matrix.transpose_apply, mat_outer, mat_outer, mat_contra, Matrix.transpose_apply,
    eq_comm (a := l)]

open Module

section

variable (V : Type*) [AddCommGroup V] [Module ℚ V]

def pairDual : (I → Dual ℚ V) ≃ₗ[ℚ] Dual ℚ (I → V) := by
  classical
  exact LinearMap.lsum ℚ (fun _ => V) ℚ

lemma pairDual_apply (φ : I → Dual ℚ V) (x : I → V) :
    pairDual I V φ x = ∑ i, φ i (x i) := by
  classical
  simp [pairDual, LinearMap.lsum_apply]

variable {V}

def ann (P : Submodule ℚ (I → V)) : Submodule ℚ (I → Dual ℚ V) :=
  (Submodule.orderIsoMapComap (pairDual I V)).symm P.dualAnnihilator

lemma mem_ann (P : Submodule ℚ (I → V)) (φ : I → Dual ℚ V) :
    φ ∈ ann I P ↔ ∀ x ∈ P, ∑ i, φ i (x i) = 0 := by
  change pairDual I V φ ∈ P.dualAnnihilator ↔ _
  simp only [Submodule.mem_dualAnnihilator, pairDual_apply]

lemma ann_injective : Function.Injective (ann I (V := V)) := by
  intro _ _ h
  rwa [ann, ann, EmbeddingLike.apply_eq_iff_eq, Subspace.dualAnnihilator_inj] at h

lemma ann_bot : ann I (V := V) ⊥ = ⊤ := by rw [ann, Submodule.dualAnnihilator_bot, map_top]
lemma ann_top : ann I (V := V) ⊤ = ⊥ := by rw [ann, Submodule.dualAnnihilator_top, map_bot]

lemma ann_inf (P Q : Submodule ℚ (I → V)) : ann I (P ⊓ Q) = ann I P ⊔ ann I Q := by
  rw [ann, ann, ann, Subspace.dualAnnihilator_inf_eq, map_sup]

lemma ann_sup (P Q : Submodule ℚ (I → V)) : ann I (P ⊔ Q) = ann I P ⊓ ann I Q := by
  rw [ann, ann, ann, Submodule.dualAnnihilator_sup_eq, map_inf]

lemma act_pair (M : Matrix I J ℚ) (φ : I → Dual ℚ V) (x : J → V) :
    ∑ i, φ i (act V M x i) = ∑ j, act (Dual ℚ V) Mᵀ φ j (x j) := by
  simp only [act_apply, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]

open Box

lemma ann_mix (g : I.GLQ) (P : Submodule ℚ (I → V)) :
    ann I ((subspaces V).mix I (contra I g) P) =
      (subspaces (Dual ℚ V)).mix I g (ann I P) := by
  ext φ
  rw [Box.mem_mix, mem_ann, mem_ann]
  change (∀ x ∈ P.map (act V (mat I (contra I g))), _) ↔ _
  simp [Submodule.mem_map, act_pair, mat_contra]

lemma ann_perm (e : I ≃ J) (P : Submodule ℚ (I → V)) :
    ann J ((subspaces V).perm I J e P) =
      (subspaces (Dual ℚ V)).perm I J e (ann I P) := by
  let d := LinearEquiv.piCongrLeft' ℚ (fun _ => V) e
  let d' := LinearEquiv.piCongrLeft' ℚ (fun _ => Dual ℚ V) e
  ext φ
  obtain ⟨φ,rfl⟩ := d'.surjective φ
  change d' φ ∈ ann J (P.map d.toLinearMap) ↔
    d'.toLinearMap φ ∈ (ann I P).map d'.toLinearMap
  rw [mem_ann, Submodule.mem_map]
  have he (x : I → V) : ∑ j, d' φ j (d x j) = ∑ i, φ i (x i) :=
    e.symm.sum_comp (fun i => φ i (x i))
  rw [d.surjective.forall]
  simp [mem_ann, he]

lemma ann_block (P : I → Submodule ℚ (J → V)) :
    ann (I.prod J) ((subspaces V).block I J P) =
      (subspaces (Dual ℚ V)).block I J (fun i => ann J (P i)) := by
  classical
  ext φ
  rw [mem_ann, mem_block]
  simp only [mem_ann]
  have he (x : I.prod J → V) :
      ∑ p, φ p (x p) = ∑ i : I, ∑ j : J, φ (i,j) (x (i,j)) :=
    Fintype.sum_prod_type _
  simp_rw [he]
  constructor
  · intro h i x hx
    let y (p : I.prod J) := if p.1 = i then x p.2 else 0
    have hy (k : I) : (fun j => y (k,j)) ∈ P k := by
      by_cases g : k = i
      · subst k; simpa [y]
      · simp [y,g]; exact (P k).zero_mem
    have t := h y ((mem_block ..).mpr hy)
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)] at t
    · simpa [y] using t
    · intro k _ g; simp [y,g]
  · intro h x hx
    exact Finset.sum_eq_zero fun i _ => h i _ ((mem_block ..).mp hx i)

end
end OAI.NumberTheory.BSD.C02.Win
