module

public import OAI.AlgebraicGeometry.ZilberPink.AdjointTensor.Columns

/-!
# Differential on product columns

Each atom yields its adjoint action on the corresponding slot,
leaving the other slots unchanged. In particular, this gives
faithfulness of the representation.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AdjointTensor

open Matrix
open OAI.NumberTheory.Transcendence Groups
open Pink

namespace FaithfulTensor

open Function
open Module (Dual)

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Frame

open scoped Classical

private lemma eval_slot {X ι : Type} [Preaffine X] [Fintype ι] {x : X}
    (D : ZTangent x) (f : ι → X → ℂ) (hf : ∀ j, Regular (f j))
    (i : ι) (hz : ∀ j, j ≠ i → D.eval (f j) = 0)
    (v : ι → ℂ) (hi : D.eval (f i) = v i) (h : ∀ j, j ≠ i → f j x = v j) :
    D.eval (fun y => ∏ j, f j y) = ∏ j, v j := by
  have rest (s : Finset ι) (n : i ∉ s) : D.eval (fun y => ∏ j ∈ s, f j y) = 0 := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty, D.eval_const]
    | @insert j s m ih =>
      simp only [Finset.mem_insert, not_or] at n
      simp_rw [Finset.prod_insert m]
      rw [D.eval_mul (hf _) (regular_finsetProd _ fun _ _ => hf _),
        ih n.2, hz _ (Ne.symm n.1), zero_mul, mul_zero, zero_add]
  simp_rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  rw [D.eval_mul (hf _) (regular_finsetProd _ fun _ _ => hf _),
    rest _ (Finset.notMem_erase _ _), hi, mul_zero, add_zero]
  exact congrArg _ (Finset.prod_congr rfl fun j hj => h j (Finset.mem_erase.mp hj).1)

variable {G : QGrp} (A : Adj G)

/-- Adjoint action on one atom. -/
def bracket (i : Atom G) (z : i.U) : Module.End ℂ i.U :=
  (LieAlgebra.ad ℂ G.Mat z).restrict (fun _ hx => i.bracket A (i.le z.property) hx)

variable [Fintype (Atom G)] (F : Frame G)

abbrev diff := lieMatrixMap F.rep F.regular

lemma diff_col (i : Atom G) (z : lieOf G.sub) (hz : z.val ∈ i.U) (x : Tuple G) :
    F.diff z *ᵥ F.col x = F.col (update x i (bracket A i ⟨z.val, hz⟩ (x i))) := by
  funext j
  let D := (tangentLie G.sub).symm z
  let proj : Dual ℂ F.Mat :=
    (LinearMap.proj j) ∘ₗ (LinearMap.applyₗ (F.col x)) ∘ₗ Matrix.toLin'.toLinearMap
  rw [diff, lieMatrixMap_eq, col_apply]
  apply (D.dual_deriv F.reg_mat proj).trans
  change D.eval (fun g => (F.mat g *ᵥ F.col x) j) = _
  simp_rw [apply_col, col_apply]
  let f (k : Atom G) (g : G) := F.test j (Ad G g (x k))
  have e (k) : D.eval (f k) = F.test j ⁅z.val, (x k).val⁆ := by
    rw [← lieDeriv_ambientAd, lieDeriv_apply]
    exact (D.dual_deriv (f := fun g => Ad G g (x k))
      (coeffRegular_ambientAd G.sub (x k)) (F.test j)).symm
  refine eval_slot D f (fun k => coeffRegular_ambientAd G.sub (x k) (F.test j)) i ?_ _ ?_ ?_
  · intro k n
    rw [e, A.apart n.symm hz (x k).property, map_zero]
  · rw [e, update_self]; rfl
  · intro k n
    rw [update_of_ne n]
    unfold f
    rw [map_one]; rfl

include A

lemma diff_detect (i : Atom G) (z : lieOf G.sub) (hz : z.val ∈ i.U)
    (d : F.diff z = 0) : z.val = 0 := by
  refine A.noAtomCenter i hz fun y hy => ?_
  have : ∀ i : Atom G, Nontrivial i.U := fun i => Submodule.nontrivial_iff_ne_bot.mpr i.ne
  choose x hx using fun k : Atom G => exists_ne (0 : k.U)
  rw [← lie_skew, neg_eq_zero]
  by_contra n
  have e := F.diff_col A i z hz (update x i ⟨y, hy⟩)
  rw [d, zero_mulVec, update_self, update_idem] at e
  refine F.col_ne _ (fun k => ?_) e.symm
  by_cases b : k = i
  · subst k
    rw [update_self]
    exact fun b => n (congrArg Subtype.val b)
  · rw [update_of_ne b]
    exact hx k

/-- Faithfulness. -/
lemma inj : Injective F.rep := by
  apply F.rep.ker_eq_bot_iff.mp
  refine bot_unique fun g hg => A.faithful g fun x hx => ?_
  rw [← A.cover] at hx
  refine Submodule.iSup_induction _ (motive := fun x => Ad G g x = x) hx ?_ (map_zero _) ?_
  · intro i y hy
    let z : lieOf G.sub := ⟨y, i.le hy⟩
    rw [show Ad G g y = (lieConj g z).val from (coe_lieConj g z).symm]
    apply sub_eq_zero.mp
    refine F.diff_detect A i (lieConj g z - z)
      (i.U.sub_mem (show (lieConj g z).val ∈ i.U from ?_) hy) ?_
    · rw [coe_lieConj]
      exact i.stable g hy
    · change F.rep g = 1 at hg
      rw [map_sub, diff, lieMatrixMap_conj, hg, inv_one, Units.val_one, one_mul, mul_one,
        sub_self]
  · intro x y a b
    rw [map_add, a, b]

end Frame
end FaithfulTensor
end OAI.AlgebraicGeometry.ZilberPink.AdjointTensor
