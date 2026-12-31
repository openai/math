module

public import OAI.NumberTheory.Langlands.DG.Vec.Realize
public import OAI.NumberTheory.Langlands.DG.Arity.Basic
public import Mathlib.Algebra.DirectSum.Module

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Vec

open CategoryTheory Limits

variable {X Y Z : vec.Obj}

open Arity
open scoped DirectSum

variable {I : Type} {x : I → vec.Obj} {j : ∀ i, x i ⟶ Y}

open scoped Classical

def sumH (j : ∀ i, x i ⟶ Y) (n) : (⨁ i, (x i).H n) →ₗ[ℚ] Y.H n :=
  DirectSum.toModule _ _ _ (fun i => H n (j i))

theorem sums_of (e : ∀ n, (⨁ i, (x i).H n) ≃ₗ[ℚ] Y.H n)
    (h : ∀ n i a, e n (DirectSum.of _ i a) = H n (j i) a) :
    Sums j := by
  intro Z
  constructor
  · intro f g w
    apply hom_ext
    intro n
    apply LinearMap.ext
    intro y
    obtain ⟨y,rfl⟩ := (e n).surjective y
    exact DirectSum.induction_on y (by simp)
      (by intro i a; rw [h,← LinearMap.comp_apply,← H_comp,
            show j i ≫ f = j i ≫ g from congrFun w i,H_comp]; rfl)
      (by intro _ _ p q; rw [map_add,map_add,p,q,map_add])
  intro k
  obtain ⟨f,t⟩ := full (fun n => sumH k n ∘ₗ (e n).symm.toLinearMap)
  refine ⟨f,funext (fun i => hom_ext (fun n => LinearMap.ext (fun a => ?_)))⟩
  rw [H_comp,t,LinearMap.comp_apply,LinearMap.comp_apply,← h]
  change sumH k n ((e n).symm _) = _
  rw [LinearEquiv.symm_apply_apply,sumH]
  exact DirectSum.toModule_lof ..

private theorem direct (x : I → vec.Obj) :
    ∃ (Y : vec.Obj) (j : ∀ i, x i ⟶ Y) (e : ∀ n, (⨁ i, (x i).H n) ≃ₗ[ℚ] Y.H n),
      ∀ n i a, e n (DirectSum.of _ i a) = H n (j i) a := by
  obtain ⟨Y,⟨e⟩⟩ := realize (fun n => ⨁ i, (x i).H n)
  choose j hj using fun i => full (X := x i)
    (fun n => (e n).symm.toLinearMap ∘ₗ DirectSum.lof ℚ I (fun i => (x i).H n) i)
  exact ⟨Y,j,fun n => (e n).symm, by intro n i a; rw [hj]; rfl⟩

theorem sums (x : I → vec.Obj) : ∃ (Y : vec.Obj) (j : ∀ i, x i ⟶ Y), Sums j := by
  obtain ⟨Y,j,e,he⟩ := direct x
  exact ⟨Y,j,sums_of e he⟩

instance : HasCoproducts.{0} vec.Obj := coproducts (fun _ => sums)

/-- Cohomology classes in sums are generated from individual factors. -/
theorem sum_ind (s : Sums j) (n : ℤ)
    (P : Y.H n → Prop) (zero : P 0)
    (add : ∀ u v, P u → P v → P (u+v))
    (one : ∀ i a, P (H n (j i) a))
    (y : Y.H n) : P y := by
  -- Split through a sum built from direct sums.
  obtain ⟨T,k,e,ht⟩ := direct x
  obtain ⟨g,hg⟩ := (sums_of _ ht).iso s
  have q (b) : P (H n g.hom (e n b)) := by

    induction b using DirectSum.induction_on with
    | zero => simpa
    | add _ _ a b => rw [map_add,map_add]; exact add _ _ a b
    | of => rw [ht,← LinearMap.comp_apply,← H_comp,hg]; exact one ..
  have z := q ((e n).symm (H n g.inv y))
  rw [LinearEquiv.apply_symm_apply,← LinearMap.comp_apply,
      ← H_comp,g.inv_hom_id,H_id] at z
  exact z

end Vec
end OAI.NumberTheory.Langlands.DG
