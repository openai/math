module

public import OAI.NumberTheory.Langlands.DG.Vec.Realize
public import OAI.NumberTheory.Langlands.DG.Arity.Basic

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Vec

open CategoryTheory Limits

variable {X Y Z : vec.Obj}

open Arity

variable {I : Type} {x : I → vec.Obj} {p : ∀ i, Y ⟶ x i}

theorem prods_of (e : ∀ n, Y.H n ≃ₗ[ℚ] (∀ i, (x i).H n))
    (h : ∀ n i y, e n y i = H n (p i) y) : Prods p := by
  intro Z
  constructor
  · intro f g w
    apply hom_ext
    intro n
    refine LinearMap.ext (fun z => (e n).injective (funext (fun i => ?_)))
    rw [h,h,← LinearMap.comp_apply,← H_comp,
      show f ≫ p i = g ≫ p i from congrFun w i,H_comp]; rfl
  intro k
  obtain ⟨f,t⟩ := full (fun n => (e n).symm.toLinearMap ∘ₗ LinearMap.pi (fun i => H n (k i)))
  refine ⟨f,funext (fun i => hom_ext (fun n => LinearMap.ext (fun a => ?_)))⟩
  rw [H_comp,t,LinearMap.comp_apply,LinearMap.comp_apply,← h]
  change e n ((e n).symm _) i = _
  rw [LinearEquiv.apply_symm_apply]; rfl

theorem prods (x : I → vec.Obj) : ∃ (Y : vec.Obj) (p : ∀ i, Y ⟶ x i), Prods p := by
  obtain ⟨Y,⟨e⟩⟩ := realize (fun n => ∀ i, (x i).H n)
  choose p hp using fun i => full (Y := x i) (fun n => LinearMap.proj i ∘ₗ (e n).toLinearMap)
  exact ⟨Y,p,prods_of e (by intro n i y; rw [hp]; rfl)⟩

instance : HasProducts.{0} vec.Obj := products (fun _ => prods)

end Vec
end OAI.NumberTheory.Langlands.DG
