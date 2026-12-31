module

public import OAI.NumberTheory.Langlands.AdeleBasic

/-!
# Induction on idèles
-/

public section

namespace OAI.NumberTheory.Langlands

variable {K : Type} [Field K] [NumberField K]

namespace Idele

@[elab_as_elim]
theorem mul_induction {p : Idele K → Prop} (x : Idele K) (h1 : p 1)
    (hmul : ∀ x y, p x → p y → p (x * y))
    (hsingle : ∀ v a, p (single v a)) (hc : IsClosed {x | p x}) :
    p x := by
  classical
  obtain ⟨x, rfl⟩ := (equiv K).symm.surjective x
  refine RestrictedProduct.mul_induction (B := Place.ringUnits) (p := fun x =>
    p ((equiv K).symm x)) x (by simpa) (fun x y hx hy => ?_) hsingle
    (hc.preimage (equiv K).symm.continuous)
  rw [map_mul]
  exact hmul _ _ hx hy

theorem hom_ext_single {M : Type*} [Monoid M] [TopologicalSpace M] [T2Space M]
    (f g : Idele K →ₜ* M) (h : ∀ v a, f (single v a) = g (single v a)) :
    f = g :=
  DFunLike.ext _ _ fun x => mul_induction x (by simp)
    (fun x y hx hy => by rw [map_mul, map_mul, hx, hy]) h
    (isClosed_eq f.continuous g.continuous)

end Idele

namespace IdeleClass

@[elab_as_elim]
theorem mul_induction {p : IdeleClass K → Prop} (x : IdeleClass K) (h1 : p 1)
    (hmul : ∀ x y, p x → p y → p (x * y))
    (hsingle : ∀ v a, p (single v a)) (hc : IsClosed {x | p x}) :
    p x := by
  obtain ⟨x, rfl⟩ := mk_surjective K x
  induction x using Idele.mul_induction with
  | h1 => simpa
  | hmul => rw [map_mul]; apply hmul <;> assumption
  | hsingle => rw [mk_single]; apply hsingle
  | hc => exact hc.preimage (mk K).continuous

theorem hom_ext_single {M : Type*} [Monoid M] [TopologicalSpace M] [T2Space M]
    (f g : IdeleClass K →ₜ* M) (h : ∀ v a, f (single v a) = g (single v a)) :
    f = g :=
  DFunLike.ext _ _ fun x => mul_induction x (by simp)
    (fun x y hx hy => by rw [map_mul, map_mul, hx, hy]) h
    (isClosed_eq f.continuous g.continuous)

end IdeleClass

end OAI.NumberTheory.Langlands
