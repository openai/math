module

public import OAI.NumberTheory.Langlands.DG.Linearization
public import OAI.NumberTheory.Langlands.DG.Lin

/-!
# Ordinary indexing categories

A diagram indexed by a small category J in a rational dg category
is modeled by an enhanced functor from `ordinary J`, i.e. the dg
category obtained by rational linearization (concentrated in degree zero).
-/

namespace OAI.NumberTheory.Langlands.DG

open CategoryTheory

noncomputable section

@[expose, instance_reducible] public def ordinary (J : Type) [Category.{0} J] : DGCat.{0} :=
  lin (Linearization J)

namespace ordinary

open Linearization
variable {J : Type} [Category.{0} J] {D : DGCat}
    (acyclic : ∀ x y : J, (x ⟶ y) → (y ⟶ x) → x = y)
    (X : J → D.Obj) {x y z : J}

open Classical in
private def onArrow (x y : J) : D.Z (X x) (X y) :=
  if h : x = y then h ▸ D.zid (X x) else 0

omit [Category J] in
private lemma onArrow_self : ((onArrow X x x).val) = D.id (X x) := by
  simp [onArrow,DGCat.zid]

omit [Category J] in
private lemma onArrow_ne (h : x ≠ y) : ((onArrow X x y).val) = 0 := by
  simp [onArrow,h]

private def onHom (x y : J) : H x y →ₗ[ℚ] D.hom (X x) (X y) :=
  (D.Z (X x) (X y)).subtype.comp (lift (fun _ => onArrow X x y))

private lemma onHom_gen (f : x ⟶ y) : onHom X x y (gen f) = (onArrow X x y).val := by
  rw [onHom, LinearMap.comp_apply, lift_gen]
  rfl

include acyclic in
private lemma comp (f : H x y) (g : H y z) :
    onHom X x z (mul f g) = D.comp (onHom X y z g) (onHom X x y f) := by
  induction f using Linearization.elim
  case gen f =>
    induction g using Linearization.elim
    case gen g =>
      rw [mul_gen,onHom_gen,onHom_gen,onHom_gen]
      by_cases h : x = y
      · subst y; rw [onArrow_self,D.comp_id]
      · have hx : x ≠ z := by
          rintro rfl
          exact h (acyclic _ _ f g)
        rw [onArrow_ne X h,onArrow_ne X hx,map_zero]
    all_goals simp [*]
  all_goals simp [*]

include acyclic in
/-- With no return arrows through other vertices, realize any tuple
via identity on loops and zero on other arrows. -/
public lemma realize (Y : (ordinary J).Obj → D.Obj) :
    ∃ F : Strict (ordinary J) D, F.obj = Y := by
  let X : J → D.Obj := fun x => Y ⟨x⟩
  have mem {x y} (f : H x y) : onHom X x y f ∈ D.Z _ _ :=
    (lift (fun _ => onArrow X x y) f).property
  refine ⟨⟨Y,fun {x y} => ⟨onHom X x.val y.val,?_,?_⟩,?_,?_⟩,rfl⟩
  · intro n f hf
    by_cases h : f = 0
    · subst f; erw [map_zero]; exact Deg.zero _ _
    obtain rfl : n = 0 := hf.unique rfl h
    exact (mem f).1
  · intro f
    exact (mem f).2.trans (map_zero (onHom X x.val y.val)).symm
  · exact fun x => (onHom_gen X (𝟙 x.val)).trans (onArrow_self X)
  · exact fun g f => comp acyclic X f g

end ordinary
end
end OAI.NumberTheory.Langlands.DG
