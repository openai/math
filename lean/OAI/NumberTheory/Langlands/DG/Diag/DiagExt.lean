module

public import OAI.NumberTheory.Langlands.DG.TensorShape

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

universe u v
open Diag Shape.Box

variable {K L : Shape} {D : DGCat.{u}} {C : DGCat.{v}}

namespace Diag

/-- It suffices to compare diagram values on augmentation ideals. -/
theorem ext_ker {f g : Diag K D} (o : ∀ i, f.ob i = g.ob i)
    (t : ∀ {i j} (a : K.edge i j), K.eps a = 0 → f.on a ≍ g.on a) : f = g := by
  refine Diag.ext (funext o) ?_
  intro i j a
  by_cases h : i = j
  · subst j
    have ea : K.eps (a - K.eps a • K.point i) = 0 := by simp
    simpa only [map_sub,map_smul,f.on_point,g.on_point,smul_zero,sub_zero] using t _ ea
  · exact t a (K.eps_off h a)

private theorem tensor_heq
    {i k : K.Obj} {j l : L.Obj}
    {X Y X' Y' : D.Obj}
    (o : X = X') (p : Y = Y')
    (u : edge K L (i,j) (k,l) →ₗ[ℚ] D.hom X Y)
    (v : edge K L (i,j) (k,l) →ₗ[ℚ] D.hom X' Y')
    (h : ∀ a x, u (pair K L a x) ≍ v (pair K L a x)) (z) :
    u z ≍ v z := by
  subst X' Y'
  apply heq_of_eq
  induction z using Gr.tensor_induction with
  | add _ _ b c => rw [map_add,map_add,b,c]
  | pair => exact eq_of_heq (h _ _)

private theorem point_ker
    {i : K.Obj} {X Y X' Y' : D.Obj}
    (o : X = X') (p : Y = Y')
    (u : K.edge i i →ₗ[ℚ] D.hom X Y)
    (v : K.edge i i →ₗ[ℚ] D.hom X' Y')
    (pt : u (K.point i) ≍ v (K.point i))
    (h : ∀ a, K.eps a = 0 → u a ≍ v a) (a) :
    u a ≍ v a := by
  subst X' Y'
  have t := eq_of_heq (h (a - K.eps a • K.point i) (by simp))
  rw [map_sub,map_sub,map_smul,map_smul,eq_of_heq pt,sub_left_inj] at t
  exact heq_of_eq t

theorem tensor_ext {f g : Diag (K.tensor L) D}
    (o : ∀ i j, f.ob (i,j) = g.ob (i,j))
    (p : ∀ (i) {j l} (x : L.edge j l),
      f.on (pair K L (K.point i) x) ≍ g.on (pair K L (K.point i) x))
    (t : ∀ {i k j l} (a : K.edge i k) (_ : K.eps a = 0) (x : L.edge j l),
      f.on (pair K L a x) ≍ g.on (pair K L a x)) : f = g := by
  refine Diag.ext (funext fun z => o z.1 z.2) ?_
  rintro ⟨i,j⟩ ⟨k,l⟩
  refine tensor_heq (o i j) (o k l) f.on g.on ?_
  intro a x
  by_cases h : i = k
  · subst k
    exact point_ker (o i j) (o i l)
      (f.on ∘ₗ (pair K L).flip x)
      (g.on ∘ₗ (pair K L).flip x)

      (p i x) (fun b e => t b e x) a
  · exact t a (K.eps_off h a) x

theorem tensor_strict_ext {F G : Strict C (K.tensor L ⤇ D)}
    (o : ∀ X i j, (F.obj X).ob (i,j) = (G.obj X).ob (i,j))
    (p : ∀ X i {j l} (x : L.edge j l),
      (F.obj X).on (pair K L (K.point i) x) ≍ (G.obj X).on (pair K L (K.point i) x))
    (t : ∀ X {i k j l} (a : K.edge i k) (_ : K.eps a = 0) (x : L.edge j l),
      (F.obj X).on (pair K L a x) ≍ (G.obj X).on (pair K L a x))
    (m : ∀ {X Y} (z : C.hom X Y) {i k j l} (a : K.edge i k) (x : L.edge j l),
      eval (F.map z) (pair K L a x) ≍ eval (G.map z) (pair K L a x)) :
    F = G := by
  have h (X) : F.obj X = G.obj X := tensor_ext (o X) (p X) (t X)
  refine Strict.ext h fun z => hom_heq (h _) (h _) ?_
  rintro ⟨i,j⟩ ⟨k,l⟩
  exact tensor_heq (o _ i j) (o _ k l) _ _ (m z)

end Diag
end OAI.NumberTheory.Langlands.DG
