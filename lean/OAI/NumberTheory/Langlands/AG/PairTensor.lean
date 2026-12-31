module

public import OAI.NumberTheory.Langlands.AG.WPerfBundle
public import OAI.NumberTheory.Langlands.AG.BComplex.TensorTriangle
import OAI.NumberTheory.Langlands.AG.BComplex.TensorExact

/-! # Tensoring pairs -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.AG
open CategoryTheory
open scoped TensorProduct

namespace BComplex

variable {R : Type} [CommRing R]
variable {A B C : ModuleCat.{0} R}

def fromSingles (f : A ⊗[R] B →ₗ[R] C) :
    Hom ((single A 0).tensor (single B 0)) (single C 0) where
  m := f
  p_m i z := by
    induction z using tensorInd (single A 0) (single B 0) with
    | mem n a b _ =>
      rw [p_tmul _ _ (single_cy _ _ a).deg,sub_zero,single_p,single_p]
      split <;> simp
    | add _ _ h k => rw [map_add,map_add,h,k,map_add,map_add]
  d_m z := by
    induction z using tensorInd (single A 0) (single B 0) with
    | mem => rw [single_d,d_tmul,single_d,single_d]; simp
    | add _ _ h k => rw [map_add,map_add,h,k,map_add,map_add]

end BComplex

open BComplex Mesh
variable {k : Type} [CommRing k]

namespace Mesh.MD

variable {X : Mesh k}

structure Cross (M N P : MD X) where
  op {A} (x : X.pt A) : M.obj x ⊗[A] N.obj x →ₗ[A] P.obj x
  bij {A} (x : X.pt A) : Function.Bijective (op x)
  nat {A B} {φ : A ⟶ B} {x y} (a : X.arr φ x y) (m n) :
    P.map a (op x (m ⊗ₜ n)) = op y (M.map a m ⊗ₜ N.map a n)


variable {M N P Q U : MD X} (i : Cross M U P)

abbrev Cross.singles {A} (x : X.pt A) :
    BComplex.Hom (((M.single 0).obj x).tensor ((U.single 0).obj x)) ((P.single 0).obj x) :=
  fromSingles (i.op x)

lemma Cross.nat_single {A B} {φ : A ⟶ B} {x y} (a : X.arr φ x y) :
    ((P.single 0).map a).comp (i.singles x) =
    (i.singles y).comp (((M.single 0).map a).tensor ((U.single 0).map a)) := by
  apply tensor_ext; intro m n
  rw [comp_m,comp_m,tensor_m]; exact i.nat a m n

variable (j : Cross N U Q) (f : M ⟶ N) (g : P ⟶ Q)
  (h : ∀ ⦃A⦄ (x : X.pt A) m u, g.app x (i.op x (m ⊗ₜ u)) = j.op x (f.app x m ⊗ₜ u))

include h in
lemma sq_single {A} (x : X.pt A) :
    ((g.single 0).app x).comp (i.singles x) =
    (j.singles x).comp (((f.single 0).app x).tensor (((U.single 0).obj x).id)) := by
  apply tensor_ext; intro m u
  rw [comp_m,comp_m,tensor_m]; exact h x m u

def sqCone {A} (x : X.pt A) :
    BComplex.Hom (((pair f).obj x).tensor ((U.single 0).obj x)) ((pair g).obj x) :=
  (coneMap (sq_single i j f g h x).symm).comp (tc _ _)


lemma sqCone_tmul {A} (x : X.pt A) (n m u) :
    (sqCone i j f g h x).m ((n,m) ⊗ₜ u) =
    (j.op x (n ⊗ₜ u), i.op x (m ⊗ₜ u)) := by
  exact congrArg (coneMap (sq_single i j f g h x).symm).m (tc_tmul _ _ _ _ _)

lemma sqCone_eqv {A} (x : X.pt A) : (sqCone i j f g h x).IsEqv := by
  refine Map.IsEqv.comp (isEqv_of_bijective ?_) (tc_eqv ..)
  exact (j.bij x).prodMap (i.bij x)

set_option backward.isDefEq.respectTransparency.types false in
lemma sqCone_nat {A B} {φ : A ⟶ B} {x y} (a : X.arr φ x y) :
    ((pair g).map a).comp (sqCone i j f g h x) =
      (sqCone i j f g h y).comp (((pair f).map a).tensor ((U.single 0).map a)) := by
  apply tensor_ext; rintro ⟨n,m⟩ u
  rw [comp_m,comp_m,tensor_m,sqCone_tmul]
  change _ = (sqCone i j f g h y).m ((N.map a n, M.map a m) ⊗ₜ U.map a u)
  rw [sqCone_tmul]
  exact Prod.ext (j.nat a n u) (i.nat a m u)

end Mesh.MD


namespace WPerf

variable {X : Space k} {F : Arrows X}
  {M N P Q U : MD F.mesh}
  {m : M.Bun} {n : N.Bun} {p : P.Bun} {q : Q.Bun} {b : U.Bun}

lemma tensor_module (i : M.Cross U P) :
    ((moduleObj m).tensor (moduleObj b)).Iso (moduleObj p) :=
  ⟨⟨i.singles,fun a => Rel.of (i.nat_single a)⟩,fun x => isEqv_of_bijective (i.bij x)⟩

lemma tensor_pair (i : M.Cross U P) (j : N.Cross U Q) (f : M ⟶ N) (g : P ⟶ Q)
    (h : ∀ ⦃A⦄ (x : X.obj A) m u, g.app x (i.op x (m ⊗ₜ u)) = j.op x (f.app x m ⊗ₜ u)) :
    ((pair f m n).tensor (moduleObj b)).Iso (pair g p q) :=
  ⟨⟨MD.sqCone i j f g h,fun a => Rel.of (MD.sqCone_nat i j f g h a)⟩,
    MD.sqCone_eqv i j f g h⟩

end WPerf
end OAI.NumberTheory.Langlands.AG
