module

public import OAI.AlgebraicTopology.SingularChains.Cone
public import Mathlib.Tactic.Abel

namespace OAI

@[expose] public section
/-!
# Faces in universal chains
We will use acyclic carriers on simplices and prisms. Signed and natural.
-/
namespace AlgebraicTopology.SingularChains
open Function Set Topology
open Chains
noncomputable section
universe u
variable (R : Type*) [CommRing R] {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
lemma pushforward_comp (f : C(X, Y)) (g : C(Y, Z)) (n x) : pushforward R g n
    (pushforward R f n x) = pushforward R (g.comp f) n x :=
    (DFunLike.congr_fun (congrFun (congrArg ChainMap.f (inducedMap_comp R f g)) n) x).symm
lemma pushforward_id (n) (x : Chains R X n) : pushforward R (ContinuousMap.id X) n x = x :=
    DFunLike.congr_fun (congrFun (congrArg ChainMap.f (inducedMap_id R X)) n) x
lemma augmentation_step (f : C(X, Y)) (x) : Chains.augmentation R
    (pushforward R f 0 x) = Chains.augmentation R x :=
    DFunLike.congr_fun (show (Chains.augmentation R).comp (pushforward R f 0) = Chains.augmentation R from ext (fun f => by simp)) x
structure UniversalFaces where
  X : ℕ → Type u
  [tp : ∀ n, TopologicalSpace (X n)]
  j {n} : Fin (n+2) → C(X n, X (n+1))
  face_comp_face {n : ℕ} (a b : Fin (n+2)) (h : a ≤ b) : (j a.castSucc).comp (j b) = (j b.succ).comp (j a)
attribute [instance] UniversalFaces.tp
namespace UniversalFaces
variable (A : UniversalFaces) {m n : ℕ}
abbrev modelChains (n m) := Chains R (A.X n) m
def alternatingPushforward (n m : ℕ) : A.modelChains R n m →ₗ[R] A.modelChains R (n+1) m :=
    ∑ i, (-1:R)^i.val • pushforward R (A.j i) m
lemma alternatingPushforward_apply (x : A.modelChains R n m) :
    A.alternatingPushforward R n m x =∑ i, (-1 : R)^i.val • pushforward R
    (A.j i) m x := by simp [alternatingPushforward]
lemma alternatingPushforward_sq (x : A.modelChains R n m) : A.alternatingPushforward R (n+1) m
    (A.alternatingPushforward R n m x) = 0 := by
 rw [alternatingPushforward_apply, alternatingPushforward_apply]; simp_rw [map_sum, map_smul, pushforward_comp]; refine Cancel.alternating_sum_eq_zero R (fun i j => _) (fun i j h =>?_); rw [A.face_comp_face i j h]
lemma augmentation_eq_zero (x : A.modelChains R 0 0) : Chains.augmentation R
    (A.alternatingPushforward R 0 0 x) = 0 := by simp [alternatingPushforward_apply, augmentation_step, Fin.sum_univ_two]
lemma boundary_commutes (x : A.modelChains R n (m+1)) : boundary R m
    (A.alternatingPushforward R n (m+1) x) = A.alternatingPushforward R n m
    (boundary R m x) := by simp [alternatingPushforward_apply, map_sum, commutes_boundary]

structure ContractionData where
  c (n : ℕ) : A.X n
  h (n : ℕ) : ContractionTo (c n)
structure Chain where
  x (n : ℕ) : A.modelChains R n n
  boundary_eq_alternatingPushforward (n : ℕ) : boundary R n (x (n+1)) = A.alternatingPushforward R n n (x n)
variable {R A}
namespace ContractionData
variable (H : A.ContractionData)
-- acyclic filling recursion
variable (x : A.modelChains R 0 0)
def extendedChains : ∀ n, A.modelChains R n n
| 0 => x
| i+1 => cone R (H.h (i+1)) i (A.alternatingPushforward R i i (extendedChains i))
def extension : A.Chain R where
 x := H.extendedChains x
 boundary_eq_alternatingPushforward i := by
   induction i with
   | zero => simp only [extendedChains, boundary_cone_zero, augmentation_eq_zero, zero_smul, sub_zero]
   | succ i ih => rw [extendedChains, boundary_cone_succ, boundary_commutes, ih, alternatingPushforward_sq, map_zero, sub_zero]

variable (p q : A.Chain R)
def homotopyChains : ∀ n, A.modelChains R n (n+1)
| 0 => cone R (H.h 0) 0 (p.x 0-q.x 0)
| i+1 => cone R (H.h (i+1)) (i+1) (p.x (i+1)-q.x (i+1)- A.alternatingPushforward R i (i+1) (homotopyChains i))
lemma homotopy_boundary_zero
    (e : Chains.augmentation R (p.x 0) = Chains.augmentation R (q.x 0)) : boundary R 0
    (H.homotopyChains p q 0) = p.x 0-q.x 0 := by rw [homotopyChains, boundary_cone_zero, map_sub, e, sub_self, zero_smul, sub_zero]
lemma homotopy_boundary_succ (e : Chains.augmentation R (p.x 0) = Chains.augmentation R (q.x 0))
    (n) : boundary R (n+1) (H.homotopyChains p q (n+1)) = p.x (n+1)-q.x
    (n+1)-A.alternatingPushforward R n (n+1) (H.homotopyChains p q n) := by
 suffices h : boundary R n (p.x (n+1)-q.x (n+1)- A.alternatingPushforward R n (n+1) (H.homotopyChains p q n)) = 0 by rw [homotopyChains, boundary_cone_succ, h, map_zero, sub_zero]
 induction n with
 | zero => rw [map_sub, map_sub, p.boundary_eq_alternatingPushforward, q.boundary_eq_alternatingPushforward, boundary_commutes, H.homotopy_boundary_zero p q e, map_sub, sub_self]
 | succ n ih =>
   rw [map_sub, map_sub, p.boundary_eq_alternatingPushforward, q.boundary_eq_alternatingPushforward, boundary_commutes, homotopyChains, boundary_cone_succ, ih, map_zero, sub_zero, map_sub, map_sub, alternatingPushforward_sq, sub_zero, sub_self]
end ContractionData
/-- interpretation of the carrier in maps of cycles. -/
structure Evaluation (A : UniversalFaces) (X Y : Type*) [TopologicalSpace X]
    [TopologicalSpace Y] where
  act {n : ℕ} (x : SingularSimplex X n) : C(A.X n, Y)
  step {n : ℕ} (x : SingularSimplex X (n+1)) (i : Fin (n+2)) : (act x).comp (A.j i) = act (x.comp (facet i))
namespace Evaluation
variable (U : Evaluation A X Y)
def evaluateChains (c : A.modelChains R n m) : Chains R X n →ₗ[R] Chains R Y m :=
    linearExtend fun t=> pushforward R (U.act t) m c
@[simp] lemma evaluate_generator (c : A.modelChains R n m) (t) : U.evaluateChains c (generator t) = pushforward R (U.act t) m c := by simp [evaluateChains]
lemma boundary_formula (t : SingularSimplex X (n+1)) (c : A.modelChains R n m) : pushforward R
    (U.act t) m (A.alternatingPushforward R n m c) = U.evaluateChains c
    (boundary R n (generator t)) := by simp [boundary_generator, alternatingPushforward_apply, map_sum, pushforward_comp, U.step]
variable (p q : A.Chain R)
def chainMap : ChainMap (singularComplex R X) (singularComplex R Y) :=
   ⟨fun n => U.evaluateChains (p.x n), fun n x => DFunLike.congr_fun (show (U.evaluateChains (p.x n)).comp (boundary R n) = (boundary R n).comp (U.evaluateChains (p.x (n+1))) from ext fun t => by rw [LinearMap.comp_apply, LinearMap.comp_apply, evaluate_generator,← commutes_boundary, p.boundary_eq_alternatingPushforward, U.boundary_formula]) x⟩
def chainHomotopy (H : A.ContractionData)
    (e : Chains.augmentation R (p.x 0) = Chains.augmentation R (q.x 0)) : ChainMap.Homotopy
    (U.chainMap p) (U.chainMap q) where
 h n := U.evaluateChains (H.homotopyChains p q n)
 zero x := DFunLike.congr_fun (show U.evaluateChains (p.x 0)-U.evaluateChains (q.x 0) = (boundary R 0).comp (U.evaluateChains (H.homotopyChains p q 0)) from ext fun t => by simp [← commutes_boundary, H.homotopy_boundary_zero p q e]) x
 suc n x := DFunLike.congr_fun (show U.evaluateChains (p.x (n+1))-U.evaluateChains (q.x (n+1)) = (boundary R (n+1)).comp (U.evaluateChains (H.homotopyChains p q (n+1))) + (U.evaluateChains (H.homotopyChains p q n)).comp (boundary R n) from ext fun t => by simp only [LinearMap.sub_apply, evaluate_generator, LinearMap.comp_apply, LinearMap.add_apply,← commutes_boundary, H.homotopy_boundary_succ p q e, map_sub, U.boundary_formula, sub_add_cancel]) x
end Evaluation
end UniversalFaces
end
end AlgebraicTopology.SingularChains

end

end OAI
