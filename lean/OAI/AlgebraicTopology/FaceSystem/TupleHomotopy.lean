module

public import OAI.AlgebraicTopology.FaceSystem.TupleChains

namespace OAI

@[expose] public section

/-!
# Hereditary fill operators on tuples

Given two chain maps `complex`, suppose they agree in degree slot zero. Construct a homotopy, natural
with respect to couples of maps applied vertexwise when the vertex used to fill is natural on input
tuples.
-/
set_option autoImplicit false
noncomputable section
namespace AlgebraicTopology.FaceSystem.Tuple
open Function AugmentedComplex
universe u v w w' v'
variable {k : Type u} [CommRing k] {X : Type v} {Y : Type w} {X' : Type v'} {Y' : Type w'} {n : ℕ}
variable (f g : (complex k X).Hom (complex k Y)) (s : ∀ n, (Fin (n+1) → X) → Y)

namespace Fill

def homotopyOperator : ∀ n, (complex k X).M n →ₗ[k] (complex k Y).M (n+1)
 | 0 => 0
 | n+1 => linearExtend fun a => cone (s n a) (f.f (generator a) -g.f (generator a) -homotopyOperator n ((complex k X).d (generator a)))

lemma homotopy_generator (a : Fin (n+1) → X) : homotopyOperator f g s (n+1) (generator a) =
 cone (s n a) (f.f (generator a)-g.f (generator a)-homotopyOperator f g s n ((complex k X).d (generator a))) := by rw [homotopyOperator, linearExtend_apply]

variable (P : f.f (n := 0) = g.f)
include P
lemma homotopy_zero (x : (complex k X).M 0) : f.f x - g.f x = (complex k Y).d
    (homotopyOperator f g s 0 x) := by rw [P, sub_self, homotopyOperator, LinearMap.zero_apply, map_zero]
lemma homotopy_succ (x : (complex k X).M (n+1)) : f.f x-g.f x = (complex k Y).d
    (homotopyOperator f g s (n+1) x)+homotopyOperator f g s n ((complex k X).d x) := by
 induction n with
 | zero =>
   refine DFunLike.congr_fun (show f.f-g.f=(complex k Y).d ∘ₗ homotopyOperator f g s 1+(homotopyOperator f g s 0) ∘ₗ (complex k X).d from ?_) x
   apply ext_tupleMap; intro a; simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply, homotopy_generator]
   rw [boundary_cone_cycle, sub_add_cancel]; apply (Cycle.iff_d_eq_zero _).2
   rw [map_sub, map_sub, f.comm, g.comm, homotopy_zero f g s P, sub_self]
 | succ n ih =>
   refine DFunLike.congr_fun (show f.f-g.f=(complex k Y).d ∘ₗ homotopyOperator f g s (n+1+1)+(homotopyOperator f g s (n+1)) ∘ₗ (complex k X).d from ?_) x
   apply ext_tupleMap; intro a; simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply]
   rw [homotopy_generator, boundary_cone_cycle, sub_add_cancel]; apply (Cycle.iff_d_eq_zero _).2
   rw [map_sub, map_sub, f.comm, g.comm, ih, (complex k X).sq, map_zero, add_zero, sub_self]

def chainHomotopy : ChainHomotopy f g :=
    ⟨homotopyOperator f g s _, homotopy_zero f g s P, homotopy_succ f g s P⟩

omit P
variable (F G : (complex k X').Hom (complex k Y')) (t : ∀ n, (Fin (n+1) → X') → Y')
 (p : X → X') (q : Y → Y')

lemma homotopy_natural (W : ∀ n a, t n (p ∘ a) = q (s n a))
 (a : f.compose (push q) = (push p).compose F) (b : g.compose (push q) = (push p).compose G) (x : (complex k X).M n) :
   (push q).f (homotopyOperator f g s n x) = homotopyOperator F G t n ((push p).f x) := by
 induction n with
 | zero => rw [homotopyOperator, homotopyOperator, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
 | succ n ih =>
   refine DFunLike.congr_fun (show (push q).f ∘ₗ homotopyOperator f g s (n+1)=homotopyOperator F G t (n+1) ∘ₗ (push p).f from ?_) x
   apply ext_tupleMap; intro d
   rw [LinearMap.comp_apply, LinearMap.comp_apply, push_axis, homotopy_generator, homotopy_generator, W, push_cone]
   apply congrArg; rw [map_sub, map_sub, ih]
   refine congrArg₂ (· - ·) (congrArg₂ (·-·) ?_ ?_) ?_
   · refine (show (push q).f (f.f (generator d)) = F.f ((push p).f (generator d)) from congrArg (fun L => AugmentedComplex.Hom.f L (generator d)) a).trans (congrArg _ (push_axis ..))
   · refine (show (push q).f (g.f (generator d)) = G.f ((push p).f (generator d)) from congrArg (fun L => AugmentedComplex.Hom.f L (generator d)) b).trans (congrArg _ (push_axis ..))
   rw [← push_axis, (push p).comm]

end Fill
end AlgebraicTopology.FaceSystem.Tuple

end

end

end OAI
