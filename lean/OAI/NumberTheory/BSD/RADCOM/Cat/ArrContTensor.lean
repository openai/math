module
public import OAI.NumberTheory.BSD.RADCOM.Cat.ArrCont
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product

/-!
# Continuity of tensor on arrows
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open Filter OAI.NumberTheory.HeckeWeil.AR Set Topology

variable {C : Sheet} [C.Length] {X Y Z : C.Ob} {U V : C.Cut} {f g f' g' : C.Arr}


variable [C.Tensor] [C.Rectangle] [C.ProductLength]

namespace Arr

lemma dist_mul_right (p : f.Par f') (g : C.Arr) :
    dist (f*g) (f'*g) = dist f f' * len g := by
  have p' : (f*g).Par (f'*g) := by simp [p.src,p.tgt]
  rw [dist_eq p', dist_eq p, ← sub_mul_arr p, len_mul]

lemma dist_mul_left (f : C.Arr) (q : g.Par g') :
    dist (f*g) (f*g') = len f * dist g g' := by
  have q' : (f*g).Par (f*g') := by simp [q.src,q.tgt]
  rw [dist_eq q', dist_eq q, ← mul_sub_arr f q, len_mul]

lemma dist_mul_le (p : f.Par f') (q : g.Par g') :
    dist (f*g) (f'*g') ≤ dist f f' * len g + len f' * dist g g' := by
  rw [← dist_mul_right p, ← dist_mul_left _ q]
  exact dist_triangle ..

instance : ContinuousMul C.Arr where
  continuous_mul := by
    refine continuous_of_dist_bound
      (fun x y ↦ dist y.1 x.1 * len y.2 + len x.1 * dist y.2 x.2)
      (by fun_prop) (by simp) (fun x ↦ ?_)
    filter_upwards [(continuous_fst.tendsto x).eventually (eventually_par _),
      (continuous_snd.tendsto x).eventually (eventually_par _)] with _ p q using dist_mul_le p q

end Arr
end OAI.NumberTheory.BSD.RADCOM.Sheet
