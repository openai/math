module
public import OAI.NumberTheory.BSD.RADCOM.MRP.Record.Ride
import Mathlib.Algebra.BigOperators.Ring.Finset
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Transport
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Length

/-!
# Rectangle basis

Given decompositions by cuts at each site, get a direct sum by rectangles.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.HeckeWeil.AR Finset
open scoped Classical
variable {C : Sheet} {J : Type}


namespace Sheet
open Arr Ob

theorem exists_stack_im [Fintype J] [C.Reg] [C.Length] [C.Ranked]
    {A : C.Ob} {U : J → C.Cut}
    (h : univ.sup U = A.full) (hr : ∑ i, len (U i) = A.rk) :
    ∃ X : C.Stack J, X.total = A ∧ ∀ i, (X.inc i).im = U i := by
  let p i := A.sub (U i)
  let f i := A.incl (U i)
  have hf (i) : f i :ₒ p i ⟶ A := incl_on ..
  have hu (i) : U i ≤ A.full := (le_sup (f := U) (mem_univ i)).trans h.le
  have him (i) : (f i).im = U i := im_incl (hu i)
  have epi : ((stack p).desc A f).Epi := by
    simp_rw [Epi, (stack p).im_desc hf, him, h, Stack.tgt_desc]
  have iso := epi.iso_of_le (by
    rw [Stack.src_desc, Stack.tgt_desc, Stack.rk_total, ← hr]
    exact (Finset.sum_congr rfl (fun i _ => rk_sub (hu i))).le)
  refine ⟨Stack.ofInc p A f iso, rfl, fun i => ?_⟩
  rw [Stack.ofInc_inc _ _ _ iso hf, him]

namespace Weave.Good

variable [C.Tensor] [C.Rectangle] [Fintype J]
variable {V : C.Weave J} (hv : V.Good)
include hv
variable {B : Type} [Fintype B] [Nonempty B] {U : J → B → C.Cut}

private theorem rect_basis_span [DecidableEq J] (hs : ∀ i, univ.sup (U i) = (V.obj {i}).full) (s : Finset J) :
    (univ.sup fun b : J → B => V.rect (fun i => U i (b i)) s) = (V.obj s).full := by
  have h (i c) : U i c ≤ (V.obj {i}).full :=
    (le_sup (f := U i) (mem_univ c)).trans (hs i).le
  induction s using Finset.induction_on with
  | empty =>
    simp_rw [(hv.isRect _).empty, sup_const univ_nonempty]
  | @insert i s hi ih =>
    refine le_antisymm (Finset.sup_le fun _ _ => hv.rect_le_full ..) ?_
    have d := disjoint_singleton_left.mpr hi
    rw [← singleton_union, hv.isRect_full.mul d, ← ih, ← hs,
      Cut.finset_sup_mul, map_finset_sup]
    refine Finset.sup_le fun c _ => ?_
    rw [Cut.mul_finset_sup, map_finset_sup]
    refine Finset.sup_le fun b _ => ?_
    refine le_trans ?_ (le_sup (mem_univ (Function.update b i c)))
    rw [(hv.isRect _).mul d, hv.rect_singleton _ (h ..), Function.update_self]
    apply map_mono
    apply mul_le_mul' le_rfl
    refine (hv.rect_congr (fun _ _ => h ..) ?_).le
    intro j hj
    rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]

theorem rect_basis [C.Reg] [C.Length] [C.Ranked] [C.ProductLength]
    (hs : ∀ i, univ.sup (U i) = (V.obj {i}).full)
    (hr : ∀ i, ∑ c, len (U i c) = (V.obj {i}).rk) :
    ∃ X : C.Stack (J → B), X.total = V.obj univ ∧
      ∀ b, (X.inc b).im = V.rect (fun i => U i (b i)) univ := by
  apply exists_stack_im (hv.rect_basis_span hs univ)
  simp_rw [hv.rk_obj univ, ← hr]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro b _
  exact hv.len_rect fun i _ => (le_sup (f := U i) (mem_univ (b i))).trans (hs i).le

end Weave.Good
end Sheet
end OAI.NumberTheory.BSD.RADCOM
