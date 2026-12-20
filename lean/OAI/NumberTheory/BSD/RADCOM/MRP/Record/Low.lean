module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Weave.Length
import Mathlib.Tactic.LinearCombination
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product

/-!
# Weave interval product

`rectLo`: low endpoint in the tensor product of a family of intervals
(the high endpoint is just a rectangle). Used with the paired weave
associated to a matched test.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.HeckeWeil.AR Finset
open scoped Classical
variable {C : Sheet} {J : Type}

namespace Sheet.Weave
open Arr Cut
variable {ι : Type*} [C.Tensor] [C.Rectangle]

def lowerOne (L H : ι → C.Cut) (i j : ι) : C.Cut :=
  if j = i then L j else H j

def rectLo (S : C.Weave ι) (L H : ι → C.Cut) (s : Finset ι) : C.Cut :=
  s.sup fun i => S.rect (lowerOne L H i) s

variable {S T : C.Weave ι} {L H : ι → C.Cut}

omit [C.Tensor] [C.Rectangle] in
theorem lowerOne_le (l : L ≤ H) (i) : lowerOne L H i ≤ H :=
  fun j => by unfold lowerOne; split; exact l j; exact le_rfl

namespace Good

theorem rect_vanish (hs : S.Good) {s i} (hi : i ∈ s) (h : L i = ⊥) :
    S.rect L s = ⊥ := by
  rw [← insert_erase hi, ← singleton_union,
      (hs.isRect L).mul (by simp), hs.rect_singleton _ (by rw [h]; exact bot_le), h]
  simp

@[wt] theorem rectLo_le_full (hs : S.Good) (L H) (s) :
    S.rectLo L H s ≤ (S.obj s).full :=
  Finset.sup_le fun _ _ => hs.rect_le_full ..

theorem rectLo_singleton (hs : S.Good) {i} (hi : L i ≤ (S.obj {i}).full) (H) :
    S.rectLo L H {i} = L i := by
  simp [rectLo, hs.rect_singleton (i := i) (lowerOne L H i) (by simpa [lowerOne] using hi), lowerOne]

variable (hs : S.Good) (l : L ≤ H) (h : ∀ i, H i ≤ (S.obj {i}).full)
include hs h

theorem rect_lowerOne (L) {i} {s : Finset ι} (hi : i ∉ s) :
    S.rect (lowerOne L H i) s = S.rect H s :=
  (hs.rect_congr (fun j _ => h j) fun j hj => by
    rw [lowerOne, ite_eq_right (ne_of_mem_of_not_mem hj hi)]).symm

theorem rectLo_union [DecidableEq ι] (L) {s t} (d : Disjoint s t) :
    S.rectLo L H (s ∪ t) = (S.mul s t).map
      (S.rectLo L H s * S.rect H t ⊔ S.rect H s * S.rectLo L H t) := by
  rw [rectLo, rectLo, rectLo, map_sup, sup_union, Cut.finset_sup_mul,
      Cut.mul_finset_sup, map_finset_sup, map_finset_sup]
  congr 1
  · refine sup_congr rfl fun i hi => ?_
    rw [(hs.isRect _).mul d, hs.rect_lowerOne h _ (disjoint_left.mp d hi)]
  · refine sup_congr rfl fun i hi => ?_
    rw [(hs.isRect _).mul d, hs.rect_lowerOne h _ (disjoint_left.mp d.symm hi)]

include l

theorem rectLo_le (s) : S.rectLo L H s ≤ S.rect H s :=
  Finset.sup_le fun _ _ => hs.rect_mono (fun j _ => lowerOne_le l _ j) (fun j _ => h j)

/-- Given local pieces spanning modulo low endpoints, their rectangle
spans modulo `rectLo`. -/
theorem rectLo_span {D : ι → C.Cut} (e : L ⊔ D = H) (s) :
    S.rectLo L H s ⊔ S.rect D s = S.rect H s := by
  have leh : D ≤ H := le_sup_right.trans e.le
  have up (s) : S.rectLo L H s ⊔ S.rect D s ≤ S.rect H s :=
    sup_le (hs.rectLo_le l h s)
      (hs.rect_mono (fun i _ => leh i) (fun i _ => h i))
  have one (i) : S.rectLo L H {i} ⊔ S.rect D {i} = S.rect H {i} := by
    rw [hs.rectLo_singleton ((l i).trans (h i)), hs.rect_singleton _ ((leh i).trans (h i)),
        hs.rect_singleton _ (h i)]
    exact congrFun e i
  induction s using Finset.induction_on with
  | empty =>
    rw [(hs.isRect D).empty, (hs.isRect H).empty]
    simp [rectLo]
  | @insert i s hi ih =>
    refine (up _).antisymm ?_
    have d : Disjoint ({i} : Finset _) s := by simpa
    rw [← singleton_union, hs.rectLo_union h _ d, (hs.isRect H).mul d,
        (hs.isRect D).mul d, ← map_sup]
    apply map_mono
    rw [← one, ← ih, sup_mul_cut, mul_sup_cut (S.rect D _)]
    refine sup_le (le_sup_left.trans le_sup_left) (sup_le ?_ le_sup_right)
    exact (mul_le_mul' le_sup_right le_rfl).trans (le_sup_right.trans le_sup_left)

variable [C.Length] [C.ProductLength] [C.PureRects]

omit hs l h in
private theorem len_pair {X Y : C.Ob} {A a B b : C.Cut}
    (hA : A ≤ X.full) (ha : a ≤ A) (hB : B ≤ Y.full) (hb : b ≤ B) :
    len (A * B) - len (a * B ⊔ A * b) = (len A - len a) * (len B - len b) := by
  have a' := ha.trans hA
  have b' := hb.trans hB
  have t := len_val (a * B) (A * b)
  rw [mul_inf_mul_cut a' hA hB b', inf_of_le_left ha, inf_of_le_right hb,
      Cut.len_mul a' b', Cut.len_mul a' hB, Cut.len_mul hA b'] at t
  rw [Cut.len_mul hA hB]
  linear_combination -t

theorem len_sub_rectLo (s) :
    len (S.rect H s) - len (S.rectLo L H s) = ∏ i ∈ s, (len (H i) - len (L i)) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [hs.len_rect (fun i _ => h i)]
    simp [rectLo]
  | @insert i s hi ih =>
    have d : Disjoint ({i} : Finset _) s := by simpa
    rw [prod_insert hi, ← singleton_union, hs.rectLo_union h _ d, (hs.isRect H).mul d,
        (hs.mul_iso d).mono.len_map (by wt), (hs.mul_iso d).mono.len_map (by wt),
        len_pair (hs.rect_le_full ..) (hs.rectLo_le l h _) (hs.rect_le_full ..)
          (hs.rectLo_le l h _), ih, hs.rect_singleton _ (h i),
        hs.rectLo_singleton ((l i).trans (h i))]

end Good

namespace Hom

variable {F : Finset ι → C.Arr} (f : S.Hom T F) (hs : S.Good) (ht : T.Good)
include f hs ht

theorem map_rect_each (h : ∀ i, H i ≤ (S.obj {i}).full) (s) :
    (F s).map (S.rect H s) = T.rect (fun i => (F {i}).map (H i)) s := by
  apply (f.map_isRect hs ht (hs.isRect H)).eq_rect ht
  intro i _
  rw [hs.rect_singleton _ (h i)]

theorem map_rectLo (l : L ≤ H) (h : ∀ i, H i ≤ (S.obj {i}).full) (s) :
    (F s).map (S.rectLo L H s) =
      T.rectLo (fun i => (F {i}).map (L i)) (fun i => (F {i}).map (H i)) s := by
  rw [rectLo, rectLo, map_finset_sup]
  refine sup_congr rfl fun i _ => ?_
  rw [f.map_rect_each hs ht (fun j => (lowerOne_le l i j).trans (h j))]
  congr 1
  funext j
  unfold lowerOne
  split <;> rfl

theorem im_eq_rect (s) : (F s).im = T.rect (fun i => (F {i}).im) s := by
  simp_rw [im, f.src]
  exact (f.map_isRect hs ht hs.isRect_full).eq_rect ht fun _ _ => rfl

variable [C.Length] [C.ProductLength] [C.PureRects] [C.Ranked]

theorem ker_eq_rectLo (s) :
    (F s).ker = S.rectLo (fun i => (F {i}).ker) (fun i => (S.obj {i}).full) s := by
  have := f.typed
  have l : (fun i => (F {i}).ker) ≤ fun i => (S.obj {i}).full := fun i => by wt
  symm
  apply eq_of_len_eq
  · rw [← Arr.map_eq_bot_iff (by wt), f.map_rectLo hs ht l (fun _ => le_rfl), rectLo]
    apply le_bot_iff.mp
    refine Finset.sup_le fun i hi => ?_
    rw [ht.rect_vanish hi (by simp [lowerOne])]
  · have e (a) : (S.obj a).rk - len (F a).ker = len (F a) := by
      rw [← f.src, ← len_add_ker, add_sub_cancel_right]
    rw [← sub_right_inj (a := (S.obj s).rk)]
    rw [e, ← Ob.len_full, ← hs.rect_full_of (fun _ _ => rfl),
        hs.len_sub_rectLo l (fun _ => le_rfl), f.len_prod hs ht s]
    exact prod_congr rfl fun i _ => e _

end Hom
end Sheet.Weave
end OAI.NumberTheory.BSD.RADCOM
