module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Weave.Rect
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.ProductDefs
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Exact

/-!
# Lengths in Weaves

Monicity / epicity for a Hom follow from checking on
singletons (assuming corresponding exactness).
Object ranks, rectangle lengths and Hom lengths multiply
over slots.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Weave

open scoped Classical
open OAI.NumberTheory.HeckeWeil.AR

variable {C : Sheet} [C.Tensor] {ι : Type*} {S T : C.Weave ι}
variable {F : Finset ι → C.Arr} {G : Finset ι → C.Cut} {s : Finset ι}

theorem Hom.mono [C.Biexact] (h : S.Hom T F) (hs : S.Good) (ht : T.Good)
    (hm : ∀ i ∈ s, (F {i}).Mono) : (F s).Mono := by
  have := h.typed
  apply h.induct hs (fun _ x => x.Mono) hm
  · wt
  intro a b d _ _ ha hb
  wt

theorem Hom.epi [C.RightExact] (h : S.Hom T F) (hs : S.Good) (ht : T.Good)
    (he : ∀ i ∈ s, (F {i}).Epi) : (F s).Epi := by
  have := h.typed
  apply h.induct hs (fun _ x => x.Epi) he
  · wt
  intro a b d _ _ ha hb
  wt

theorem Good.zip_mono [C.Biexact] (hs : S.Good) (ht : T.Good) {f : ι → C.Arr}
    (hf : ∀ i ∈ s, f i :ₒ S.obj {i} ⟶ T.obj {i})
    (hm : ∀ i ∈ s, (f i).Mono) : (S.zip T f s).Mono :=
  (hs.hom_zip ht f).mono hs ht fun i hi => by
    rw [hs.zip_singleton ht f (hf i hi)]
    exact hm i hi

variable [C.Rectangle] [C.Length] [C.ProductLength]

theorem IsRect.len_prod (h : S.IsRect G) (hs : S.Good) (s) :
    len (G s) = ∏ i ∈ s, len (G {i}) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [h.empty, Finset.prod_empty, Ob.len_full, ← hs.unit_on.tgt,
      ← hs.unit_iso.rk_eq, hs.unit_on.src, Ob.rk_one]
  | @insert i s hi ih =>
    have d : Disjoint ({i} : Finset ι) s := by simpa
    have := h.le
    rw [Finset.prod_insert hi, ← Finset.singleton_union, h.mul d,
      (hs.mul_iso d).mono.len_map (by wt), Cut.len_mul (h.le _) (h.le _), ih]

theorem Good.rk_obj (hs : S.Good) (s) :
    (S.obj s).rk = ∏ i ∈ s, (S.obj {i}).rk := by
  simp_rw [← Ob.len_full]
  exact hs.isRect_full.len_prod hs s

theorem Hom.len_prod (h : S.Hom T F) (hs : S.Good) (ht : T.Good) (s) :
    len (F s) = ∏ i ∈ s, len (F {i}) := by
  simpa only [← Arr.len_im, Arr.im, h.src] using
    (h.map_isRect hs ht hs.isRect_full).len_prod ht s

theorem Good.len_zip (hs : S.Good) (ht : T.Good) {f : ι → C.Arr}
    (hf : ∀ i ∈ s, f i :ₒ S.obj {i} ⟶ T.obj {i}) :
    len (S.zip T f s) = ∏ i ∈ s, len (f i) := by
  rw [(hs.hom_zip ht f).len_prod hs ht]
  exact Finset.prod_congr rfl fun i hi => congrArg len (hs.zip_singleton ht f (hf i hi))

theorem Good.len_rect (hs : S.Good) {g : ι → C.Cut}
    (hg : ∀ i ∈ s, g i ≤ (S.obj {i}).full) :
    len (S.rect g s) = ∏ i ∈ s, len (g i) := by
  rw [(hs.isRect g).len_prod hs]
  exact Finset.prod_congr rfl fun i hi => congrArg len (hs.rect_singleton g (hg i hi))

end OAI.NumberTheory.BSD.RADCOM.Sheet.Weave
