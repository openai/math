module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Abelian
import OAI.NumberTheory.BirchSwinnertonDyer.Limits
import OAI.NumberTheory.BirchSwinnertonDyer.FMExact

/-!
## Binary Chinese remainders for quotient slots

Compatibility over the double slot is effective as soon as `q` acts
regularly on the `p` slot; no regularity on F is needed.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.SharedCat.QSlot

variable {C : Type*} [Category* C] [Abelian C]

open FM


lemma isPullback_of_same_kernel {K A B X Y : C} {t : A ⟶ B} {b : X ⟶ Y}
    {s : K ⟶ A} {i : K ⟶ X} {l : A ⟶ X} {r : B ⟶ Y}
    (ht : ExactPair s t) [Epi t] (hb : IsSES i b)
    (hk : s ≫ l = i) (h : t ≫ r = l ≫ b) :
    IsPullback t l r b := by
  refine (isPullback_iff ..).mpr ⟨h, ?_, ?_⟩
  · rintro x y ⟨hx,hy⟩
    obtain ⟨k,hk'⟩ := (exact_mk_iff ..).mp ht.exact (x-y) (by rw [map_sub,hx,sub_self])
    have h0 : k = 0 := by
      apply (mono_iff_injective i).mp hb.mono
      rw [_root_.map_zero,← hk,ap_comp,hk',map_sub,hy,sub_self]
    rw [h0,_root_.map_zero] at hk'
    exact sub_eq_zero.mp hk'.symm
  · intro x y e
    obtain ⟨z,rfl⟩ := surjective_ap t x
    obtain ⟨k,hk'⟩ := (exact_mk_iff ..).mp hb.exact (y - ap l z)
      (by rw [map_sub, ← ap_comp, ← h, ap_comp,e,sub_self])
    refine ⟨ap s k + z, ?_, ?_⟩
    · rw [map_add,← ap_comp,ht.zero]; simp
    · rw [map_add,← ap_comp,hk,hk',sub_add_cancel]

variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  (F : T ⥤ C)
open scoped Cut
set_option backward.isDefEq.respectTransparency false

@[reassoc]
lemma tail_shrink (p q : Cut T) :
    (tail F p q).asNat' ≫ shrink F (show p ≤ p+q from self_le_add_right _ _) =
      increase (QSlot F [p]) q := by
  ext x
  rw [← cancel_epi ((π F [p]).app (x-q)),NatTrans.comp_app]
  change (π F [p]).app _ ≫ (tail F p q).app _ _ _ ≫ _ = _ ≫ inc _ _ _
  rw [π_tailTo_assoc, π_res_app,NatTrans.naturality]

lemma res_cons_pi (ps : List (Cut T)) (q : Cut T) :
    res F ps (q::ps) (killed_of_subset _ (List.subset_cons_of_subset _ (by exact fun _ h => h))) =
      π (QSlot F ps) [q] := by
  rw [← cancel_epi (π F ps), π_res, π_cons]
  rw [π_cons,π_nil,Category.id_comp]
  rfl

/-- Chinese remainders as fiber product; only q on the p-slot need be regular. -/
lemma isPullback_shrink {p q : Cut T} (h : Reg (QSlot F [p]) q) :
    IsPullback
      (shrink F (show p ≤ p+q from self_le_add_right _ _))
      (shrink F (show q ≤ p+q from le_add_self))
      (res F [p] [q,p] (killed_of_subset _ (by simp)))
      (res F [q] [q,p] (killed_of_subset _ (by simp))) := by
  refine IsPullback.flip (isPullback_of_same_kernel (exact_tail_shrink F p q) ?_
    (tail_shrink F p q) ?_)
  · rw [res_cons_pi]; exact h.ses
  · rw [← cancel_epi (π F [p+q]),π_res_assoc,π_res,π_res_assoc,π_res]

/-- Binary Chinese remainders; only q on the p-slot need be invertible. -/
lemma isIso_shrink {p q : Cut T} (h : IsIso (increase (QSlot F [p]) q)) :
    IsIso (biprod.lift
      (shrink F (show p ≤ p+q from self_le_add_right _ _))
      (shrink F (show q ≤ p+q from le_add_self))) := by
  have reg : Reg (QSlot F [p]) q :=
    fun x => inferInstanceAs (Mono ((increase (QSlot F [p]) q).app x))
  have z : IsZero (QSlot F [q,p]) := by
    change IsZero (QSlot (QSlot F [p]) [q])
    apply (IsZero.iff_id_eq_zero _).mpr
    rw [← cancel_epi (π (QSlot F [p]) [q]), Category.comp_id, comp_zero]
    rw [← cancel_epi (increase (QSlot F [p]) q), (exact_π ..).zero, comp_zero]
  have hb := isPullback_shrink F reg
  refine ⟨hb.lift biprod.fst biprod.snd (z.eq_of_tgt ..), ?_, ?_⟩
  · apply hb.hom_ext <;> simp
  · apply biprod.hom_ext <;> simp

end BSD.SharedCat.QSlot

end OAI.NumberTheory.BirchSwinnertonDyer
