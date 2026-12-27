module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RawFolio
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.CRT

/-! Chinese remainder via Folio. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Folio.Sends

open SharedCat

variable {I T C : Type*} [Finite I]
  [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* C] [Abelian C] {X : Sh I T C}
  {p q r : Cut T} {ps : List (Cut T)} {J : T}

set_option backward.isDefEq.respectTransparency false in
lemma res_shrink (s : Sends X ⟨r::ps,J⟩ ⟨p::ps,J⟩) (h : p ≤ r) :
    s.res = (Γmap (QSlot.shrink (QSlot X ps) h)).app J := by
  apply s.res_of_nat
  rw [QSlot.π_cons,QSlot.π_cons]
  have w : QSlot.π (QSlot X ps) [r] ≫ QSlot.shrink _ h = QSlot.π _ [p] := QSlot.π_res ..
  rw [QSlot.π_cons,QSlot.π_nil,Category.id_comp,QSlot.π_cons,QSlot.π_nil,Category.id_comp] at w
  exact (Category.assoc ..).trans (congrArg _ w)

set_option backward.isDefEq.respectTransparency false in
private lemma lift_map {S : Type*} [Category* S] [Abelian S] (F : S ⥤ C)
    [F.Additive] {A B D : S} {f : A ⟶ B} {g : A ⟶ D}
    (h : IsIso (biprod.lift f g)) :
    IsIso (prod.lift (F.map f) (F.map g)) := by
  have e : prod.lift (F.map f) (F.map g) =
      F.map (biprod.lift f g ≫ (biprod.isoProd ..).hom) ≫ prodComparison F _ _ := by
    apply prod.hom_ext <;> simp only [prod.lift_fst,prod.lift_snd,Category.assoc,
      prodComparison_fst,prodComparison_snd,← F.map_comp] <;> congr 1 <;> simp
  rw [e]; infer_instance

open scoped Cut in
lemma split (s : Sends X ⟨r::ps,J⟩ ⟨p::ps,J⟩) (t : Sends X ⟨r::ps,J⟩ ⟨q::ps,J⟩)
    (h : p + q = r) (iso : ∀ d, IsIso (QSlot.inc (QSlot X (p::ps)) q d)) :
    IsIso (prod.lift s.res t.res) := by
  subst r
  rw [s.res_shrink (self_le_add_right _ _), t.res_shrink le_add_self]
  refine lift_map ((evaluation ..).obj J ⋙ sections I C)
    (QSlot.isIso_shrink (QSlot X ps) (p := p) (q := q) ?_)
  exact @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ iso

end BSD.P2.Folio.Sends

end OAI.NumberTheory.BirchSwinnertonDyer
