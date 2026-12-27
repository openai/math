module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Beach.Base
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Beach.Impl.Sequence
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Span.SpanExtend

/-!
# Redeeming raw sections on long stars

The principal slot here is the subdivision extension. Unlike
the Laurent slots, we don't identify it by raw data at a long
star. The canonical arrow **from** raw data still extends:
work at each fixed root and use the morphism universal property
(one only needs subdivision in the target).
-/


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable

open _root_.CategoryTheory CategoryTheory Limits SharedCat Stars
open Common P4 Raw Formal
open Push

namespace Beach.Impl

variable {C : Context} {S : Finset Nat.Primes}
variable (D : Sheet C) (M : FRep (GalS ℚ S))

def redeem : (restrict stage.valid).obj (coast D M).Y ≅ (home M).systemY D ⋙ guests C :=
  have := (home M).isIso_systemYTag_ba D
  (extend D M .b).iso ≪≫ (send.mapIso (asIso ((home M).systemYTag D).ba))

abbrev spread (a : Subtype (small C S)) : Sky C S := Stars.widen stage.valid a

lemma arrow_redeem (v : SPlace ℚ S) (a : Subtype (small C S)) :
    ((coast D M).arrow v).app (spread a) ≫ (redeem D M).hom.app a =
      (β D M v.val).app (spread a) ≫ (guests C).map (component (X D M (spread a)) v) := by
  let f := (rational_partitions S).systemQuotC .b D M v
  let y := ((home M).systemYTag D).ba
  have e : ((coast D M).arrow v).app (spread a) ≫ (extend D M .b).iso.hom.app a =
      Pro.const.map (f.app a) :=
    (NatTrans.congr_app ((localExt D M .b v.val).map_iso_hom stage.domain
      (extend D M .b) (send.map f)) a).trans (Category.id_comp _)
  let x := ((rational S).localSystemTag D M v.val).ba
  have h : f.app a ≫ y.app a = x.app a ≫
      (incl C).map (component (X D M (spread a)) v) :=
    (NatTrans.congr_app ((rational_partitions S).systemQuot_relates D M v).ba a).trans
      (congrArg (x.app a ≫ (incl C).map ·) (rational.systemQuot_app D M v a))
  change _ ≫ (extend D M .b).iso.hom.app a ≫ Pro.const.map (y.app a) = _
  erw [← Category.assoc, e, ← Pro.const.map_comp, h]
  exact Pro.const.map_comp _ _

variable (r : ℝ)

abbrev Tall (C : Context) (S : Finset Nat.Primes) (r : ℝ) := Fixed (hub C S).Valid r
abbrev Close (C : Context) (S : Finset Nat.Primes) (r : ℝ) := Fixed (small C S) r

abbrev wide {r} (a : Subtype (Tall C S r)) : Sky C S := ⟨a.val,a.property.1⟩
abbrev nearStar {r} (a : Subtype (Close C S r)) : Subtype (small C S) := ⟨a.val,a.property.1⟩
abbrev leFixed : Close C S r ≤ Tall C S r := Fixed.mono stage.valid r
abbrev lift {r} (a : Subtype (Close C S r)) : Subtype (Tall C S r) := Stars.widen (leFixed r) a

lemma path (D : Sheet C) (S : Finset Nat.Primes) (r : ℝ) :
    Paths D (.prin S) (Tall C S r) :=
  (Paths.fixed D (.prin S) r).weaken fun a h =>
    ⟨(up (.infinite ()) (C := C) (S := S) ⟨a,h.1⟩).valid,h.2⟩

abbrev purse := (path D S r).system M.ab
abbrev till := atRoot (coast D M).Y r

lemma purse_map {a b : Subtype (Close C S r)} (f : a ⟶ b) :
    (purse D M r).map (homOfLE f.le : lift a ⟶ lift b) =
      ((home M).systemY D).map (homOfLE f.le : nearStar a ⟶ nearStar b) :=
  ((home M).systemY_map_root rfl D (nearStar a) (nearStar b) (homOfLE f.le)
    (a.property.2.trans b.property.2.symm)).symm

def draft :
    (restrict (leFixed r)).obj (purse D M r ⋙ guests C) ⟶
      (restrict (leFixed r)).obj (till D M r) where
  app a := (redeem D M).inv.app (nearStar a)
  naturality a b f :=
    (congrArg (fun g => (guests C).map g ≫ (redeem D M).inv.app (nearStar b))
      (purse_map D M r f)).trans
        ((redeem D M).inv.naturality (homOfLE f.le : nearStar a ⟶ nearStar b))

lemma upRight : MorphismUP (till D M r) (leFixed r) :=
  (stage.span.fixed r).morphismUP ((extend D M .b).subdiv.restrict (fixed_le _ r))

def pay : purse D M r ⋙ guests C ⟶ till D M r :=
  (upRight D M r).lift (draft D M r)

lemma pay_short (a : Subtype (Close C S r)) :
    (pay D M r).app (lift a) = (redeem D M).inv.app (nearStar a) :=
  NatTrans.congr_app ((upRight D M r).map_lift (draft D M r)) a

def pour (v : SPlace ℚ S) : atRoot (actual D M v.val) r ⟶ purse D M r where
  app a := component (X D M (wide a)) v
  naturality a b f := by
    let f' : wide a ⟶ wide b := homOfLE f.le
    change (actual D M v.val).map f' ≫ _ = _
    rw [actual_same D M v.val f' (a.property.2.trans b.property.2.symm)]
    have h := (path D S r).ready a.property b.property f.le M.ab
    exact (component_map (D.shift D a.val b.val M.ab) (fun z hz => h z 0 ⟨hz,rfl⟩) v).symm

lemma iso_square {A : Type*} [Category* A] {W X Y Z : A}
    {a : W ⟶ X} {b : X ⟶ Y} {c : Y ⟶ Z} {d : W ⟶ Z} (i : Z ≅ Y)
    (h : d ≫ i.hom = a ≫ b) (k : c = i.inv) : a ≫ b ≫ c = d := by
  rw [k, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

lemma pay_comm (v : SPlace ℚ S) (a : Subtype (Tall C S r)) :
    (β D M v.val).app (wide a) ≫
      (guests C).map (component (X D M (wide a)) v) ≫ (pay D M r).app a =
        ((coast D M).arrow v).app (wide a) := by
  let R := (restrict (C := PIP C) (fixed_le (hub C S).Valid r))
  suffices R.map (β D M v.val) ≫
      Functor.whiskerRight (pour D M r v) (guests C) ≫ pay D M r =
        R.map ((coast D M).arrow v) from NatTrans.congr_app this a
  refine (upRight D M r _).injective (NatTrans.ext (funext fun t => ?_))
  change (β D M v.val).app (spread (nearStar t)) ≫
      (guests C).map (component (X D M (spread (nearStar t))) v) ≫ (pay D M r).app (lift t) =
        ((coast D M).arrow v).app (spread (nearStar t))
  exact iso_square ((redeem D M).app (nearStar t)) (arrow_redeem D M v (nearStar t)) (pay_short D M r t)

public theorem cash (a : Sky C S) :
    ∃ g : (guests C).obj ((X D M a).Y (Splaces ℚ S)) ⟶ (coast D M).Y.obj a,
      Epi g ∧ (small C S a.val → IsIso g) ∧
      ∀ v : SPlace ℚ S, (β D M v.val).app a ≫
        (guests C).map (component (X D M a) v) ≫ g =
          ((coast D M).arrow v).app a := by
  let r := a.val.root
  let t : Subtype (Tall C S r) := ⟨a.val,a.property,rfl⟩
  refine ⟨(pay D M r).app t, ?_, ?_, fun v => pay_comm D M r v t⟩
  · refine ⟨fun {Z} f g e => ?_⟩
    refine ((principal D M .b).map ((evaluation ..).obj (wide t))).hom_ext (fun v => ?_)
    change ((coast D M).arrow v).app (wide t) ≫ _ = ((coast D M).arrow v).app (wide t) ≫ _
    erw [← pay_comm D M r v t, Category.assoc, Category.assoc, e, Category.assoc, Category.assoc]
  · intro h
    let t₀ : Subtype (Close C S r) := ⟨a.val,h,rfl⟩
    change IsIso ((pay D M r).app (lift t₀))
    rw [pay_short]
    exact inferInstanceAs (IsIso ((redeem D M).inv.app (nearStar t₀)))

end Beach.Impl
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable
