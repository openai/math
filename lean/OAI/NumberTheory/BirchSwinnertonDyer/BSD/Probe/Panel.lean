module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Zoom.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Stone.UpClass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Digits
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.StarCapacity
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.RAb.StarExact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.CoeffMod.CoeffMod

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter

namespace BSD.Probe

open P3.Zoom RAb
variable (P : Probe.{0})

@[instance_reducible]
def diagStar : P.RAb ⥤ P.up.RAb where
  obj := P3.Zoom.Star
  map f := transferMap fun _ => f
  map_id _ := starMap_id ..
  map_comp _ _ := starMap_comp ..

instance : P.diagStar.Additive where
  map_add := starMap_add ..

variable {P}
variable {X Y : P.RAb}

lemma RAb.Part.same_image (f : X ⟶ Y) [Mono f] {A B : X.Part} :
    A.image f = B.image f ↔ A = B := by
  simp only [le_antisymm_iff,Part.image_le_image_iff]

lemma h_diagStar (A B : X.Part) :
    h (transfer fun _ => A) (transfer fun _ => B) = h A B := by
  rw [transfer,transfer,h_star,Up.scale_one]
  exact tendsto_const_nhds.limUnder_eq

lemma le_diagStar (A B : X.Part) :
    (transfer fun _ => A) ≤ transfer (fun _ => B) ↔ A ≤ B := by
  rw [← h_eq_zero,h_diagStar,h_eq_zero]

instance : P.diagStar.Faithful where
  map_injective {X Y f g} e := by
    rw [← sub_eq_zero,← Subobject.image_eq_bot_iff, ← le_bot_iff,← Subobject.part_le_iff,
      Subobject.part_image,Subobject.part_bot,← le_diagStar,transfer,transfer,
      Part.star_image,Part.star_top,Part.star_bot]
    change Part.image ⊤ (P.diagStar.map (f-g)) ≤ _
    rw [Functor.map_sub,e,sub_self]
    rw [Part.image_le_iff]; simp

instance : P.diagStar.ReflectsIsomorphisms where
  reflects f hf := by
    have : Mono f := P.diagStar.mono_of_mono_map inferInstance
    have : Epi f := P.diagStar.epi_of_epi_map inferInstance
    exact isIso_of_mono_of_epi f

instance : P.diagStar.PreservesMonomorphisms where
  preserves _ _ := mono_starMap (Eventually.of_forall fun _ => inferInstance)

end BSD.Probe

namespace BSD.Probe.Stone.Privacy
open P3 P3.Zoom RAb

variable {P : Probe.{0}} {B : P.Stone} (S q : B.Privacy) (m : ℕ)

abbrev panel := (S.group q (ZMod m) : P.RAb)

abbrev pInc : S.panel q m ⟶ q.W (ZMod m) := (S.group q (ZMod m)).arrow

def pBox (r : ℝ) : (S.panel q m).Part :=
  (S.mbox q m ⌊r⌋₊).preimage (S.pInc q m)

lemma pBox_image (r) : (S.pBox q m r).image (S.pInc q m) = S.mbox q m ⌊r⌋₊ := by
  rw [pBox,Part.image_preimage,inf_eq_right]
  exact box_le_group _

lemma pBox_mono : Monotone (S.pBox q m) :=
  fun _ _ h => Part.preimage_mono _ (mbox_mono _ _ _ (Nat.floor_mono h))

variable {m} {n : ℕ}

abbrev pCast (h : m ∣ n) : S.panel q n ⟶ S.panel q m :=
  S.groupMap q (CoeffMod.cast h).hom.toAddMonoidHom

abbrev ambientCast (h : m ∣ n) : q.W (ZMod n) ⟶ q.W (ZMod m) :=
  q.push (CoeffMod.cast h).hom.toAddMonoidHom

@[reassoc] lemma pCast_inc (h : m ∣ n) :
    S.pCast q h ≫ S.pInc q m = S.pInc q n ≫ q.ambientCast h :=
  groupMap_arrow ..

@[reassoc] lemma ambientCast_comp {k : ℕ} (h : m ∣ n) (u : k ∣ m) :
    q.ambientCast h ≫ q.ambientCast u = q.ambientCast (u.trans h) := by
  unfold ambientCast
  rw [← CoeffMod.cast_cast h u]
  exact (push_comp ..).symm

abbrev intoDiag (m : ℕ) :
    q.up.W (ZMod m) ⟶ P.diagStar.obj (q.W (ZMod m)) :=
  q.intoUp (ZMod m)

@[reassoc] lemma intoDiag_cast (h : m ∣ n) :
    q.intoDiag n ≫ P.diagStar.map (q.ambientCast h) =
      q.up.ambientCast h ≫ q.intoDiag m :=
  intoStar_push ..

section
variable (m) [NeZero m]

lemma mk_pStar :
    Subobject.mk (S.up.pInc q.up m ≫ q.intoDiag m) =
    Subobject.mk (P.diagStar.map (S.pInc q m)) := by
  apply Subobject.part_injective
  rw [Subobject.part_mk,Subobject.part_mk,Part.image_comp]
  change (S.up.group q.up (ZMod m)).part.image (q.intoUp (ZMod m)) = _
  rw [intoUp,group_image_intoStar]
  simp only [Subobject.part,Part.star_image,Part.star_top]; rfl

def pStar : S.up.panel q.up m ≅ P.diagStar.obj (S.panel q m) :=
  (Subobject.underlyingIso _).symm ≪≫ Subobject.isoOfEq _ _ (mk_pStar ..) ≪≫
    Subobject.underlyingIso _

@[reassoc] lemma pStar_inc :
    (S.pStar q m).hom ≫ P.diagStar.map (S.pInc q m) = S.up.pInc q.up m ≫ q.intoDiag m := by
  simp [pStar]

lemma pStar_image (r) :
    (S.up.pBox q.up m r).image (S.pStar q m).hom = Zoom.transfer fun _ => S.pBox q m r := by
  rw [← Part.same_image (P.diagStar.map (S.pInc q m))]
  rw [← Part.image_comp,pStar_inc,Part.image_comp,pBox_image]
  unfold diagStar transferMap Zoom.transfer
  dsimp only
  rw [← Part.star_image,pBox_image]
  exact box_image_intoStar _ _ _ _ finite_digits

variable {m}

@[reassoc] lemma pStar_cast [NeZero n] (h : m ∣ n) :
    (S.pStar q n).hom ≫ P.diagStar.map (S.pCast q h) =
      S.up.pCast q.up h ≫ (S.pStar q m).hom := by
  rw [← cancel_mono (P.diagStar.map (S.pInc q m)),Category.assoc,← Functor.map_comp,
    pCast_inc,Functor.map_comp,pStar_inc_assoc,intoDiag_cast,
    Category.assoc,pStar_inc,pCast_inc_assoc]

end

end BSD.Probe.Stone.Privacy

end OAI.NumberTheory.BirchSwinnertonDyer
