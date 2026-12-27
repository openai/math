module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.DecodeAccess
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Rotor

import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Bounds
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Flame

/-!
# Transmitting all tops

Basic laws for global sections and captions. Compare in cabins.
Includes the pole bound verification: sections at a prescribed pole
correspond exactly to the cap in the actual total -- whether or not
the pole is high.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.P3.Raw.Cabin
open P2 P4 SharedCat

variable {C : Context} {b : Cabin C} {a : Spokes} {D E : Sheet C}

namespace Room

lemma rectSec_eq (h : b.Room D) (M : FAb) : h.rectSec M = h.imageW M := by
  rw [rectSec,decoder_eq]; rfl

lemma rect_increaseImpl (h : b.Room D) (h' : b.Room E)
    (d : D ≤ E) (M) :
    (h.rectSec M).hom ≫ (Sheet.inc d).app _ =
      b.res M (b.cover_mono d) ≫ (h'.rectSec M).hom := by
  rw [rectSec_eq,rectSec_eq,h.imageW_increase M h' d]

lemma rect_coeffImpl (h : b.Room D) {M N : FAb} (f : M ⟶ N) :
    (h.rectSec M).hom ≫ D.W.map f.hom =
      (b.cover D).map (b.change f) ≫ (h.rectSec N).hom := by
  rw [rectSec_eq,rectSec_eq,imageW_coeff]

end Room

namespace Covers

variable (h : b.Covers D a) (M : FAb) {p q : Ceiling}

lemma tape_eq (v k l) : h.tape M v k l = h.imageB M v k l := by
  rw [tape,decoder_eq]; rfl

lemma tape_coeffImpl (v) {M N : FAb} (f : M ⟶ N) (k l) :
    (h.tape M v k l).hom ≫ ((D.coeff a f).localMap v).app
        ((D.coeff_fits a f v).refl k) ((D.coeff_fits a f v).refl l) =
      (b.slice D a v k l).map (b.change f) ≫ (h.tape N v k l).hom := by
  rw [tape_eq,tape_eq,imageB_coeff]

@[reassoc]
lemma send_eq (hq : (D.wide a M).High q) (l : p ≤ q) :
    h.send M p = b.res M (b.upper_mono _ _ l) ≫
      (h.imageE M hq).hom ≫ (D.wide a M).intoTotal hq := by
  rw [send,decoder_eq]
  exact (h.exists_transmit M p).choose_spec _ hq l

@[reassoc]
lemma imageE_total (hp : (D.wide a M).High p) :
    (h.imageE M hp).hom ≫ (D.wide a M).intoTotal hp = h.send M p := by
  rw [h.send_eq M hp le_rfl,res,Folio.restrict,Folio.Sends.res_self,Category.id_comp]

lemma mono_sendImpl (p) : Mono (h.send M p) := by
  obtain ⟨q,hq,l⟩ := (D.wide a M).exists_high_ge p
  rw [h.send_eq M hq l]
  have : Mono (b.res M (b.upper_mono D a l)) :=
    h.fits.mono M.obj _ (by simp)
  infer_instance

@[reassoc]
lemma res_sendImpl (e : p ≤ q) :
    b.res M (b.upper_mono D a e) ≫ h.send M q = h.send M p := by
  obtain ⟨r,hr,l⟩ := (D.wide a M).exists_high_ge q
  rw [h.send_eq M hr l, h.send_eq M hr (e.trans l),Folio.Sends.res_comp_assoc]

lemma send_coeffImpl {M N : FAb} (f : M ⟶ N) (p) :
    h.send M p ≫ (D.coeff a f).mapTotal =
      (b.upper D a p).map (b.change f) ≫ h.send N p := by
  obtain ⟨q,hq,l⟩ := (D.source a).exists_high_ge p
  have hm := (D.high_iff a M _).mpr hq
  have hn := (D.high_iff a N _).mpr hq
  rw [h.send_eq_assoc M hm l, h.send_eq N hn l,
    ← Wide.Hom.onE_intoTotal _ _ hn ((D.coeff_fits a f).refl q),
    imageE_coeff_assoc _ f hq,
    Folio.Sends.res_nat_assoc _ (Folio.sends (b.X N) (b.upper_mono D a l))]

lemma seedImpl :
    (h.room.rectSec M).hom ≫ D.trigger a M =
      b.res M (b.cover_le_page D a) ≫ h.sendPage M := by
  have ht : D.trigger a M = (D.ember a M).toTotal := by
    rw [Sheet.trigger, Sheet.seed_eq]; exact D.coal_arrow a M
  obtain ⟨q,hq,l⟩ := (D.source a).exists_high_ge 0
  have hm := (D.high_iff a M _).mpr hq
  have e := le_trans (b.cover_le_page D a) (le_trans (b.page_le_upper D a) (b.upper_mono D a l))
  have hs :
      (h.room.rectSec M).hom ≫ (D.ember a M).app hm ((D.ember_bound a M).mono l) =
        b.res M e ≫ (h.imageE M hm).hom := by
    rw [← cancel_mono (D.evalE a M q).hom,Category.assoc, D.ember_evalE _ _ hq l,
      Room.rectSec_eq,Room.imageW_lit_assoc,Category.assoc,imageE_eval,
      Sheet.spark_app (D.grants h.valid) hq l]
    exact (b.camera.res h.room.caption (h.shot.captionE hq) e _).symm
  rw [ht, ← Wide.Global.app_intoTotal _ hm ((D.ember_bound a M).mono l), ← Category.assoc,
    hs,Category.assoc,sendPage_def,h.send_eq M hm l,Folio.Sends.res_comp_assoc,
    Folio.Sends.res_comp_assoc]

/-! The intersection of two high poles is also transmitted. -/

end Covers

variable {p q : Ceiling}

/-- Uniform difference pole. -/
def span (l : p ≤ q) : Cut Pole :=
  ⟨Pole.uniform (q - p), by
    rw [← Pole.uniform_zero]
    exact Pole.uniform_le.mpr (sub_nonneg.mpr l)⟩

lemma top_add_span (b : Cabin C) (D : Sheet C) (a) {r} (l : p ≤ q) :
    b.top D a r + b.stamp a (span l) = b.top D a (r + (q-p)) := by
  change b.top D a _ + b.rise a (q-p) = _
  rw [top,top,map_add,add_assoc]

lemma top_add_span_self (b : Cabin C) (D : Sheet C) (a) (l : p ≤ q) :
    b.top D a p + b.stamp a (span l) = b.top D a q := by simp [top_add_span]

lemma span_apart {v w} {r} (ne : v ≠ w)
    (hp : Wide.Bump v p q) (hq : Wide.Bump w p r) :
    apart (span hp.le).val (span hq.le).val := by
  rw [Pole.apart_def]
  rintro (x|z)
  · simp only [span,Pole.uniform_inl,Finsupp.sub_apply,sub_eq_zero]
    obtain e|e := eq_or_ne x.base v
    · exact Or.inr (hq.away (e ▸ ne)).symm
    · exact Or.inl (hp.away e).symm
  · exact Or.inl (Pole.uniform_inr ..)

open Subobject in
private lemma image_pb {A : Type*} [Category* A] [Abelian A] {W X Y Z T : A}
    {t : W ⟶ X} {l : W ⟶ Y} {r : X ⟶ Z} {g : Y ⟶ Z}
    (pb : IsPullback t l r g) (m : Z ⟶ T) [Mono m] :
    imageSubobject (t ≫ r ≫ m) =
      imageSubobject (r ≫ m) ⊓ imageSubobject (g ≫ m) := by
  have e := push_pull_of_isPullback pb.flip ⊤
  rw [pull_top] at e
  simp only [← push_top,push_comp]
  rw [e,push_pull,push_inf,push_top r]

namespace Covers
variable (h : b.Covers D a) (M : FAb)

include h in
lemma stamp_cart {p q : Cut Pole} (sep : apart p.val q.val) :
    CartSq (Γ (b.Y M a)) (b.stamp a p) (b.stamp a q) :=
  ((h.fits.regular M.obj).crt (b.isSheaf M)
    ((b.frame M).cr _ sep)).1.map (sections ..)

lemma image_inter {r} (pq : p ≤ q) (pr : p ≤ r)
    (sep : apart (span pq).val (span pr).val) :
    imageSubobject (h.send M p) =
      imageSubobject (h.send M q) ⊓ imageSubobject (h.send M r) := by
  let s := q + (r-p)
  have qs : q ≤ s := le_add_of_nonneg_right (sub_nonneg.mpr pr)
  have rs : r ≤ s := by
    rw [show s = r + (q-p) by unfold s; abel]
    exact le_add_of_nonneg_right (sub_nonneg.mpr pq)
  have pb : IsPullback
      (b.res M (b.upper_mono D a pq)) (b.res M (b.upper_mono D a pr))
      (b.res M (b.upper_mono D a qs)) (b.res M (b.upper_mono D a rs)) := by
    unfold res Folio.restrict upper
    rw [Folio.Sends.res_of_deg,Folio.Sends.res_of_deg,Folio.Sends.res_of_deg,Folio.Sends.res_of_deg]
    exact (h.stamp_cart M sep).at' (b.top_add_span_self D a pq)
      (b.top_add_span_self D a pr) (b.top_add_span D a pr) _ _ _ _
  have := h.mono_sendImpl M s
  have e := image_pb pb (h.send M s)
  rw [h.res_sendImpl M qs,h.res_sendImpl M pq,h.res_sendImpl M rs] at e
  exact e

lemma image_high (hp : (D.wide a M).High p) :
    imageSubobject (h.send M p) = (D.wide a M).cap p := by
  rw [← h.imageE_total M hp,imageSubobject_iso_comp,Wide.cap_high _ hp]

lemma send_imageImpl (p) :
    imageSubobject (h.send M p) = (D.wide a M).cap p := by
  apply le_antisymm
  · apply le_iInf
    intro v
    obtain ⟨q,hq,l,e⟩ := (D.wide a M).raise_away p v
    rw [← h.res_sendImpl M l,← e]
    exact (imageSubobject_comp_le ..).trans ((h.image_high M hq).le.trans
      ((D.wide a M).cap_le q v))
  · obtain ⟨v,w,ne⟩ := exists_pair_ne (Place ℚ)
    obtain ⟨q,hq,qb⟩ := (D.wide a M).raise p v
    obtain ⟨r,hr,rb⟩ := (D.wide a M).raise p w
    rw [h.image_inter M qb.le rb.le (span_apart ne qb rb),
      h.image_high M hq,h.image_high M hr]
    exact le_inf ((D.wide a M).cap_mono qb.le) ((D.wide a M).cap_mono rb.le)

end Covers

/-! Shift comparison with clearance to arbitrary rectangular denominator. -/

variable {a' : Spokes}

/-- Wide denominator. -/
abbrev roomier (b : Cabin C) (a : Spokes) (J : b.T) : Folio b.T := ⟨b.spokes a,J⟩

abbrev Receives.roomier {M} (u : b.Receives M a a')
    {J} (l : b.top D a p ≤ J) :
    Folio.Sends (b.X M) (b.upper D a p) (b.roomier a' J) :=
  Folio.sends_res _ l u

namespace Covers

variable (h : b.Covers D a) (h' : b.Covers E a') (M : FAb)

lemma changeShot (d : D ≤ E) (s : a ≤ a') : h.shot.Change h'.shot := ⟨d,s⟩

include h h' in
lemma receivesImpl (s : a ≤ a') : b.Receives M a a' :=
  let k : b.Covers D a' := ⟨h.room,h'.face,h'.valid⟩
  b.camera.killed M.obj (h.changeShot k le_rfl s)

lemma clearedHigh (d : D ≤ E) (s : a ≤ a')
    (hp : (D.source a).High p) (hq : (E.source a').High q)
    (paid : (a.shiftFee a').pay p ≤ q) {J}
    (lj : b.top D a p ≤ J) (rj : b.top E a' q ≤ J) :
    ∃ f : b.val M (b.upper D a p) ⟶ b.val M (b.upper E a' q),
      h.send M p ≫ (D.shift E a a' M).mapTotal = f ≫ h'.send M q ∧
      f ≫ ((b.receives_refl M a').roomier rj).res =
        ((h.receivesImpl h' M s).roomier lj).res := by
  have la : (D.srcShift E a a').Allows p q := (h.changeShot h' d s).fits.allows paid
  let raw := (D.srcShift E a a').onE hp hq la
  let f := (h.recordE M hp).hom ≫ (C.R.eval.obj M.obj).map raw ≫
    (h'.recordE M hq).inv
  refine ⟨f, ?_, b.camera.step M.obj (h.changeShot h' d s) hp hq paid J lj rj _ _⟩
  have hp' := (D.high_iff a M _).mpr hp
  have hq' := (E.high_iff a' M _).mpr hq
  have hf :
      (h.imageE M hp').hom ≫ (D.shift E a a' M).onE hp' hq' (Sheet.shift_allows M la) =
        f ≫ (h'.imageE M hq').hom := by
    rw [← cancel_mono (E.evalE a' M q).hom, Category.assoc, Sheet.shift_evalE M hp hq la,
      imageE_eval_assoc,Category.assoc,imageE_eval]
    unfold f raw
    rw [Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  rw [← h.imageE_total_assoc M hp',← h'.imageE_total M hq',
      ← Wide.Hom.onE_intoTotal _ hp' hq' (Sheet.shift_allows M la),
      ← Category.assoc,hf,Category.assoc]

/-- Denominator clearance describes any shift. A move transmits sections f iff,
on clearance to a large rectangle, f becomes plain restriction. -/
lemma cleared_shift (d : D ≤ E) (s : a ≤ a')
    {J : b.T} (j : J.seam = 0) (lj : b.top D a p ≤ J) (rj : b.top E a' q ≤ J)
    (f : b.val M (b.upper D a p) ⟶ b.val M (b.upper E a' q)) :
    h.send M p ≫ (D.shift E a a' M).mapTotal = f ≫ h'.send M q ↔
      f ≫ ((b.receives_refl M a').roomier rj).res =
        ((h.receivesImpl h' M s).roomier lj).res := by
  obtain ⟨x,hx,px⟩ := (D.source a).exists_high_ge p
  obtain ⟨y,hy,l⟩ := (E.source a').exists_high_ge (q ⊔ (a.shiftFee a').pay x)
  obtain ⟨qy,paid⟩ := sup_le_iff.mp l
  obtain ⟨K₀,x₀,j₀,k₀⟩ := higher (d := b.top D a x) (e := J) (by simp [j])
  obtain ⟨K,r,kk,k⟩ := higher (d := b.top E a' y) (e := K₀) (by rw [← k₀,j,top_seam])
  obtain ⟨g,e,t⟩ := h.clearedHigh h' M d s hx hy paid (x₀.trans kk) r
  have ms := h'.mono_sendImpl M y
  have u : Folio.Sends (b.X M) (b.roomier a' J) (b.roomier a' K) :=
    Folio.sends_res _ (j₀.trans kk) (b.receives_refl M a')
  have um := h'.fits.mono M.obj u (k₀.trans k)
  have rm := h'.fits.mono M.obj ((b.receives_refl M a').roomier r)
    (by rw [top_seam,← k,← k₀,j])
  rw [← cancel_mono u.res,Category.assoc,Folio.Sends.res_comp,Folio.Sends.res_comp,
    ← h.res_sendImpl_assoc M px,← h'.res_sendImpl M qy,e,
    ← Category.assoc, ← Category.assoc f,cancel_mono,
    ← cancel_mono ((b.receives_refl M a').roomier r).res,
    Category.assoc,t,Category.assoc,Folio.Sends.res_comp,Folio.Sends.res_comp]
  exact eq_comm

@[reassoc]
lemma send_shiftImpl (d : D ≤ E) (s : a ≤ a')
    {p q} (l : b.top D a p ≤ b.top E a' q) :
    h.send M p ≫ (D.shift E a a' M).mapTotal =
      ((h.receivesImpl h' M s).upper l).res ≫ h'.send M q := by
  rw [h.cleared_shift h' M d s (top_seam ..) l le_rfl,Folio.Sends.res_comp]

end Covers
end BSD.P3.Raw.Cabin

end OAI.NumberTheory.BirchSwinnertonDyer
