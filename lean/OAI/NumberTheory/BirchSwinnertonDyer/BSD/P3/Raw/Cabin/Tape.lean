module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Transmission
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Notch

/-!
# Marked bands

Here we read the actual expansion in the marked slots. We move the
reading far enough up away-poles for high formulas and also epicity;
we can always reach such poles thanks to separation, even across root
changes.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.P3.Raw.Cabin
open P2 P4 SharedCat

variable {C : Context} {b : Cabin C} {D E : Sheet C}
  {a a' : Spokes} {v : Place ℚ} {k l k' l' : ℝ} {p q : Ceiling}

/-- Choice of a high broadcasting pole. -/
structure Loud (X : Wide (Place ℚ) (Curr C)) (v : Place ℚ) (k : ℝ) (p : Ceiling) : Prop where
  high : X.High p
  depth : k = -p v
  base : Finsupp.single v (-k) ≤ p

namespace Loud
open Wide
variable {X Y : Wide (Place ℚ) (Curr C)} (h : Loud X v k p)

lemma exists_epi (X : Wide (Place ℚ) (Curr C)) (v : Place ℚ) (k l : ℝ) :
    ∃ p, ∃ h : Loud X v k p, Epi (X.read v l h.high h.depth.le) :=
  let ⟨_,hb,h⟩ := X.anchor_high (Finsupp.single v (-k)) v (k ⊔ l)
  ⟨_,⟨h.mono (anchor.anti le_sup_left),anchor.depth ..,anchor.le hb (by simp)⟩,
    X.anchor_epi _ (h.mono (anchor.anti le_sup_right))⟩

include h in
lemma pay {f : X ⟶ Y} (w : (f.localMap v).Allows k k') :
    ∃ q, Loud Y v k' q ∧ f.Allows p q := by
  obtain ⟨t,fit⟩ := f.fits
  obtain ⟨b,hb,hy⟩ := Y.anchor_high (t.pay p ⊔ Finsupp.single v (-k')) v k'
  obtain ⟨big,base⟩ := sup_le_iff.mp hb
  refine ⟨_, ⟨hy,anchor.depth ..,anchor.le base (by simp)⟩, fun u => ?_⟩
  obtain rfl|ne := eq_or_ne u v
  · rwa [← h.depth,← anchor.depth]
  rw [anchor.away ne]
  exact fit.allows big u

abbrev extra : Cut P2.Pole := span h.base

lemma away : Away h.extra.val v :=
  away_uniform _ (by simp [h.depth])

abbrev more (b : Cabin C) (a : Spokes) := b.stamp a h.extra

/-- The high twist is the top of the slice plus an away-pole. -/
lemma more_eq (b : Cabin C) (D : Sheet C) (a) :
    b.top D a (Finsupp.single v (-k)) + h.more b a = b.top D a p :=
  top_add_span_self ..

end Loud

/-- The high band denominator. -/
abbrev channel (b : Cabin C) (D : Sheet C) (a : Spokes)
    (v : Place ℚ) (k l : ℝ) (p : Ceiling) :=
  b.marked D a p (mark v (l-k))

lemma Loud.le {X} (h : Loud (C := C) X v k p) (b : Cabin C) (D : Sheet C) (a l) :
    b.slice D a v k l ≤ b.channel D a v k l p :=
  Folio.le_of_subset ((b.top_le ..).mpr h.base) (fun _ => id)

namespace Covers

variable (h : b.Covers D a) (M : FAb) (x : Loud (D.wide a M) v k p)

include h in
lemma channel_iso (l) : IsIso (b.res M (x.le b D a l)) :=
  h.fits.notch_iso M (b.neutral_root M a (x.away.sep (l-k))) _ (x.more_eq b D a)

/-- Reading a high upper folio into a slice. -/
def tune (l) : b.val M (b.upper D a p) ⟶ b.val M (b.slice D a v k l) :=
  (h.imageE M x.high).hom ≫ (D.wide a M).read v l x.high x.depth.le ≫ (h.tape M v k l).inv

lemma tune_record (l) :
    h.tune M x l =
      (h.recordE M ((D.high_iff a M _).mp x.high)).hom ≫
        (C.R.eval.obj M.obj).map ((D.source a).read v l
          ((D.high_iff a M _).mp x.high) x.depth.le) ≫ (h.recordB M v k l).inv := by
  rw [tune,tape_eq,imageB,Iso.trans_inv,Iso.symm_inv,Sheet.read_evalB_assoc,imageE_eval_assoc]

@[reassoc]
lemma tune_channel (l) :
    h.tune M x l ≫ b.res M (x.le b D a l) =
      b.res M (b.upper_marked D a p (mark v (l-k))) := by
  rw [tune_record]
  exact b.camera.read M.obj h.shot ((D.high_iff a M _).mp x.high)
    v k l x.depth.le x.base (b.top D a p)
    le_rfl ((b.top_le ..).mpr x.base) _ _

@[reassoc]
lemma tune_tape (l) :
    h.tune M x l ≫ (h.tape M v k l).hom =
      (h.imageE M x.high).hom ≫ (D.wide a M).read v l x.high x.depth.le := by
  rw [tune,Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]

@[reassoc]
lemma res_tune (l) :
    b.res M (b.upper_mono D a x.base) ≫ h.tune M x l =
      b.res M (b.upper_slice D a v k l) := by
  have := h.channel_iso M x l
  rw [← cancel_mono (b.res M (x.le b D a l)),Category.assoc,tune_channel,
      Folio.Sends.res_comp,Folio.Sends.res_comp]

lemma readImpl (v : Place ℚ) (k : ℝ) :
    ∃ f : b.val M (b.upper D a (Finsupp.single v (-k))) ⟶ ((D.wide a M).band v).J k,
      f ≫ ((D.wide a M).band v).jetι k =
        h.send M _ ≫ (D.wide a M).expand v ∧
      ∀ l, f ≫ ((D.wide a M).band v).jetπ k l =
        b.res M (b.upper_slice D a v k l) ≫ (h.tape M v k l).hom := by
  obtain ⟨p,y,_⟩ := Loud.exists_epi (D.wide a M) v k k
  refine ⟨b.res M (b.upper_mono D a y.base) ≫ (h.imageE M y.high).hom ≫
    (D.wide a M).jetRead v y.high y.depth.le, ?_, fun l => ?_⟩
  · rw [Category.assoc,Category.assoc,← Wide.intoTotal_expand,
        ← h.send_eq_assoc M y.high y.base]
  · rw [Category.assoc,Category.assoc,Wide.jetRead_π,
      ← h.tune_tape M y l,h.res_tune_assoc]

end Covers

/-! Tune through a move. -/

variable {M : FAb}

lemma Receives.notch_sends (h : b.Receives M a a')
    {J K : b.T} (ep : J ≤ K) {p p' : Cut Pole}
    (hk : QSlot.Killed (b.Notch M a' p')
      (b.stamp a p + ⟨_,sub_nonneg.mpr ep⟩)) :
    Folio.Sends (b.X M) (b.notch a p J) (b.notch a' p' K) := by
  apply Folio.sends_of_killed _ ep
  intro q hq
  rcases List.mem_cons.mp hq with rfl|hq
  · exact hk
  exact ((h q hq).mono
    (show q.1 ≤ q.1 + _ from le_add_of_nonneg_right (sub_nonneg.mpr ep))).of_epi
      (G := QSlot (b.Y M a') [b.stamp a' p'])
      (QSlot.π (b.Y M a') [b.stamp a' p'])

lemma Reads.notch_sends (r : b.Reads M D E a a' v k l k' l')
    (h : b.Receives M a a') {J K : b.T}
    (e : b.top E a' (Finsupp.single v (-k')) - b.top D a (Finsupp.single v (-k)) ≤ K - J) :
    Folio.Sends (b.X M) (b.notch a (mark v (l-k)) J) (b.notch a' (mark v (l'-k')) K) :=
  h.notch_sends (sub_nonneg.mp ((sub_nonneg.mpr r.le).trans e))
    (r.killed.mono (show (_ : b.T) + _ ≤ _ + _ from add_le_add le_rfl e))

namespace Covers

variable (h : b.Covers D a) (h' : b.Covers E a') (M : FAb)

lemma tune_move (d : D ≤ E) (s : a ≤ a') (r : b.Reads M D E a a' v k l k' l')
    (x : Loud (D.wide a M) v k p) (y : Loud (E.wide a' M) v k' q)
    (f : b.val M (b.upper D a p) ⟶ b.val M (b.upper E a' q))
    (cf : h.send M p ≫ (D.shift E a a' M).mapTotal = f ≫ h'.send M q) :
    h.tune M x l ≫ (r.sends (h.receivesImpl h' M s)).res = f ≫ h'.tune M y l' := by
  let J : b.T := b.top E a' q + x.more b a
  let z := b.notch a' (mark v (l'-k')) J
  have send : Folio.Sends (b.X M) (b.channel D a v k l p) z := by
    apply r.notch_sends (h.receivesImpl h' M s)
    unfold J
    rw [← x.more_eq b D a, add_sub_add_right_eq_sub]
    exact sub_le_sub_right ((b.top_le ..).mpr y.base) _
  have j : J.seam = 0 := by
    simp [J,Loud.more,stamp]
  have lj : b.top D a p ≤ J := send.le
  have rj : b.top E a' q ≤ J := le_add_of_nonneg_right (x.more b a).property
  have widen : b.channel E a' v k' l' q ≤ z := b.notch_mono _ _ rj
  have mark : b.roomier a' J ≤ z := Folio.le_of_subset le_rfl fun _ => List.mem_cons_of_mem _
  have : IsIso (b.res M widen) :=
    h'.fits.notch_iso M
      (h'.fits.neutral_away M (s.1 a.root_mem) (q := x.extra) x.away (l'-k')) _ rfl
  have := h'.channel_iso M y l'
  have c := (h.cleared_shift h' M d s j lj rj f).mp cf =≫ (b.res M mark)
  rw [Category.assoc,Folio.Sends.res_comp,Folio.Sends.res_comp] at c
  rw [← cancel_mono (b.res M (y.le b E a' l') ≫ b.res M widen),
    Category.assoc f,tune_channel_assoc,Folio.Sends.res_comp,Folio.Sends.res_comp,c,
    Category.assoc,Folio.Sends.res_comp,
    ← (Folio.sends _ (x.le b D a l)).res_comp send,tune_channel_assoc,Folio.Sends.res_comp]

lemma tape_shiftImpl (v) (d : D ≤ E) (s : a ≤ a')
    {k l k' l' : ℝ} (r : b.Reads M D E a a' v k l k' l')
    (hk : ((D.shift E a a' M).localMap v).Allows k k')
    (hl : ((D.shift E a a' M).localMap v).Allows l l') :
    (h.tape M v k l).hom ≫ ((D.shift E a a' M).localMap v).app hk hl =
      (r.sends (h.receivesImpl h' M s)).res ≫ (h'.tape M v k' l').hom := by
  obtain ⟨p,x,epi⟩ := Loud.exists_epi (D.wide a M) v k l
  obtain ⟨q,y,w⟩ := x.pay hk
  let f := (h.imageE M x.high).hom ≫ (D.shift E a a' M).onE x.high y.high w ≫
    (h'.imageE M y.high).inv
  have cf : h.send M p ≫ (D.shift E a a' M).mapTotal = f ≫ h'.send M q := by
    unfold f
    rw [Category.assoc,Category.assoc,← h'.imageE_total M y.high,Iso.inv_hom_id_assoc,
      Wide.Hom.onE_intoTotal,imageE_total_assoc]
  have : Epi (h.tune M x l) := by unfold tune; infer_instance
  rw [← cancel_epi (h.tune M x l),tune_tape_assoc,
      Wide.Hom.read_app' _ x.high y.high w v x.depth.le y.depth.le hk hl,
      ← Category.assoc (h.tune ..), h.tune_move h' M d s r x y f cf,
      Category.assoc,tune_tape]
  unfold f
  rw [Category.assoc,Category.assoc,Iso.inv_hom_id_assoc]

lemma tape_trImpl (v) {k l k' l'} (hk : k' ≤ k) (hl : l' ≤ l) :
    (h.tape M v k l).hom ≫ ((D.wide a M).band v).tr hk hl =
      b.res M (b.slice_anti D a v hk hl) ≫ (h.tape M v k' l').hom := by
  have e : (D.shift D a a M).localMap v = 𝟙 _ := by
    rw [Sheet.shift_refl _ h.valid,Wide.Hom.localMap_id]
  rw [← Wide.Band.Hom.app_id, Wide.Band.Hom.congr_app e.symm]
  exact h.tape_shiftImpl h M v le_rfl le_rfl (b.reads_same M le_rfl rfl v hk hl) _ _

end Covers
end BSD.P3.Raw.Cabin

end OAI.NumberTheory.BirchSwinnertonDyer
