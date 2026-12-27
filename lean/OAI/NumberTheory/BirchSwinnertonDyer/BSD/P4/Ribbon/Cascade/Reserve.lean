module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Cascade.Stoplight

/-!
# Two reserves

For a star of arbitrary widths use critical reserves: adjust all
widths to critical at a single cheap place. There is slack. From
sections in a reserve, even *below* the nominal height, we can return
to the original star. These sources jointly generate. Here is explicit
recovery (the two-place formula). We go to a place p (up), read the
obstruction to passing through q (down), lift it at p (down); after
subtracting, decode the remainder at q (down).

All this works from a single detecting band at r, disjoint from p,q.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4.Ribbon.Cascade

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Studio Log

variable {C : Context} {X : Ribbon} {b : Height} {c : Clip}

/-- A read for an aligned band, with duration ending in positive
(short) or negative (long) territory. -/
structure Aligned (C : Context) (X : Ribbon) (b : Height) (c : Clip) (d : Span) : Prop where
  high : High C X b
  top : c.k = -b c.v
  length : c.k ≤ c.l
  dest : match d with
    | .short => X.ceil C ≤ Wide.deg b - (c.l - c.k)
    | .long => Wide.deg b - (c.l - c.k) ≤ X.floor C

abbrev slot (b : Height) (c : Clip) : Stop :=
  ⟨c.v,b - Finsupp.single c.v (c.l - c.k),b⟩

namespace Aligned
variable {d : Span} (h : Aligned C X b c d)

include h


abbrev read := c.read h.high h.top.le

lemma clip : (slot b c).clip = c := by
  simp [Stop.clip,h.top]
  rw [← h.top]

lemma eligible : Eligible (X.wide C) (slot b c) d := by
  refine ⟨⟨sub_le_self _ (Finsupp.single_nonneg.mpr (sub_nonneg.mpr h.length)),
    fun {v} (n : v ≠ c.v) => by simp [n]⟩, h.high,?_⟩
  cases d <;> simpa only [slot,Wide.Data.High, Wide.Data.Low, Wide.deg_sub,
    Wide.deg_single,wide_floor,wide_ceil] using h.dest

omit h in
lemma of_stop {r : Stop} (e : Eligible (X.wide C) r d) :
    Aligned C X r.b r.clip d := by
  have eq : r.b - Finsupp.single r.v (r.clip.l-r.clip.k) = r.a := by
    ext v
    by_cases n : v = r.v
    · subst v; simp
    simp [n,e.bump.away n]
  refine ⟨e.high,rfl,neg_le_neg (e.bump.le _),?_⟩
  rw [← Wide.deg_single r.v (r.clip.l-r.clip.k), ← Wide.deg_sub, eq]
  cases d <;> exact e.start


abbrev cast := eqToHom (congrArg (B C X) h.clip.symm)

lemma square : h.read ≫ h.cast = (slot b c).read h.high := by
  have g {r s : Clip} (hr : r.Fits b) (hs : s.Fits b) (e : r = s) :
      r.read h.high hr ≫ eqToHom (congrArg (B C X) e) = s.read h.high hs := by
    subst s; simp
  exact g _ _ h.clip.symm

abbrev lift (w : Aligned C X b c .short) : B C X c ⟶ E C X b :=
  w.cast ≫ ((X.frame C).bump w.eligible.start w.eligible.bump).s
abbrev recover (w : Aligned C X b c .long) : B C X c ⟶ E C X b :=
  w.cast ≫ ((X.frame C).detect w.eligible.start w.high w.eligible.bump).retraction

omit h
lemma lift_read (w : Aligned C X b c .short) : w.lift ≫ w.read = 𝟙 _ := by
  rw [← cancel_mono w.cast,Category.assoc,w.square,lift,Category.assoc]
  rw [Wide.Splitting.s_p,Category.comp_id,Category.id_comp]

lemma read_recover (w : Aligned C X b c .long) : w.read ≫ w.recover = 𝟙 _ := by
  rw [recover,← Category.assoc,w.square]
  exact SplitMono.id _

end Aligned


abbrev stash (X : Ribbon) := X.bank ∅
abbrev tag (X : Ribbon) (p : Site) : Height := Finsupp.single p (stash X)

/-- Obstruction band at p to lowering. -/
abbrev slit (X : Ribbon) (b : Height) (p : Site) : Clip :=
  ⟨p,-b p,-b p + 2 * stash X⟩

structure Reserve (C : Context) (X : Ribbon) (b : Height) (p : Site) : Prop where
  valid : X.Valid C
  high : High C X b
  size : p.size ≤ 3

variable {p q : Site}

namespace Reserve
variable (R : Reserve C X b p)

abbrev Y (_ : Reserve C X b p) := X.patch p ∅
abbrev H (_ : Reserve C X b p) := tag X p
abbrev top := b + R.H
abbrev bed := b - R.H
abbrev dst := E C R.Y R.bed
abbrev out := res C X R.Y
abbrev back := res C R.Y X

lemma reset : X.Reset R.Y p := .patch ..
lemma gem : Gem C R.Y :=
  ⟨R.valid.patch ..,by simpa [Y] using X.critical_adjust p⟩
lemma H0 : 0 ≤ R.H := Finsupp.single_nonneg.mpr (X.bank_nonneg _)

lemma ceiling : R.Y.ceil C + 3 * stash X ≤ X.ceil C := X.ceil_patch_add ..
lemma floor : X.floor C + 3 * stash X ≤ R.Y.floor C := X.floor_add_patch ..
lemma deg_bed : Wide.deg R.bed = Wide.deg b - stash X := by simp [bed,H,tag]
lemma deg_top : Wide.deg R.top = Wide.deg b + stash X := by simp [top,H,tag]


lemma bed_le : R.bed ≤ b := sub_le_self _ R.H0

lemma bump : Wide.Bump p R.bed R.top :=
  ⟨R.bed_le.trans (le_add_of_nonneg_right R.H0),
    fun n => by simp [bed,top,H,tag,n]⟩

lemma slack : R.Y.ceil C ≤ Wide.deg R.bed - 2 * stash X := by
  rw [R.deg_bed,sub_sub]
  have e : X.ceil C ≤ Wide.deg b := R.high
  linarith only [e,R.ceiling]

lemma bed_high : High C R.Y R.bed :=
  R.slack.trans (sub_le_self _ (mul_nonneg (by norm_num) (X.bank_nonneg _)))

lemma top_high : High C R.Y R.top :=
  R.bed_high.mono R.bump.le

lemma out_fee : R.out.Fits (.shift R.H) :=
  (R.reset.fits R.valid R.gem.valid).mono ((Wide.Fee.shift_le_shift ..).mpr
    (Finsupp.single_le_single.mpr (X.resetFee_patch _ _ R.size)))

lemma back_fee : R.back.Fits (.shift R.H) :=
  (R.reset.symm.fits R.gem.valid R.valid).mono ((Wide.Fee.shift_le_shift ..).mpr
    (Finsupp.single_le_single.mpr (X.resetFee_from_patch _ _ R.size)))

abbrev push := R.out.onE R.high R.top_high (R.out_fee.allows (by simp [top]))
abbrev ret := R.back.onE R.bed_high R.high (R.back_fee.allows (by simp [bed]))


variable (n : c.v ≠ p)

abbrev send (n : c.v ≠ p) : B C X c ⟶ B C R.Y c :=
  (R.out.localMap c.v).app ((R.out_fee _).allows (by simp [H,tag,n]))
    ((R.out_fee _).allows (by simp [H,tag,n]))

abbrev recv (n : c.v ≠ p) : B C R.Y c ⟶ B C X c :=
  (R.back.localMap c.v).app ((R.back_fee _).allows (by simp [H,tag,n]))
    ((R.back_fee _).allows (by simp [H,tag,n]))

lemma cancel : R.send n ≫ R.recv n = 𝟙 _ := by
  have e : R.out ≫ R.back = 𝟙 _ :=
    (R.reset.link R.valid R.gem.valid).cancel (R.reset.symm.link R.gem.valid R.valid)
  rw [Wide.Band.Hom.app_app, Wide.Band.Hom.congr_app
      ((Wide.Hom.localMap_comp R.out R.back _).symm.trans (by rw [e,Wide.Hom.localMap_id])),
    Wide.Band.Hom.app_id _ le_rfl le_rfl]; simp

lemma plus (n : c.v ≠ p) (hc : c.Fits b) : c.Fits R.top := by
  simpa [top,H,tag,n,Clip.Fits]
lemma minus (hc : c.Fits b) : c.Fits R.bed :=
  hc.trans (neg_le_neg (R.bed_le _))

lemma read_send (hc : c.Fits b) :
    c.read R.high hc ≫ R.send n = R.push ≫ c.read R.top_high (R.plus n hc) :=
  Wide.Hom.read_app' ..

lemma read_ret (hc : c.Fits b) :
    R.ret ≫ c.read R.high hc = c.read R.bed_high (R.minus hc) ≫ R.recv n :=
  (Wide.Hom.read_app' ..).symm


include n in
lemma bed_aligned {d} (t : Aligned C X b c d) : Aligned C R.Y R.bed c d := by
  refine ⟨R.bed_high, by simp [bed,H,tag,n,t.top], t.length, ?_⟩
  rw [R.deg_bed]
  have z := t.dest
  have : 0 ≤ stash X := X.bank_nonneg _
  cases d <;> dsimp only at z ⊢
  · linarith only [this,z,R.ceiling]
  · linarith only [this,z,R.floor]

include n in
lemma top_aligned (t : Aligned C X b c .long) : Aligned C R.Y R.top c .long := by
  refine ⟨R.top_high, by simp [top,H,tag,n,t.top], t.length, ?_⟩
  rw [R.deg_top]
  have z := t.dest
  have : 0 ≤ stash X := X.bank_nonneg _
  dsimp only at z ⊢
  linarith only [this,z,R.floor]

/-- Short read solution. -/
abbrev fast (n : c.v ≠ p) (s : Aligned C X b c .short) :=
  R.send n ≫ (R.bed_aligned n s).lift

lemma fast_eq (s : Aligned C X b c .short) :
    R.fast n s ≫ R.ret ≫ s.read = 𝟙 _ := by
  rw [R.read_ret n, fast, Category.assoc, ← Category.assoc _ (c.read ..),
    (R.bed_aligned n s).lift_read, Category.id_comp, R.cancel]


variable (t : Aligned C X b c .long)

abbrev tail (n : c.v ≠ p) (t : Aligned C X b c .long) :=
  R.send n ≫ (R.bed_aligned n t).recover

abbrev cut := (slit X b p).read R.high le_rfl

lemma lower {M} (y : M ⟶ E C X b) (zero : y ≫ R.cut = 0) :
    ∃ z, z ≫ (R.Y.wide C).inc R.bed_high R.bump.le = y ≫ R.push := by
  refine ((R.Y.wide C).exact.bump R.bed_high R.bump).kernel _ ?_
  have e : (R.out.localMap p).Allows (-b p + 2 * stash X) (-R.bed p) :=
    (R.out_fee p).allows (by simp [bed,H,tag]; linarith)
  rw [Category.assoc, ← R.out.read_app _ _ _ _ e, ← Category.assoc,
    zero, Limits.zero_comp]

lemma tail_eq {M} (y : M ⟶ E C X b) (zero : y ≫ R.cut = 0) :
    (y ≫ t.read) ≫ R.tail n t ≫ R.ret = y := by
  obtain ⟨z,e⟩ := R.lower y zero
  have a : z ≫ (R.bed_aligned n t).read = (y ≫ t.read) ≫ R.send n := by
    rw [Category.assoc,R.read_send, ← Category.assoc,← e,Category.assoc,Wide.Data.inc_read]
  rw [tail,Category.assoc (R.send n),← Category.assoc,← a,Category.assoc,
    ← Category.assoc _ _ R.ret,(R.bed_aligned n t).read_recover, Category.id_comp]
  suffices z ≫ R.ret ≫ t.read = y ≫ t.read by
    simpa only [Category.assoc,t.read_recover,Category.comp_id] using this =≫ t.recover
  rw [R.read_ret n,← Category.assoc,a,Category.assoc,R.cancel,Category.comp_id]


lemma slit_fits (e : q ≠ p) : (slit X b q).Fits R.top :=
  R.plus (c:=slit X b q) e le_rfl

lemma room (e : q ≠ p) : Aligned C R.Y R.bed (slit X b q) .short :=
  ⟨R.bed_high, by simp [bed,H,tag,e],
    le_add_of_nonneg_right (mul_nonneg (by norm_num) (X.bank_nonneg _)),
    by simpa [slit] using R.slack⟩

end Reserve


structure Both (C : Context) (X : Ribbon) (b : Height) (c : Clip) (p q : Site) : Prop where
  t : Aligned C X b c .long
  P : Reserve C X b p
  Q : Reserve C X b q
  cp : c.v ≠ p
  cq : c.v ≠ q
  qp : q ≠ p

namespace Both

variable (w : Both C X b c p q)

/-- First pass. -/
abbrev probe :=
  w.P.send w.cp ≫
  (w.P.top_aligned w.cp w.t).recover ≫
  (slit X b q).read w.P.top_high (w.P.slit_fits w.qp)

lemma probe_eq :
    w.t.read ≫ w.probe = w.Q.cut ≫ w.P.send (c:=slit X b q) w.qp := by
  rw [probe,← Category.assoc,w.P.read_send,w.P.read_send,Category.assoc,← Category.assoc _ _ ((slit X b q).read ..),
    (w.P.top_aligned w.cp w.t).read_recover,Category.id_comp]

/-- Reserve contributions. -/
def left := w.probe ≫ (w.P.room w.qp).lift

def rest := 𝟙 _ - w.left ≫ w.P.ret ≫ w.t.read
def right := w.rest ≫ w.Q.tail w.cq w.t


lemma left_cut :
    w.t.read ≫ w.left ≫ w.P.ret ≫ w.Q.cut = w.Q.cut := by
  rw [w.P.read_ret (c:=slit X b q) w.qp,
    left, Category.assoc, ← Category.assoc, w.probe_eq,
    ← Category.assoc (w.P.room w.qp).lift, (w.P.room w.qp).lift_read,
    Category.id_comp, Category.assoc,w.P.cancel,Category.comp_id]

lemma id :
    w.t.read ≫ (w.left ≫ w.P.ret + w.right ≫ w.Q.ret) = 𝟙 _ := by
  have e := w.Q.tail_eq w.cq w.t (𝟙 _ - w.t.read ≫ w.left ≫ w.P.ret)
    (by simp only [Preadditive.sub_comp,Category.id_comp,Category.assoc,w.left_cut,sub_self])
  rw [right, rest]
  simp only [Preadditive.comp_add, Preadditive.comp_sub,Preadditive.sub_comp,
    Category.assoc,Category.id_comp] at e ⊢
  rw [e,add_sub_cancel]

end Both

end BSD.P4.Ribbon.Cascade

end OAI.NumberTheory.BirchSwinnertonDyer
