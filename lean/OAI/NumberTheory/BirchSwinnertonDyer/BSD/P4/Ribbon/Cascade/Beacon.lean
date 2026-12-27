module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Cascade.Reserve
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Ctrl.BandCosts
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Over

/-!
# Frame estimate in full generality

The two-place formula is cheap already before estimating sections.
This completes the funding and thus the proof of tameness. A strict
joint lifting property again follows, here from critical to general.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4.Ribbon.Cascade

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Studio Log

variable {C : Context} (L : Lite C)
variable {I : Type} {u : I → ℝ} {s : I → Set ℝ} {X : I → Ribbon}
  {b : I → Height} {c : I → Clip} {p q : I → Site}

lemma slot_small (mb : Safe u b) (mc : Clip.Small u c) :
    Stop.Small u (fun i => slot (b i) (c i)) :=
  ⟨mc.v,mb.sub (.single mc.v (mc.l.sub mc.k)),mb⟩

namespace Kit

variable (x : Kit C u s X)
include x

lemma band (mc : Clip.Small u c) {Y : I → Ribbon} (y : Kit C u s Y)
    (g : ∀ i, Reset (X i) (Y i) (p i)) {k l}
    (mk : Moderate u k) (ml : Moderate u l)
    (hk : ∀ i, ((res C (X i) (Y i)).localMap (c i).v).Allows (c i).k (k i))
    (hl : ∀ i, ((res C (X i) (Y i)).localMap (c i).v).Allows (c i).l (l i)) :
    Cheap C u s (fun i => ((res C (X i) (Y i)).localMap (c i).v).app (hk i) (hl i)) :=
  ⟨fun i => ((((g i).over (x.valid i) (y.valid i)).mono
      (C.inBlock_mono (Set.union_subset (x.axes i) (y.axes i)))).localMap _).app _ _,
    (x.toCtrl.band_reset y.toCtrl g mc.v).here.app mc.k mc.l mk ml hk hl⟩

variable (g : ∀ i, Gem C (X i))
include L g

lemma lift (mb : Safe u b) (mc : Clip.Small u c)
    (h : ∀ i, Aligned C (X i) (b i) (c i) .short) :
    Cheap C u s (fun i => (h i).lift) :=
  let m := slot_small mb mc
  (cheapEq (x.idB mc) _).comp ((x.lit L g).lift m.v m.a m.b _ _)

lemma recover (mb : Safe u b) (mc : Clip.Small u c)
    (h : ∀ i, Aligned C (X i) (b i) (c i) .long) :
    Cheap C u s (fun i => (h i).recover) :=
  let m := slot_small mb mc
  (cheapEq (x.idB mc) _).comp ((x.lit L g).retract m.v m.a m.b _ _ _)

omit L g

lemma stash : Moderate u (fun i => stash (X i)) :=
  (x.toCtrl.bank _).moderate

lemma slit (mb : Safe u b) (mq : Free u q) :
    Clip.Small u (fun i => slit (X i) (b i) (q i)) :=
  ⟨mq,(mb.eval q).neg,(mb.eval q).neg.add ((Moderate.const _ 2).mul x.stash)⟩


variable (R : ∀ i, Reserve C (X i) (b i) (p i))

include R

omit x in
lemma size (u : I → ℝ) : Light u p :=
  (ExpLin.const u 3).of_le' fun i => by
    simpa [Place.sizeR] using (Nat.cast_le (α:=ℝ)).mpr (R i).size

lemma reserve : Kit C u s (fun i => (R i).Y) :=
  ⟨x.toCtrl.patch (size R u) _,fun i => ((X i).live_patch ..).subset.trans (x.axes i)⟩

lemma tag : Safe u (fun i => (R i).H) :=
  .single (size R u).moderate x.stash

lemma send (mc : Clip.Small u c) (n : ∀ i, (c i).v ≠ p i) :
    Cheap C u s (fun i => (R i).send (n i)) :=
  x.band mc (x.reserve R) (fun i => (R i).reset) mc.k mc.l _ _

variable (mb : Safe u b)
include mb

lemma bed : Safe u (fun i => (R i).bed) :=
  mb.sub (x.tag R)

lemma top : Safe u (fun i => (R i).top) :=
  mb.add (x.tag R)

variable (mc : Clip.Small u c) (n : ∀ i, (c i).v ≠ p i)
include L mc

lemma fast (h : ∀ i, Aligned C (X i) (b i) (c i) .short) :
    Cheap C u s (fun i => (R i).fast (n i) (h i)) :=
  (x.send R mc n).comp ((x.reserve R).lift L (fun i => (R i).gem) (x.bed R mb) mc _)

lemma tail (h : ∀ i, Aligned C (X i) (b i) (c i) .long) :
    Cheap C u s (fun i => (R i).tail (n i) (h i)) :=
  (x.send R mc n).comp ((x.reserve R).recover L (fun i => (R i).gem) (x.bed R mb) mc _)

lemma ret (hc : ∀ i, (c i).Fits (b i)) :
    Cheap C u s (fun i => (R i).ret ≫ (c i).read (R i).high (hc i)) := by
  let f i := ((R i).back.localMap (c i).v)
  let t i := (R i).H (c i).v
  let d i : Clip := ⟨(c i).v,(c i).k + t i,(c i).l + t i⟩
  have m := (x.tag R).eval (fun i => (c i).v)
  have md : Clip.Small u d := ⟨mc.v,mc.k.add m,mc.l.add m⟩
  have hd i : (d i).Fits (R i).bed := by
    simp only [d,t,Clip.Fits,Reserve.bed,Finsupp.sub_apply, neg_sub', sub_neg_eq_add]
    exact add_le_add_left (hc i) _
  have e i z : (f i).Allows (z + t i) z :=
    ((R i).back_fee _).allows (by simp [t])
  refine ((((x.reserve R).lit L (fun i => (R i).gem)).read (x.bed R mb) md
    (fun i => (R i).bed_high) hd).comp
    ((x.reserve R).band md x (fun i => (R i).reset.symm) mc.k mc.l
      (fun i => e i _) (fun i => e i _))).congr ?_
  exact fun i => Wide.Hom.read_app' ..

omit R
variable (w : ∀ i, Both C (X i) (b i) (c i) (p i) (q i))


lemma left : Cheap C u s (fun i => (w i).left) :=
  let a i := (w i).P
  let g i := (a i).gem
  let y := x.reserve a
  let m := x.top a mb
  let z := x.slit mb (size (fun i => (w i).Q) u).moderate
  ((x.send a mc _).comp ((y.recover L g m mc _).comp ((y.lit L g).read m z _ _))).comp
    (y.lift L g (x.bed a mb) z _)

lemma right : Cheap C u s (fun i => (w i).right) :=
  ((x.idB mc).sub ((x.left L mb mc w).comp
    (x.ret L (fun i => (w i).P) mb mc _))).comp
    (x.tail L (fun i => (w i).Q) mb mc _ _)

end Kit

lemma both (hx : ∀ i, (X i).Valid C) (h : ∀ i, Aligned C (X i) (b i) (c i) .long) :
    ∃ p q : I → Site, ∀ i, Both C (X i) (b i) (c i) (p i) (q i) := by
  choose p q a d e f g using fun i => Place.two_spares (c i).v
  exact ⟨p,q,fun i => ⟨h i,⟨hx i,(h i).high,a i⟩,⟨hx i,(h i).high,d i⟩,
    (f i).symm,(g i).symm,(e i).symm⟩⟩


include L

theorem funded (hx : Ctrl C u X) : Running C u X where
  band mc := hx.good_B mc.small.v mc.small.k mc.small.l
  cross := by
    intro r c d mr mc t
    have x := Kit.ofCtrl hx
    have mb := mr.small.b
    have m := mr.small.clip
    have a i := Aligned.of_stop (t i).toEligible
    have e i := (t i).fits
    cases d
    · have R i : Reserve C (X i) (r i).b (r i).v.spare :=
        ⟨hx.valid i,(t i).high,Place.size_spare _⟩
      refine ⟨_,(x.fast L R mb m (fun _ => (Place.spare_ne _).symm) a).comp
        (x.ret L R mb mc.small e),fun i => ⟨_,?_, Category.assoc ..⟩⟩
      exact (Category.assoc ..).trans ((R i).fast_eq _ _)
    · obtain ⟨p,q,w⟩ := both hx.valid a
      exact ⟨_, ((x.left L mb m w).comp (x.ret L (fun i => (w i).P) mb mc.small e)).add
        ((x.right L mb m w).comp (x.ret L (fun i => (w i).Q) mb mc.small e)),
        fun i => ⟨_,(w i).id,by rw [Preadditive.add_comp, Category.assoc,Category.assoc]⟩⟩

theorem beacon (hx : Ctrl C u X) :
    Wide.Frame.Tame C.tame Place.sizeR u (fun i => (X i).frame C) :=
  Studio.frame_tame hx (fun _ => funded L)

namespace Kit
variable (x : Kit C u s X)
include x

theorem readyAll : Ready C u s X := ⟨x.toCtrl,x.axes,beacon L x.toCtrl⟩


/-- To produce a splitting it suffices to lift critical reserves. -/
theorem suffices_reserve (mb : Safe u b) (hb : ∀ i, High C (X i) (b i))
    {T : I → Raw C.R.A} {π : ∀ i, T i ⟶ E C (X i) (b i)}
    (h : ∀ {p : I → Site} (R : ∀ i, Reserve C (X i) (b i) (p i)),
      Via u s π (fun i => (R i).ret)) :
    Via u s π (fun _ => 𝟙 _) := by
  have m := (desk_small (Y:=run C X) x.toCtrl.floor.moderate mb).clip
  obtain ⟨p,q,w⟩ := both x.valid (fun i =>
    Aligned.of_stop (aisle_eligible (.infinite ()) (hb i)))
  exact ((((h (fun i => (w i).P)).pre (x.left L mb m w)).add
    ((h (fun i => (w i).Q)).pre (x.right L mb m w))).pre
      ((x.readyAll L).read mb m hb (fun _ => le_rfl))).congr (fun i => (w i).id)

end Kit

end BSD.P4.Ribbon.Cascade

end OAI.NumberTheory.BirchSwinnertonDyer
