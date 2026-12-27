module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Cascade.Toss
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Sparse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Branch.Control
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.MapTame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Ctrl.BandCosts
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.DockBranch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Over
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Branch.Fits.Over

/-!
# Return estimates at bounded active arity

Costs and support control; identifying bands across activation, also
a cheap splitting on high sections. `Kit` for input estimates with
footprint; `Stamp` combines support and strict tameness.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4.Ribbon.Cascade

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Studio

variable {C : Context} {I J : Type} {u : I → ℝ} {s : I → Set ℝ}

section Family
variable {X Y Z : I → Ribbon} {i j : I → ℝ}

structure Kit (C : Context) (u : I → ℝ) (s : I → Set ℝ) (X : I → Ribbon)
    : Prop extends Ctrl C u X where
  axes : ∀ k, (X k).axes C ⊆ s k

namespace Kit
variable (x : Kit C u s X)
include x

lemma reindex (r : J → I) : Kit C (u ∘ r) (s ∘ r) (X ∘ r) :=
  ⟨x.toCtrl.comp r,fun _ => x.axes _⟩

lemma ready (kx : Sparse X) : Ready C u s X :=
  ⟨x.toCtrl,x.axes,kx.frame_tame x.toCtrl⟩

lemma keep (t : I → Set ℝ) (h : ∀ k, (X k).Passive) :
    Kit C u s (fun k => (X k).keep (t k)) :=
  ⟨x.toCtrl.keep_of t (fun k _ hz _ => h k _ ((X k).mem_leaves.mp hz).2),
    fun k => ((X k).live_keep _ _).trans (x.axes k)⟩


lemma smaller (p : ∀ k, AddOn C (Y k) (X k)) : Kit C u s Y :=
  (funext fun k => (p k).shape.choose_spec).symm ▸
    x.keep _ (fun k => (p k).tgt.passive)

lemma strays (d : ∀ k, Drop C (X k) (Y k) (j k)) : Kit C u s Y :=
  x.smaller (fun k => (d k).add)

lemma advanceCtrl (m : ∀ k, j k ∈ (X k).leaves) :
    Thin u (fun k => advance (X k) (j k)) :=
  let g := x.spoke m
  .single (.const ..) (g.core x.scale x.inv_scale g.mass)

lemma finalCtrl (m : ∀ k, j k ∈ (X k).leaves) :
    ExpLin u (fun k => final (X k) (j k)) :=
  let g := x.spoke m
  g.lock x.scale x.inv_scale (.const ..) g.mass

lemma coinCtrl (m : ∀ k, j k ∈ (X k).leaves) :
    Thin u (fun k => coin (X k) (j k)) :=
  (x.advanceCtrl m).add (.single (.const ..) (x.finalCtrl m))

omit x in
lemma ofCtrl (h : Ctrl C u X) : Kit C u (Stage C X) X :=
  ⟨h,fun _ => .rfl⟩


variable (d : ∀ k, Drop C (X k) (Y k) (j k))
include d

omit d in
lemma dips (j : I → ℝ) :
    ExpLin (fun k : I × ℝ => u k.1) (fun k => dip (X k.1) (j k.1) k.2) :=
  (x.widths.sub (x.scale.comp Prod.fst)).ite _ x.widths

lemma dipped : Kit C u s (fun k => lower (X k) (j k)) :=
  ⟨x.toCtrl.reset_of (.const ..) (x.dips _) (fun k => (d k).away),
    fun k => ((d k).axes).subset.trans (x.axes k)⟩

lemma billed :
    Branch.Ctrl u (fun k => bill (X k) (j k)) (fun k => lower (X k) (j k)) :=
  ⟨x.spoke (fun k => (d k).leaf),.const _ Place.three.size,
    x.inv_scale.congr fun k => by rw [(d k).gap]⟩
end Kit

lemma addon_sparse (kx : Sparse X) (p : ∀ k, AddOn C (Y k) (X k)) :
    Sparse Y :=
  kx.mono (fun k => (p k).restrict.leaves)

lemma drop_sparse (kx : Sparse X) (d : ∀ k, Drop C (X k) (Y k) (j k)) :
    Sparse Y :=
  addon_sparse kx (fun k => (d k).add)


structure Stamp (C : Context) (u : I → ℝ) (s : I → Set ℝ)
    {X Y : I → Ribbon}
    (f : ∀ k, (X k).wide C ⟶ (Y k).wide C) : Prop where
  over : ∀ k, (f k).Over (C.inBlock (s k))
  tame : Wide.MapTame C.tame Place.sizeR u f

variable {a b : I → Height}

namespace Stamp
variable {f : ∀ k, (X k).wide C ⟶ (Y k).wide C}

lemma comp (hf : Stamp C u s f) {g : ∀ k, (Y k).wide C ⟶ (Z k).wide C}
    (hg : Stamp C u s g) (x : Ready C u s X) (z : Ready C u s Z)
    {p q} (mp : Wide.Fee.Tame Place.sizeR u p) (mq : Wide.Fee.Tame Place.sizeR u q)
    (ff : ∀ k, (f k).Fits (p k)) (fg : ∀ k, (g k).Fits (q k)) :
    Stamp C u s (fun k => f k ≫ g k) :=
  ⟨fun k => (hf.over k).comp (hg.over k) (x.over k) (z.over k),
    hf.tame.comp hg.tame x.tame z.tame mp mq ff fg⟩

lemma onE (hf : Stamp C u s f) (ma : Safe u a) (mb : Safe u b)
    (ha : ∀ k, High C (X k) (a k)) (hb : ∀ k, High C (Y k) (b k))
    (h : ∀ k, (f k).Allows (a k) (b k)) :
    Cheap C u s (fun k => (f k).onE (ha k) (hb k) (h k)) :=
  ⟨fun k => (hf.over k).onE (ha k) (hb k) (h k),hf.tame.here.onE ma mb ha hb h⟩

lemma app (hf : Stamp C u s f)
    {v k l k' l'} (mv : Free u v)
    (mk : Moderate u k) (ml : Moderate u l)
    (mk' : Moderate u k') (ml' : Moderate u l')
    (hk : ∀ i, ((f i).localMap (v i)).Allows (k i) (k' i))
    (hl : ∀ i, ((f i).localMap (v i)).Allows (l i) (l' i)) :
    Cheap C u s (fun i => ((f i).localMap (v i)).app (hk i) (hl i)) :=
  ⟨fun i => ((hf.over i).localMap _).app (hk i) (hl i),
    (hf.tame.here.localMap mv).app mk ml mk' ml' hk hl⟩

variable (x : Ready C u s X) (y : Ready C u s Y)
include x y

lemma restrict (p : ∀ k, Restrict (X k) (Y k)) :
    Stamp C u s (fun k => res C (X k) (Y k)) :=
  ⟨fun k => ((p k).over (x.valid k) (y.valid k)).mono
      (C.inBlock_mono (Set.union_subset (x.axes k) (y.axes k))),
    x.toCtrl.restrict_given y.toCtrl x.tame y.tame p⟩


lemma reset {v : I → Site} (p : ∀ k, Reset (X k) (Y k) (v k)) :
    Stamp C u s (fun k => res C (X k) (Y k)) :=
  ⟨fun k => ((p k).over (x.valid k) (y.valid k)).mono
      (C.inBlock_mono (Set.union_subset (x.axes k) (y.axes k))),
    x.toCtrl.reset_given y.toCtrl x.tame y.tame p⟩

end Stamp

namespace Kit

variable (x : Kit C u s X) (kx : Sparse X) (d : ∀ k, Drop C (X k) (Y k) (j k))
include x kx

lemma act (p : ∀ k, AddOn C (Y k) (X k))
    (ma : Safe u a) (ha : ∀ k, High C (X k) (a k)) :
    Cheap C u s (fun k => (p k).act (ha k)) :=
  (Stamp.restrict ((x.smaller p).ready (addon_sparse kx p))
    (x.ready kx) (fun k => (p k).restrict)).onE ma ma _ _ _

include d in
lemma tosses :
    Stamp C u s (fun k => toss C (X k) (Y k) (j k)) :=
  let r := x.ready kx
  let ky := drop_sparse kx d
  let h := (x.dipped d).ready kx
  let y := (x.strays d).ready ky
  let cb := x.billed d
  let f k := (d k).fits
  (Stamp.reset r h (fun k => (d k).reset)).comp
    ⟨fun k => ((f k).remove_over (h.valid k) (y.valid k)).mono (C.inBlock_mono (h.axes k)),
      Sparse.removal h.toCtrl y.toCtrl cb f kx ky⟩ r y
    (.shift (x.advanceCtrl (fun k => (d k).leaf)).smallPole)
    (removal_cost h.toCtrl y.toCtrl cb f)
    (fun k => (d k).advanceFits) (fun k => (f k).remove (h.valid k) (y.valid k))


include d in
lemma rounds :
    Stamp C u s (fun k => roundTrip C (X k) (Y k) (j k)) :=
  let y := (x.strays d).ready (drop_sparse kx d)
  (Stamp.restrict y (x.ready kx) (fun k => (d k).add.restrict)).comp
    (x.tosses kx d) y y (.one ..) (.shift (x.coinCtrl (fun k => (d k).leaf)).smallPole)
    (fun k => (d k).add.fits) (fun k => (d k).tossFits)

variable (r : ∀ k, Shot C (X k) (Y k) (j k) (a k) (b k)) (ma : Safe u a)
include ma

lemma runs (mb : Safe u b) : Cheap C u s (fun k => (r k).run) :=
  (x.rounds kx (fun k => (r k).toDrop)).onE ma mb _ _ _

lemma downs : Cheap C u s (fun k => (r k).down) :=
  (x.act kx (fun k => (r k).add) ma (fun k => (r k).high)).comp
    ((Stamp.reset (x.ready kx) ((x.dipped (fun k => (r k).toDrop)).ready kx)
        (fun k => (r k).reset)).onE ma
      (ma.add (x.advanceCtrl (fun k => (r k).leaf)).smallPole) _ _ _)

end Kit
end Family


abbrev B (C : Context) (X : Ribbon) (c : Clip) := c.B (X.wide C)

namespace AddOn
variable {X Y : Ribbon} (p : AddOn C X Y)
include p

lemma clip (c : Clip) : B C X c = B C Y c :=
  (p.beam c.v).B c.k c.l

lemma emit (c : Clip) {a} (ha : High C Y a) (hc : c.Fits a) :
    p.act ha ≫ c.read ha hc =
      c.read (p.high ha) hc ≫ eqToHom (p.clip c) := by
  rw [show eqToHom (p.clip c) = _ from ((p.beam c.v).app c.k c.l).symm]
  exact (Wide.Hom.read_app' ..).symm

variable {d : Stop}

def take (t : Eligible (X.wide C) d .long) : B C Y d.clip ⟶ E C X d.b :=
  eqToHom (p.clip _).symm ≫ ((X.frame C).detect t.start t.high t.bump).retraction

lemma retract (t : Eligible (X.wide C) d .long) (hb : High C Y d.b) :
    p.act hb ≫ d.read hb ≫ p.take t = 𝟙 _ := by
  rw [← Category.assoc,p.emit,take,Category.assoc,eqToHom_trans_assoc,
    eqToHom_refl,Category.id_comp]
  exact SplitMono.id _

end AddOn


lemma cheapEq {A B : I → Log.Raw C.R.A} (h : Cheap C u s (fun k => 𝟙 (A k)))
    (e : ∀ k, A k = B k) : Cheap C u s (fun k => eqToHom (e k)) := by
  obtain rfl := funext e; exact h

variable {X Y : I → Ribbon} {c : I → Clip}

lemma Kit.idB (x : Kit C u s X) (mc : Clip.Small u c) :
    Cheap C u s (fun k => 𝟙 (B C (X k) (c k))) :=
  (Cheap.id (fun k => (x.valid k).over_B _ _ _)
    (x.toCtrl.good_B mc.v mc.k mc.l)).widen x.axes

namespace Kit

variable (y : Kit C u s Y) (kx : Sparse X) (p : ∀ k, AddOn C (X k) (Y k))
include y kx

lemma emits {a} (ma : Safe u a) (mc : Clip.Small u c)
    (ha : ∀ k, High C (Y k) (a k)) (hc : ∀ k, (c k).Fits (a k)) :
    Cheap C u s (fun k => (p k).act (ha k) ≫ (c k).read (ha k) (hc k)) :=
  let x := y.smaller p
  (((x.ready kx).read ma mc (fun k => (p k).high (ha k)) hc).comp
    (cheapEq (x.idB mc) _)).congr (fun k => ((p k).emit ..).symm)

lemma takes {d} (md : Stop.Small u d)
    (t : ∀ k, Eligible ((X k).wide C) (d k) .long) :
    Cheap C u s (fun k => (p k).take (t k)) :=
  (cheapEq (y.idB md.clip) _).comp
    (((y.smaller p).ready kx).retract md.v md.a md.b _ _ _)


omit kx in
lemma split_act (ky : Sparse Y) {a} (ma : Safe u a) (ha : ∀ k, High C (Y k) (a k)) :
    ∃ f, Cheap C u s f ∧ ∀ k, (p k).act (ha k) ≫ f k = 𝟙 _ :=
  have m := desk_small (Y:=fun k => (X k).wide C)
    (y.smaller p).toCtrl.floor.moderate ma
  ⟨_,((y.ready ky).read ma m.clip ha (fun _ => le_rfl)).comp
    (y.takes (addon_sparse ky p) p m (fun k => aisle_eligible _ ((p k).high (ha k)))),
    fun k => (p k).retract (d:=desk ((X k).wide C) (a k))
      (aisle_eligible _ ((p k).high (ha k))) (ha k)⟩

end Kit
end BSD.P4.Ribbon.Cascade

end OAI.NumberTheory.BirchSwinnertonDyer
