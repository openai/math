module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Camera
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.StudioFilm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays.Formula
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TreeWirePlay

/-!
# Cleared moves in the actual studio

We develop clearing formulas in WX and then transport them to
the actual cabin studio via the film.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

/-! ## WX clearing -/

namespace BSD.P4.WX
open P2 SharedCat

variable {C : Context} {W : WX C}

namespace Box

abbrev liftTo (x : W.Box) (J : W.T) := x.toTray.box J

variable {x y x' y' : W.Box} {i : W.α} {X Y : Dress C}

lemma liftRef {J} (h : x.d ≤ J) : x.Refines (x.liftTo J) :=
  .of_subset rfl h (fun _ m => m)

lemma same [Subsingleton W.α] (p : x.Sees i X) (p' : x'.Sees i X) : x.Same x' :=
  .of_addr ‹_› (p.addr.trans p'.addr.symm)

/-- Local map agreeing after clearing. -/
def Cleared (f : x.sec ⟶ y.sec) : Prop :=
  ∀ (J : W.T), x.d ≤ J → ∀ h : y.d ≤ J, ∃ k : x.Sends (y.liftTo J), f ≫ (liftRef h).hom = k.hom

/-- Local presenter with clearing. -/
def Presents (p : x.Sees i X) (q : y.Sees i Y) (a : X.raw ⟶ Y.raw) : Prop :=
  ∃ f, p.send q f = a ∧ Cleared f

lemma Cleared.change {f : x.sec ⟶ y.sec} (h : Cleared f)
    (s : x'.Same x) (t : y.Same y') :
    Cleared (s.refines.hom ≫ f ≫ t.refines.hom) := by
  intro J hx hy
  have l := t.d.trans_le hy
  obtain ⟨k,e⟩ := h J (s.d.symm.trans_le hx) l
  have v : (y.liftTo J).Refines (y'.liftTo J) := (t.toSame.box _).refines
  refine ⟨s.refines.sends.trans (k.trans v.sends), ?_⟩
  rw [Category.assoc,Category.assoc, Refines.hom_comp, ← Refines.hom_comp (liftRef l) v,
    ← Category.assoc f, e, SendsG.hom_comp k v.sends]
  exact SendsG.hom_comp ..

private lemma send_change {p : x.Sees i X} {q : y.Sees i Y}
    (p' : x'.Sees i X) (q' : y'.Sees i Y)
    (s : x'.Refines x) (t : y.Refines y')
    (f : x.sec ⟶ y.sec) :
    p'.send q' (s.hom ≫ f ≫ t.hom) = p.send q f := by
  have u : p'.send p s.hom = 𝟙 _ := (p'.send_res p s).trans p.valid.res_id
  have v : q.send q' t.hom = 𝟙 _ := (q.send_res q' t).trans q.valid.res_id
  rw [p'.send_comp p, p.send_comp q,u,v,Category.id_comp,Category.comp_id]

lemma Presents.change [Subsingleton W.α] {p : x.Sees i X} {q : y.Sees i Y} {a}
    (h : Presents p q a)
    (p' : x'.Sees i X) (q' : y'.Sees i Y) :
    Presents p' q' a := by
  obtain ⟨f,hf,c⟩ := h
  have s := same p' p
  have t := same q q'
  refine ⟨_,?_,c.change s t⟩
  exact (send_change (p := p) (q := q) p' q' _ _ _).trans hf

end Box

open Box

namespace WireBox
variable {x : W.WireBox} {a : W.Cap} {k : W.Depth}

lemma Valid.cleared_read (h : x.Valid) (v : W.Plc) (l : W.Depth) (hk : k ≤ -v.get a)
    (lo : v.single (-k) ≤ a) : Cleared (h.read v l hk) := by
  intro J he hb
  have d : (x.readBox v k l a).d ≤ J := by
    unfold readBox; rw [sup_eq_left.mpr lo]
    exact he
  have r : (x.readBox v k l a).Refines ((x.boxB v k l).liftTo J) :=
    .of_subset rfl d (fun _ m => m)
  exact ⟨((x.refines_readE v k l a).trans r).sends, h.read_hom v l hk (z := (x.boxB v k l).liftTo J) r⟩

lemma Records.presents_read {X} (h : x.Records X)
    (v : W.Plc) (l : W.Depth) (hk : k ≤ -v.get a) (lo : v.single (-k) ≤ a) (i)
    (ha : (X i).High (a i)) :
    Presents (h.seesE a i ha) (h.seesB v k l i) ((X i).wide.read (v i) (l i) ha (hk i)) :=
  ⟨_, h.send_read v l hk i ha, h.valid.cleared_read v l hk lo⟩

end WireBox

lemma cleared_restr (x : W.Box) (ps : List (Cut W.T)) (b d : W.T)
    (r : QSlot.Restr (W.XG (.clear _) x.w) x.ps ps)
    (c : Sat.Credit (QSlot (W.XG (.clear _) x.w) ps) (d-0)) (h : x.d + d ≤ b) :
    Cleared (x := x) (y := ⟨⟨x.w,ps⟩,b⟩)
      (((Sat.ofNat (QSlot.res _ _ _ r)).advance d).Γ.app _ _ h) := by
  intro J hx hy
  have k : x.Sends ⟨⟨x.w,ps⟩,J⟩ := .of_restr rfl r hx
  refine ⟨k,?_⟩
  rw [SendsG.hom_def k,k.chart_eq_res r, Refines.hom_map]
  have t := c.advance_post (Sat.ofNat (QSlot.res _ _ _ r)) h (homOfLE hy)
    ((add_zero _).trans_le hx)
  have := congrArg (sections ..).map t
  rw [Functor.map_comp] at this
  exact this

namespace Pose.Lays
variable [Nonempty W.α] {X Y : W.α → Ribbon} {p q : W.Pose}
  (sx : p.Lays (fun i => (X i).tag 1))
  (sy : q.Lays (fun i => (Y i).tag 1))
  (le : ∀ i, (X i).star ≤ (Y i).star) (base : ∀ i, (X i).base ≤ (Y i).base)

include le base

lemma presents_scalar {a b : W.Cap}
    (l : ∀ i, ((X i).star.shiftFee (Y i).star).pay (a i) ≤ b i)
    (i)
    {ha hb k} :
    Presents (sx.records.seesE a i ha) (sy.records.seesE b i hb)
      ((Ribbon.res C ((X i).tag 1) ((Y i).tag 1)).onE ha hb k) := by
  have pay : W.Pays (fun i => .switch ((X i).tag 1) ((Y i).tag 1)) a b := by
    intro i v
    change (X i).star.Buys (Y i).star v _ (_ - 0)
    rw [sub_zero]
    exact ((X i).star.buys_shiftFee (Y i).star v (a i v)).mono le_rfl (l i v)
  have sail := sx.sail_scalar sy le base
  exact ⟨_,(sail.onE pay).sees i ha hb,cleared_restr (sx.wireBox.boxE a)
    sy.box.ps (sy.top b) (sx.gain sy a b)
    (sx.spokes_restr sy le sx.valid_word) (sail.paid pay) (sx.gain_exact sy a b)⟩

end Pose.Lays

end BSD.P4.WX

/-! ## Actual transport -/

namespace BSD.P3.Raw.Cabin
open P2 SharedCat P4 WX

variable {C : Context} {b : Cabin C}
variable (M : ModuleCat.{0} ℤ)

local instance : Subsingleton b.W.α := inferInstanceAs (Subsingleton Unit)
local instance : Nonempty b.W.α := ⟨()⟩

namespace Shot

lemma prints {s t : Folio b.T} {X Y : Dress C} (c : b.Caption s X) (e : b.Caption t Y) {a}
    {x y : b.W.Box} {p : x.Sees () X} {q : y.Sees () Y}
    (h : Box.Presents p q a) :
    Prints M b.printing c e a := by
  intro J hx hy u w
  obtain ⟨f,hf,k⟩ := h.change c.sees e.sees
  have d : (b.frameOf t).d ≤ b.inject J := b.inject.monotone hy
  obtain ⟨i,l⟩ := k (b.inject J) (b.inject.monotone hx) d
  unfold Inscriber.play
  rw [Category.assoc,Category.assoc]
  exact c.print_triangle M e f a hf (z := liftTo t J) i (Box.liftRef d).sends l

abbrev fam (x : b.Shot) (_ : b.W.α) := x.ribbon

lemma lays (x : b.Shot) : ∃ p : b.W.Pose, p.Lays x.fam :=
  WX.Covers.lays (i := ()) ⟨inferInstance,x.axes⟩ x.valid

variable {x y : b.Shot}

lemma prints_step (h : x.Change y) {p q} (hp : x.High p) (hq : y.High q)
    (l : (fee x y).pay p ≤ q) :
    Prints M b.printing (x.captionE hp) (y.captionE hq)
      ((step x y).onE hp hq (h.fits.allows l)) := by
  obtain ⟨_,sx⟩ := x.lays
  obtain ⟨_,sy⟩ := y.lays
  exact prints M _ _ (Pose.Lays.presents_scalar (X := x.fam) (Y := y.fam) sx sy
    (fun _ => h.shrink) (fun _ => h.inc)
    (a := Ctrl.const _ p) (b := Ctrl.const _ q)
    (fun _ => l) () (ha := hp) (hb := hq) (k := h.fits.allows l))

lemma prints_read (x : b.Shot) {p} (hp : x.High p)
    (v : Place ℚ) (k l : ℝ) (hk : k ≤ -p v) (lo : Finsupp.single v (-k) ≤ p) :
    Prints M b.printing (x.captionE hp) (x.captionB v k l) (x.wide.read v l hp hk) := by
  obtain ⟨_,sx⟩ := x.lays
  exact prints M _ _ (sx.records.presents_read
    (a := Ctrl.const _ p) (k := Ctrl.const _ k) (Places.const _ v) (Ctrl.const _ l)
    (fun _ => hk) (fun _ => lo) () hp)

lemma spoke_perm {p : b.W.Pose} (sx : p.Lays x.fam) :
    sx.box.ps.Perm ((b.spokes x.a).map b.inject.cut) := by
  obtain ⟨a,ha,_⟩ := x.wide.exists_high_ge 0
  exact (Box.same (sx.records.seesE (Ctrl.const _ a) () ha) (x.captionE ha).sees).ps

lemma killed (h : x.Change y) :
    QSlot.Restr (b.studio M) (b.spokes x.a) (b.spokes y.a) := by
  obtain ⟨_,sx⟩ := x.lays
  obtain ⟨_,sy⟩ := y.lays
  have k : QSlot.Restr b.WXMat sx.box.ps sy.box.ps :=
    sx.spokes_restr sy (fun _ => h.shrink) sx.valid_word
  have t : QSlot.Restr b.WXMat sy.box.ps ((b.spokes y.a).map b.inject.cut) :=
    fun _ m => QSlot.killed _ ((spoke_perm sy).mem_iff.mp m)
  exact fun p m => (b.film M).killed
    (k.trans t _ ((spoke_perm sx).mem_iff.mpr (List.mem_map_of_mem m)))

end Shot

def cameraBuilt (b : Cabin C) : b.Camera where
  toInscriber := b.printing
  killed M := Shot.killed M
  step M := Shot.prints_step M
  read M := Shot.prints_read M

end BSD.P3.Raw.Cabin

namespace BSD.P3.Raw.Cabin

opaque cameraCase {C : P4.Context} (b : Cabin C) :
    { i : b.Camera // i.toInscriber = b.printing } := ⟨b.cameraBuilt,rfl⟩

end BSD.P3.Raw.Cabin

end OAI.NumberTheory.BirchSwinnertonDyer
