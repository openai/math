module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.X
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.IArch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Rendering
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Capture.Plane.Echo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Land
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TreeWirePlay


set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Gauge

open _root_.CategoryTheory CategoryTheory
open P4 P2 Log SharedCat Capture

attribute [local irreducible] Γ Γmap

variable {C : Context}

section Sheet
variable {W : WX C} {w : W.α → Wrd W.I}

abbrev Archive (h : W.Valid w)
    (f : PullSheet (LegTwist.slice 0)
      (C.model.X W.b W.B w) (W.XG (.clear _) w)) :=
  ∀ k x, ((W.scan h).test k).pt (f.pt x) = ((C.model.scan h).test k).pt x

lemma exists_archive (h : W.Valid w) : ∃ f, Archive h f :=
  ⟨W.fold h, W.scan_fold h⟩
end Sheet

/-- Unary ribbon with primary at log cutoff zero. -/
structure Scene (C : Context) extends Plane C where
  light : b.Light
  P : Primary

namespace Scene
variable (s : Scene C)

abbrev lays := s.tp s.light s.P 0
abbrev wire := s.lays.wireBox
abbrev w : s.α → Wrd Unit := fun _ => .ins (.plus s.P) () 0
lemma valid : s.W.Valid s.w := s.lays.valid_word
abbrev x := C.model.X s.b s.W.B s.w
abbrev wide (i : s.α) := Capstone.sys C s.P (s.X i)
abbrev high := s.wire.High

def fold := (exists_archive s.valid).choose

lemma archive : Archive s.valid s.fold :=
  (exists_archive s.valid).choose_spec

abbrev D := OTb s.b Unit
abbrev d (a : s.W.Cap) : s.D := iunary () (s.pole a)

lemma d_eq (a) : s.d a = Twist.unary () (s.pole a) := iunary_eq ..

lemma slice (a) : LegTwist.slice 0 (s.d a) = s.level a := by
  rw [s.level_eq,s.d_eq]
  rfl

lemma mono : Monotone s.d := fun _ _ h => by
  rw [s.d_eq,s.d_eq]
  exact (Twist.unaryHom _).monotone'
    (add_le_add le_rfl ((Ctrl.uniform_le_uniform ..).mpr h))

abbrev z (v : s.W.Plc) (t : s.W.Depth) : Cut s.D :=
  unaryCut () ⟨(v.single (max t 0)).uniform,
    by rw [← Ctrl.uniform_zero,Ctrl.uniform_le_uniform]; simp⟩

abbrev E (a) := (Γ s.x).obj (s.d a)
abbrev R (v t a) := (Γ (QSlot s.x [s.z v t])).obj (s.d a)
abbrev B (v : s.W.Plc) (k l) := s.R v (l-k) (v.single (-k))

abbrev inc {a b} (ab : a ≤ b) : s.E a ⟶ s.E b :=
  (Γ _).map (homOfLE (s.mono ab))

abbrev rise (v t) {a b} (ab : a ≤ b) : s.R v t a ⟶ s.R v t b :=
  (Γ _).map (homOfLE (s.mono ab))

abbrev π (v t a) : s.E a ⟶ s.R v t a :=
  (Γmap (QSlot.π _ _)).app _

def foldE (a) : s.E a ≅ s.wire.secE a :=
  s.fold.txn.land _ _ (s.slice a)

def foldR (v t a) : s.R v t a ≅ s.wire.secR v a t :=
  (s.fold.qslot [s.z v t]).txn.land _ _ (s.slice a)

abbrev foldB (v k l) : s.B v k l ≅ s.wire.secB v k l :=
  s.foldR ..

variable {a b : s.W.Cap}
lemma foldE_inc (ab : a ≤ b) :
    s.inc ab ≫ (s.foldE b).hom =
      (s.foldE a).hom ≫ (s.wire.refinesE ab).hom := by
  rw [s.wire.refinesE_hom ab]
  exact s.fold.txn.naturality_land (s.slice a) (s.slice b) (s.mono ab) _

variable (v : s.W.Plc)

lemma foldR_rise (t) (ab : a ≤ b) :
    s.rise v t ab ≫ (s.foldR v t b).hom =
      (s.foldR v t a).hom ≫ (s.wire.refinesR v t ab).hom := by
  rw [s.wire.refinesR_hom v t ab]
  exact (s.fold.qslot [s.z v t]).txn.naturality_land (s.slice a) (s.slice b) (s.mono ab) _

lemma foldR_π (t) (a) :
    s.π v t a ≫ (s.foldR v t a).hom =
      (s.foldE a).hom ≫ (s.wire.refinesER v t le_rfl).hom := by
  rw [WX.WireBox.refinesER_hom]
  exact (s.fold.rel_π [s.z v t]).txn.land (s.slice a)

abbrev V := s.lays.records.valid

variable {k : s.W.Depth}
def toBand (l) (ha : v.get a = -k) : s.R v (l-k) a ≅ s.B v k l :=
  s.foldR v (l-k) a ≪≫ s.V.toBand v a k l ha ≪≫ (s.foldB v k l).symm

lemma foldB_toBand (l) (ha : v.get a = -k) :
    (s.toBand v l ha).hom ≫ (s.foldB v k l).hom =
      (s.foldR ..).hom ≫ (s.V.toBand v a k l ha).hom := by simp [toBand]

private lemma chase {A : Type*} [Category* A] {X Y Z X' Y' Z' : A}
    {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'} {h' : X' ⟶ Z'}
    {i : X ≅ X'} {j : Y ≅ Y'} {k : Z ≅ Z'}
    (hf : f ≫ j.hom = i.hom ≫ f') (hg : g ≫ k.hom = j.hom ≫ g')
    (hh : h ≫ k.hom = i.hom ≫ h') (e : f' ≫ g' = h') : f ≫ g = h := by
  rw [← cancel_mono k.hom, Category.assoc, hg, ← Category.assoc, hf, Category.assoc, e, hh]

lemma toBand_rise (l) (ha : v.get a = -k) :
    (s.toBand v l ha).hom ≫ s.rise v (l-k) (le_sup_right (a := a)) =
      s.rise v (l-k) le_sup_left := by
  exact chase (s.foldB_toBand v l ha) (s.foldR_rise v _ _) (s.foldR_rise v _ _)
    (s.V.toBand_sup v l ha)

lemma hedge (ha : v.get a = -k) : k ≤ -v.get a := by simp [ha]

abbrev read (l) (ha : v.get a = -k) : s.E a ⟶ s.B v k l :=
  s.π v (l-k) a ≫ (s.toBand v l ha).hom

lemma foldB_read (l) (ha : v.get a = -k) :
    s.read v l ha ≫ (s.foldB v k l).hom =
      (s.foldE a).hom ≫ s.V.read v l (s.hedge v ha) := by
  rw [read, Category.assoc, foldB_toBand, ← Category.assoc, foldR_π,
    Category.assoc, s.V.read_eq v l _ le_rfl ha]

/-! ### Captures -/

variable (a) in
lemma H : s.high a ↔ ∀ i, (s.wide i).High (a i) := s.lays.records.high a

abbrev vpE (ha : s.high a) := (s.lays.records.capturesE a ha).vp
abbrev vpB (k l) := (s.lays.records.capturesB v k l).vp

def repE (ha : s.high a) : RepBy (s.E a) (s.vpE ha) :=
  (s.lays.records.capturesE a ha).rep.pre (s.foldE a)

def repB (k l) : RepBy (s.B v k l) (s.vpB v k l) :=
  (s.lays.records.capturesB v k l).rep.pre (s.foldB v k l)

private lemma pre {A : Type*} [Category* A] [Preadditive A]
    {X Y X' Y' : Obj A} {x y} (p : RepBy X' x) (q : RepBy Y' y)
    {i : X ≅ X'} {j : Y ≅ Y'}
    {f : X ⟶ Y} {f' : X' ⟶ Y'}
    (h : f ≫ j.hom = i.hom ≫ f') :
    (p.pre i).send (q.pre j) f = p.send q f' := by
  apply RepBy.Rel.send
  simp only [RepBy.Rel, RepBy.pre_iso, Iso.trans_hom]
  rw [← Category.assoc, h, Category.assoc, Category.assoc, (p.rel_send q f').hom]

lemma send_inc (ab : a ≤ b) (ha : s.high a) (hb : s.high b) (i) :
    ((s.repE ha).send (s.repE hb) (s.inc ab)).raw i =
      (s.wide i).inc ((s.H a).mp ha i) (ab i) := by
  rw [repE, repE, pre _ _ (s.foldE_inc ab)]
  exact (s.lays.records.lifts_inc ha ab).eq i

lemma send_read (l) (ha : s.high a) (e : v.get a = -k) (i) :
    ((s.repE ha).send (s.repB v k l) (s.read v l e)).raw i =
      (s.wide i).read (v i) (l i) ((s.H a).mp ha i) (s.hedge v e i) := by
  rw [repE, repB, pre _ _ (s.foldB_read v l e)]
  exact (s.lays.records.lifts_read v l ha (s.hedge v e)).eq i

lemma concreteE (ha : s.high a) : (s.vpE ha).IsConcrete :=
  (s.lays.strict s.light).strictE a ha

lemma concreteB (k l) : (s.vpB v k l).IsConcrete :=
  s.lays.strictB v k l

/-! ### Viewing a page in the original model -/
open Plane

variable (q : s.W.Probe)

abbrev test := (C.model.scan s.valid).test q

private lemma land_app
    {I J : Type} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasVectors A] [HasVectors B] [VectorSpan B]
    (F : A ⥤ B) [Vec.Push F]
    {T U V : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
    [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
    {X : Sh I T A} {Y : Sh I U A} {Z : Sh J V B}
    {τ : TMap T U} {σ : TMap U V} {ρ : TMap T V}
    (f : PullSheet τ X Y) (g : Txn F σ Y Z) (h : Txn F ρ X Z)
    (e : ∀ d, g.pt (f.pt d) = h.pt d)
    {x y z} (a : τ x = y) (b : σ y = z) (c : ρ x = z)
    (l : Vec.Span (Vec.push F '' (Set.univ : Set (Vec ((Γ X).obj x))))) :
    F.map (f.txn.land _ _ a).hom ≫ (g.appTo b).hom = (h.land _ _ c).hom := by
  cases a; cases b
  rw [Txn.appTo_rfl]
  apply l.ext (l.iso (h.land _ _ c)).spanned
  rintro _ ⟨v,_,rfl⟩
  erw [Vec.ap_comp, Vec.push_ap]
  exact Pt.mk_eq_mk.mp ((e ⟨_,v⟩).trans (h.pt_land c v))

private lemma viewer_pre {x y : Obj s.W.vp} {A z}
    (i : x ≅ y) (r : RepBy y A)
    (p : (change q).obj x ≅ z) (p' : (change q).obj y ≅ z)
    (e : (change q).map i.hom ≫ p'.hom = p.hom) :
    (viewer q (r.pre i) p).hom = (viewer q r p').hom := by
  have h := view_square q (r.pre i) r p p' i.hom (𝟙 _) (by rw [Category.comp_id]; exact e)
  rw [(r.rel_pre i).send] at h
  simpa using h.symm

lemma viewer_eq {a} (ha : s.high a) (e : q.tw (.ord s.b Unit) (s.d a) = dst q a) :
    (Plane.viewer q (s.repE ha) ((s.test q).land _ _ e)).hom =
      (look q (l := s.light) ha).hom :=
  let span := ((Obj.spanned_iff _).mpr (s.repE ha).represented).push (change q)
  viewer_pre s q (s.foldE a) (pageRep (l := s.light) ha) _ (ma q s.light s.P 0 a)
    (land_app (change q) s.fold (probeX q s.light s.P 0) (s.test q) (s.archive q)
      (s.slice a) (s.path q a) e span)

end Scene
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Gauge
