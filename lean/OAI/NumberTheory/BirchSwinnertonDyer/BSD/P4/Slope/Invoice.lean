module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slope.Layout.Bill
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slope.Slab
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slope.Lease
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Performance

/-!

# High arithmetic performances over a layout

At sufficiently high poles, the finite section diagrams identify
with those of Perch. We work over the minimal face support, which
is sufficient also at a single face and for a cutoff profile that
doesn't pay to switch (needed for the step argument).

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Slope
open SharedCat Rect P3.Stars Log Category P3.Global

/-! ## The lease comparison on a quilt -/

variable {n : ℕ} {k : Ridge n} {p : Cfg} {Q : Quilt k p} {r : Rate p}
  {I : Type} {S : Type} [Ring S] {σ : Supports I S} {b : PathShape I n}
  {P : Parade k Seats.{0} r} {W : Walk σ b} {i : Zig n}
  {c : Line} {A : Staff p}

lemma kept (Q : Quilt k p) (c A) (s : k.Look i) :
    (vertex Q c A ((Q.lift i).obj s)).face ⊆ k.list i := by
  change (Q.star _).val.face ⊆ _
  rw [Q.face]
  exact s.property.1

/-- Isomorphism independent of the face support ring. -/
structure Seal (R : Rect.Raw p (Log.Raw S)) (v : Frame p) (T : Log.Raw S) where
  val : T ≅ R.obj v
  hom {t} : T.over t → val.hom.over t
  inv {t} : T.over t → val.inv.over t

variable {R : Rect.Raw p (Log.Raw S)}

namespace Seal
variable {v z : Frame p} (L : P.Key W R)

def under (x : RawOver (shard σ b i)) (g : v.face ⊆ k.list i) (e : Seal R v x.raw) :
    x ≅ L.house g :=
  RawOver.liftIso e.val (e.hom x.raw_over) (e.inv x.raw_over)

def showAt (x : RawOver (shard σ b i)) (g : v.face ⊆ k.list i) (e : Seal R v x.raw) :
    (W.give i).obj x ≅ (P.raw.obj i).obj v :=
  L.tag (under L x g e)

lemma across {x y : RawOver (shard σ b i)}
    (g h) (e : Seal R v x.raw) (d : Seal R z y.raw) (a : x ⟶ y) (f : v ⟶ z)
    (eq : a.raw ≫ d.val.hom = e.val.hom ≫ R.map f) :
    (W.give i).map a ≫ (showAt L y h d).hom =
      (showAt L x g e).hom ≫ (P.raw.obj i).map f :=
  L.tag_nav (under L x g e) (under L y h d) f a eq

lemma onto_zero {x y : RawOver (shard σ b i)}
    (g) (h : z.face ⊆ k.list i) (e : Seal R v x.raw) (a : y ⟶ x) (f : v ⟶ z)
    (eq : a.raw ≫ e.val.hom ≫ R.map f = 0) :
    (W.give i).map a ≫ (showAt L x g e).hom ≫ (P.raw.obj i).map f = 0 := by
  have q : a ≫ (under L x g e).hom ≫ (L.over i).lifted f g h = 0 := Proj.Hom.raw_ext eq
  rw [showAt, Lease.tag, Iso.trans_hom, Functor.mapIso_hom, assoc,
    ← L.nav i f g h, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, assoc, q,
    Functor.map_zero, zero_comp]

lemma changeZone {j} (a : j ⟶ i) (x : RawOver (shard σ b i))
    (g h) (e : Seal R v x.raw) :
    (W.take a).app x ≫ (showAt L x h e).hom =
      (showAt L ((importZone _ _ a).obj x) g e).hom ≫ (P.raw.map a).app v :=
  L.tag_turn a (B := x) (under L _ g e) (under L x h e) rfl

end Seal

structure Rolls (F : Print σ b Q) (p₀ : Perch Q r c A) (R : Rect.Raw p (Log.Raw S)) where
  atStar s : Seal R (vertex Q c A s) (F.row.obj s)
  across {s t} (u : s ⟶ t) :
    F.row.map u ≫ (atStar t).val.hom =
      (atStar s).val.hom ≫ R.carry (p₀.trip u.le).le ..

namespace Rolls
variable {F : Print σ b Q} {p₀ : Perch Q r c A} (K : Rolls F p₀ R) (L : P.Key W R)

abbrev tag (s : k.Look i) :=
  Seal.showAt L ((F.border i).obj s) (kept Q c A s) (K.atStar ((Q.lift i).obj s))

@[instance_reducible]
def present : F.pan W ⟶ p₀.pan P :=
  ⟨fun s => (K.tag L s).hom,
   fun {i s t} f => Seal.across L (x := (F.border i).obj s) (y := (F.border i).obj t)
     (kept Q c A s) (kept Q c A t) (K.atStar _) (K.atStar _)
     ((F.border i).map f) (Frame.Edge.carry (p₀.trip ((Q.lift i).map f).le).le ..)
     (K.across ((Q.lift i).map f)),
   fun a s => Seal.changeZone L a ((F.border _).obj s)
     (kept Q c A ((k.lift a).obj s)) (kept Q c A s) (K.atStar _)⟩

end Rolls

end BSD.P4.Slope

namespace BSD.P4.Slope.Layout
open SharedCat Rect P3.Stars Log Category Snake

variable {n : ℕ} {C : Context} {p : Site} {D : Layout C p.cfg n} {Y : Primary}

abbrev plain (Y : Primary) (c : Line) : Notes :=
  fun x => Wrd.ins (.plus Y) () (c x)

abbrev account (A : Staff p.cfg) : Rates :=
  fun x => Lens.nominal.pole x (A x)

abbrev fee (C : Context) (p : Site) := (Backdrop.nominal C).rate p

variable (D)

structure Invoice (Y : Primary) (c : Line) (A : Staff p.cfg) : Prop where
  perch : Perch D.Q (fee C p) c A
  bill : D.Bill (plain Y c) (account A)

/-- Sufficient poles for individual stars. -/
structure Covers (c : Line) (A : Staff p.cfg) : Prop where
  high (s : D.Q.Part) :
    (fee C p).High (D.Q.star s) (c (faceTop s)) (A (faceTop s))

variable {D} in
lemma Invoice.covers {c A} (H : D.Invoice Y c A) : D.Covers c A := ⟨H.perch.high⟩

/-! ## Individual scores -/

abbrev ribbon (X : Notes) (s : D.Q.Part) := D.T.ribbon C X s

lemma played (c s) :
    D.ribbon (plain Y c) s =
      (Backdrop.nominal C).play Y (D.Q.star s) (c (faceTop s)) := rfl

lemma valid (X s) : (D.ribbon X s).Valid C :=
  D.T.ribbon_valid X s (D.lived.mono D.on_front)

lemma here (s : D.Q.Part) : Here C (D.Q.star s).val.face :=
  fun _ m => D.lived.subset (D.on_front (s.property.1 m))

structure Rich (X : Notes) (A : Staff p.cfg) : Prop where
  high (s : D.Q.Part) : ((D.ribbon X s).wide C).High (account A (faceTop s))

abbrev UnitStock (s : D.Q.Part) := RawOver (C.inBlock ↑s.val)

abbrev desks : Type _ := Parade D.K Seats.{0} (fee C p)

variable {D} {c d : Line} {X : Notes} {A B : Staff p.cfg} {i : Zig n}

lemma Bill.rich (H : D.Bill X (account A)) : D.Rich X A := ⟨H.pos⟩

lemma Covers.rich (h : D.Covers c A) (y : p.Admits Y) : D.Rich (plain Y c) A :=
  ⟨fun s => by rw [played]; exact (Backdrop.nominal C).wideHigh y (h.high s)⟩

abbrev Rich.purse (w : D.Rich X A) (s : D.Q.Part) : D.UnitStock s :=
  RawOver.lift ((D.ribbon X s).wide C |>.E (account A (faceTop s))) (by
    simpa only [ribbon, Tempo.ribbon_axes] using (D.valid X s).over_E (w.high s))

abbrev booth (W : D.Traveler) (s : D.K.Look i) : D.UnitStock (D.patch s) ⥤ Seats.{0} :=
  D.stamp s ⋙ W.give i

lemma retain (c A) (s : D.K.Look i) :
    (vertex D.Q c A (D.patch s)).face ⊆ D.K.list i :=
  s.property.1

abbrev Lock (W : D.Traveler) (P : D.desks) (y : p.Admits Y) :=
  P.Key W ((Backdrop.nominal C).perform y)

variable {P : D.desks} {W : D.Traveler} {y : p.Admits Y}

namespace Covers

variable (h : D.Covers c A) (g : D.Covers d B)

def sigil (y : p.Admits Y) (s : D.Q.Part) :
    Seal ((Backdrop.nominal C).perform y) (vertex D.Q c A s)
      (C.Q.obj ((h.rich y).purse s).raw) where
  val := (Backdrop.nominal C).hatch y (D.here s) (h.high s)
  hom k := View.shut_over _ _ fun _ => k
  inv k := View.ajar_over _ _ fun _ => k

variable (y) in
abbrev coin (s : D.K.Look i) : D.Slots i :=
  (D.stamp s).obj ((h.rich y).purse (D.patch s))

abbrev tag (L : Lock W P y) (s : D.K.Look i) :
    (booth W s).obj ((h.rich y).purse (D.patch s)) ≅
      (P.raw.obj i).obj (vertex D.Q c A (D.patch s)) :=
  Seal.showAt L (h.coin y s) (retain c A s) (h.sigil y (D.patch s))

end Covers

namespace Invoice

variable (H : D.Invoice Y c A) (L : Lock W P y)

def rolls (y : p.Admits Y) : Rolls H.bill.form H.perch ((Backdrop.nominal C).perform y) where
  atStar := H.covers.sigil y
  across f := ((Backdrop.nominal C).carry_perform y (H.perch.trip f.le) (D.here _) (D.here _)).symm

abbrev present := (H.rolls y).present L

include H L in
lemma paid {m} (w : D.K.Long m) :
    Paid D.Q P (m + 4) c A :=
  ⟨H.perch, (H.bill.snow W w).push (H.present L) (fun s => ((H.rolls y).tag L s).isIso_hom)⟩

lemma present_app (s : D.K.Look i) :
    (H.present L).app s = (H.covers.tag L s).hom := rfl

end Invoice

/-! ## Carry at a single star -/

namespace Covers

lemma carry (h : D.Covers c A) (g : D.Covers d B)
    (L : Lock W P y) (s : D.K.Look i)
    (j : (fee C p).Trip (D.Q.star (D.patch s)) (D.Q.star (D.patch s))
      (c (faceTop s)) (A (faceTop s)) (d (faceTop s)) (B (faceTop s)))
    (a : (h.rich y).purse (D.patch s) ⟶ (g.rich y).purse (D.patch s))
    (eq : a.raw = (Backdrop.nominal C).eMap y j (D.here _)) :
    (booth W s).map a ≫ (g.tag L s).hom =
      (h.tag L s).hom ≫ (P.raw.obj i).carry j.le .. := by
  refine Seal.across L (x := h.coin y s) (y := g.coin y s)
    (retain c A s) (retain d B s) (h.sigil y _) (g.sigil y _) ((D.stamp s).map a)
    (Frame.Edge.carry j.le ..) ?_
  exact ((C.Q.congr_map eq) =≫ _).trans
    ((Backdrop.nominal C).carry_perform y j (D.here _) (D.here _)).symm

abbrev see (h : D.Covers c A) (y : p.Admits Y) (s : D.Q.Part) (I : Slab) :
    C.Q.obj ((h.rich y).purse s).raw ⟶ (Backdrop.nominal C).step Y (D.Q.star s) I :=
  (Backdrop.nominal C).see (a := (Backdrop.nominal C).pole (D.Q.star s).val.root (A (faceTop s)))
    Y ((Backdrop.nominal C).star (D.Q.star s)) I
    ((Backdrop.nominal C).cut (D.Q.star s).val.root (c (faceTop s)))
    ((Backdrop.nominal C).wideHigh y (h.high s))

lemma null (h : D.Covers c A)
    (L : Lock W P y) (s : D.K.Look i) (I : Slab)
    {T : D.UnitStock (D.patch s)}
    (a : T ⟶ (h.rich y).purse (D.patch s))
    (eq : C.Q.map a.raw ≫ h.see y (D.patch s) I = 0) :
    (booth W s).map a ≫ (h.tag L s).hom ≫ (P.raw.obj i).see _ _ _ I = 0 :=
  Seal.onto_zero L (z := markStep (D.Q.star (D.patch s)) I)
    (x := h.coin y s) (y := (D.stamp s).obj T)
    (retain c A s) s.property.1 (h.sigil y _) ((D.stamp s).map a)
    (Frame.Edge.see _ _ _ I)
    ((C.Q.map a.raw ≫= (Backdrop.nominal C).see_perform y (D.here _) (h.high _) I).trans eq)

end Covers
end BSD.P4.Slope.Layout

end OAI.NumberTheory.BirchSwinnertonDyer
