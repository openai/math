module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Maneuver.Room
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BiAdd.Assoc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BiAddMatch

/-!
# Associativity comparisons on a triple exterior product

A hall comprises rooms for the six blocks, with merge operations for the
four exteriorities and an associativity constraint.

A trail chooses the twists for comparison, separated into three pieces.
Here we define the discrepancy of two ways to expand, for diagrams taken
on the trail. The discrepancy is an endomorphism of the triple's diagram
and commutes with any map matching both exteriorities.
-/
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat BSD.P4.Snake
open scoped Cut ZeroObject

noncomputable section

namespace BSD.P4.Maneuver

universe u v k l r s w

variable {ι : Type*} {T : Type w} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]

structure Hall (T : Type w) [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T] where
  B : Room.{u,v,k,l,r,s}
  A : Room.{u,v,k,l,r,s}
  C : Room.{u,v,k,l,r,s}
  D : Room.{u,v,k,l,r,s}
  E : Room.{u,v,k,l,r,s}
  J : Room.{u,v,k,l,r,s}
  ba : Merge T B A D
  ac : Merge T A C E
  up : Merge T D C J
  dn : Merge T B E J
  σ : ba.μ.Assoc ac.μ up.μ dn.μ
  rot : ba.F.Assoc ac.F up.F dn.F
  coh : ba.cmp.Coherent ac.cmp up.cmp dn.cmp σ rot

namespace Hall

variable (h : Hall.{u,v,k,l,r,s} T)

attribute [local instance] Abelian.hasFiniteBiproducts

/-- A comparison position at one twist on the trail. -/
@[ext]
structure Meet where
  t : T
  b : T
  a : T
  c : T
  d : T
  e : T
  j : T
  ba : h.ba.Spot t b a d
  ac : h.ac.Spot t a c e
  up : h.up.Spot j d c j
  dn : h.dn.Spot j b e j

instance : Zero h.Meet :=
  ⟨⟨0,0,0,0,0,0,0,.zero,.zero,.zero,.zero⟩⟩

/-- Choose separated twists for triple coherence. -/
structure Trail where
  j : T →+o T
  across (t : T) : h.ac.a t = h.ba.b t
  up (t : T) : h.up.Spot (j t) (h.ba.c t) (h.ac.b t) (j t)
  dn (t : T) : h.dn.Spot (j t) (h.ba.a t) (h.ac.c t) (j t)

namespace Trail

variable {h} (r : h.Trail)

abbrev meet (t : T) : h.Meet :=
  ⟨t, h.ba.a t, h.ba.b t, h.ac.b t, h.ba.c t, h.ac.c t, r.j t,
    .native, ⟨r.across t,rfl,rfl⟩, r.up t, r.dn t⟩

lemma meet_zero : r.meet 0 = 0 := by
  ext
  · rfl
  · exact map_zero h.ba.a
  · exact map_zero h.ba.b
  · exact map_zero h.ac.b
  · exact map_zero h.ba.c
  · exact map_zero h.ac.c
  · exact map_zero r.j

/-- Pull the joint block to fully separated twists. -/
abbrev Q : Pull T h.J.Ch h.J.View :=
  Pull.const (.ofHom r.j) h.J.see

lemma move {s t} (X : T ⥤ h.J.Ch) (f : s ⟶ t) :
    (r.Q.u.obj X).map f = h.J.see.map (X.map (homOfLE (r.j.monotone' f.le))) :=
  Category.id_comp _

end Trail

def rotate (B : h.B.View) (A : h.A.View) (C : h.C.View)
    [CochainLower B] [CochainLower A] [CochainLower C] :
    h.up.F.boxAll.obj (h.ba.F.boxAll.obj B A) C ≅
      h.dn.F.boxAll.obj B (h.ac.F.boxAll.obj A C) :=
  h.rot.box B A C

@[reassoc]
lemma rotate_natural {B B' : h.B.View} {A A' : h.A.View} {C C' : h.C.View}
    [CochainLower B] [CochainLower A] [CochainLower C]
    [CochainLower B'] [CochainLower A'] [CochainLower C']
    (b : B ⟶ B') (a : A ⟶ A') (c : C ⟶ C') :
    h.up.F.boxAll.map (h.ba.F.boxAll.map b a) c ≫ (h.rotate ..).hom =
      (h.rotate ..).hom ≫ h.dn.F.boxAll.map b (h.ac.F.boxAll.map a c) :=
  h.rot.box_nat b a c

/-- A pointwise associativity problem. -/
structure Patch where
  B : h.B.View
  A : h.A.View
  C : h.C.View
  D : h.D.View
  E : h.E.View
  J : h.J.View
  ba : h.ba.F.boxAll.obj B A ≅ D
  ac : h.ac.F.boxAll.obj A C ≅ E
  up : h.up.F.boxAll.obj D C ≅ J
  dn : h.dn.F.boxAll.obj B E ≅ J
  [lb : CochainLower B]
  [la : CochainLower A]
  [lc : CochainLower C]


namespace Patch

open CategoryTheory.Category

attribute [instance] lb la lc

variable {h} (p q : h.Patch)

def left : h.up.F.boxAll.obj (h.ba.F.boxAll.obj p.B p.A) p.C ≅ p.J :=
  h.up.F.boxAll.iso p.ba (Iso.refl _) ≪≫ p.up

def right : h.up.F.boxAll.obj (h.ba.F.boxAll.obj p.B p.A) p.C ≅ p.J :=
  h.rotate .. ≪≫ h.dn.F.boxAll.iso (Iso.refl _) p.ac ≪≫ p.dn

def Coherent : Prop := p.left.hom = p.right.hom

def discrepancy : p.J ⟶ p.J := p.left.inv ≫ p.right.hom

lemma clean : p.discrepancy = 𝟙 _ ↔ p.Coherent := by
  rw [discrepancy, Coherent, Iso.inv_comp_eq, comp_id]
  exact eq_comm

@[reassoc]
lemma commutes (b : p.B ⟶ q.B) (a : p.A ⟶ q.A) (c : p.C ⟶ q.C)
    (d : p.D ⟶ q.D) (e : p.E ⟶ q.E) (j : p.J ⟶ q.J)
    (f : h.ba.F.boxAll.map b a ≫ q.ba.hom = p.ba.hom ≫ d)
    (g : h.ac.F.boxAll.map a c ≫ q.ac.hom = p.ac.hom ≫ e)
    (l : h.up.F.boxAll.map d c ≫ q.up.hom = p.up.hom ≫ j)
    (r : h.dn.F.boxAll.map b e ≫ q.dn.hom = p.dn.hom ≫ j) :
    p.discrepancy ≫ j = j ≫ q.discrepancy := by
  let i := h.up.F.boxAll.map (h.ba.F.boxAll.map b a) c
  have left : i ≫ q.left.hom = p.left.hom ≫ j := by
    simp only [i, Patch.left, Iso.trans_hom, BiAdd.iso_hom, Iso.refl_hom, assoc,
      ← l, BiAdd.comp_map_assoc, f, id_comp, comp_id]
  have right : i ≫ q.right.hom = p.right.hom ≫ j := by
    simp only [i, Patch.right, Iso.trans_hom, BiAdd.iso_hom, Iso.refl_hom, assoc,
      ← r, rotate_natural_assoc, BiAdd.comp_map_assoc, g, id_comp, comp_id]
  rw [discrepancy, discrepancy, assoc, Iso.inv_comp_eq, ← right, ← assoc p.left.hom,
    ← left, assoc, Iso.hom_inv_id_assoc]

end Patch

/-- Triple exterior product, with both bracketings. -/
structure Piece where
  B : T ⥤ h.B.Ch
  A : T ⥤ h.A.Ch
  C : T ⥤ h.C.Ch
  D : T ⥤ h.D.Ch
  E : T ⥤ h.E.Ch
  J : T ⥤ h.J.Ch
  ba : h.ba.split.Expo B A D
  ac : h.ac.split.Expo A C E
  up : h.up.split.Expo D C J
  dn : h.dn.split.Expo B E J
  lb : h.B.temp.Calm B
  la : h.A.temp.Calm A
  lc : h.C.temp.Calm C

namespace Piece

variable {h} (p q : h.Piece)

abbrev patch (t : h.Meet) : h.Patch where
  B := h.B.see.obj (p.B.obj t.b)
  A := h.A.see.obj (p.A.obj t.a)
  C := h.C.see.obj (p.C.obj t.c)
  D := h.D.see.obj (p.D.obj t.d)
  E := h.E.see.obj (p.E.obj t.e)
  J := h.J.see.obj (p.J.obj t.j)
  ba := h.ba.stamp p.ba t.ba
  ac := h.ac.stamp p.ac t.ac
  up := h.up.stamp p.up t.up
  dn := h.dn.stamp p.dn t.dn
  lb := h.B.lower (p.lb t.b)
  la := h.A.lower (p.la t.a)
  lc := h.C.lower (p.lc t.c)

variable (r : h.Trail)

def discrepancy : r.Q.u.obj p.J ⟶ r.Q.u.obj p.J where
  app t := (p.patch (r.meet t)).discrepancy
  naturality x y f := by
    rw [r.move]
    let s := r.meet x
    let t := r.meet y
    let b := homOfLE (h.ba.a.monotone' f.le)
    let a := homOfLE (h.ba.b.monotone' f.le)
    let c := homOfLE (h.ac.b.monotone' f.le)
    let d := homOfLE (h.ba.c.monotone' f.le)
    let e := homOfLE (h.ac.c.monotone' f.le)
    let j := homOfLE (r.j.monotone' f.le)
    exact ((p.patch s).commutes (p.patch t)
      (h.B.see.map (p.B.map b)) (h.A.see.map (p.A.map a)) (h.C.see.map (p.C.map c))
      (h.D.see.map (p.D.map d)) (h.E.see.map (p.E.map e)) (h.J.see.map (p.J.map j))
      (h.ba.forward.raw_nat p.ba s.ba t.ba f.le b a d)
      (h.ac.forward.raw_nat p.ac s.ac t.ac f.le a c e)
      (h.up.forward.raw_nat p.up s.up t.up j.le d c j)
      (h.dn.forward.raw_nat p.dn s.dn t.dn j.le b e j)).symm

lemma clean : p.discrepancy r = 𝟙 _ ↔ ∀ t, (p.patch (r.meet t)).Coherent :=
  ⟨fun k t => (Patch.clean _).mp (NatTrans.congr_app k t),
    fun k => by ext t : 2; exact (Patch.clean _).mpr (k t)⟩

lemma clean_zero (k : p.discrepancy r = 𝟙 _) : (p.patch 0).Coherent := by
  rw [← r.meet_zero]
  exact (p.clean r).mp k 0

lemma commutes
    (b : p.B ⟶ q.B) (a : p.A ⟶ q.A) (c : p.C ⟶ q.C)
    (d : p.D ⟶ q.D) (e : p.E ⟶ q.E) (j : p.J ⟶ q.J)
    (ba : p.ba.Square q.ba b a d) (ac : p.ac.Square q.ac a c e)
    (up : p.up.Square q.up d c j) (dn : p.dn.Square q.dn b e j) :
    p.discrepancy r ≫ r.Q.u.map j = r.Q.u.map j ≫ q.discrepancy r := by
  ext x : 2
  let t := r.meet x
  exact (p.patch t).commutes (q.patch t)
    (h.B.see.map (b.app t.b)) (h.A.see.map (a.app t.a)) (h.C.see.map (c.app t.c))
    (h.D.see.map (d.app t.d)) (h.E.see.map (e.app t.e)) (h.J.see.map (j.app t.j))
    (h.ba.forward.raw_square ba t.ba) (h.ac.forward.raw_square ac t.ac)
    (h.up.forward.raw_square up t.up) (h.dn.forward.raw_square dn t.dn)

end Piece

end Hall
end BSD.P4.Maneuver

end
end OAI.NumberTheory.BirchSwinnertonDyer
