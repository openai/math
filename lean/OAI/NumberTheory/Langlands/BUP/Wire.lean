module
public import OAI.NumberTheory.Langlands.BUP.Map
import OAI.NumberTheory.Langlands.DG.Exact

/-!
# Transporting wires
A pair of tests on a bounded ultraproduct are given as DMap's, each with a
via certificate. Between the induced ordinary functors there are realizations
of all (ordinary) arrows on the original tests. The comparisons on diagonal
input can be chosen common to **all** the arrows.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BUP

open CategoryTheory Limits DG

set_option backward.isDefEq.respectTransparency false in
private lemma descend {C D E : Type} [SmallCategory C] [SmallCategory D] [SmallCategory E]
    {F : C ⥤ D} {neg} (h : Fractions neg F)
    {G H : D ⥤ E} (g : F ⋙ G ⟶ F ⋙ H) :
    ∃ k : G ⟶ H, ∀ X, k.app (F.obj X) = g.app X := by
  have step {X Y} (f : F.obj X ⟶ F.obj Y) :
      G.map f ≫ g.app Y = g.app X ≫ H.map f := by
    obtain ⟨_,s,l,is,eq⟩ := h.roof f
    have a : G.map (F.map s) ≫ g.app X = g.app _ ≫ H.map (F.map s) := g.naturality s
    erw [← cancel_epi (G.map (F.map s)), ← Category.assoc, ← G.map_comp, eq,
      ← Category.assoc, a, Category.assoc, ← H.map_comp,eq]
    exact g.naturality l
  have := h.essSurj
  let e := F.objObjPreimageIso
  let k (X) := G.map (e X).inv ≫ g.app _ ≫ H.map (e X).hom
  have t {X Y} (f : F.obj X ⟶ Y) : G.map f ≫ k Y = g.app X ≫ H.map f := by
    unfold k
    erw [← Category.assoc, ← G.map_comp, ← Category.assoc, step,
      Category.assoc, ← H.map_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have n (X Y) (f : X ⟶ Y) : G.map f ≫ k Y = k X ≫ H.map f := by
    rw [← cancel_epi (G.map (e X).hom), ← Category.assoc, ← G.map_comp, t,
      ← Category.assoc, t, Category.assoc, H.map_comp]
  refine ⟨⟨k,n⟩, fun X => ?_⟩
  have z := t (𝟙 (F.obj X))
  rw [G.map_id,H.map_id, Category.id_comp] at z
  exact z.trans (Category.comp_id _)

variable {I : Type} {U : UFrame I}
  {C D : DGCat.{0}} [Stable C] [Stable D]
  (K : BUP U (fun _ => C)) (L : BUP U (fun _ => D))

variable {X : Type} [SmallCategory X]

/-- Ordinary witness of transportation. -/
structure Tube (f : I → (X ⥤ C.Obj)) (F : X ⥤ K.cat.Obj) where
  s : X ⥤ K.pre.Obj
  top : s ⋙ K.q.h ≅ F
  low : ∀ i, s ⋙ (K.eval i).h ≅ f i

abbrev Wires (f : C.Obj ⥤ D.Obj) (F : K.cat.Obj ⥤ L.cat.Obj) :=
  Nonempty (L.Tube (fun i => (K.eval i).h ⋙ f) (K.q.h ⋙ F))

abbrev rollTube (F : C.Obj ⥤ K.cat.Obj) := Nonempty (K.Tube (fun _ => 𝟭 _) F)

variable {K L}
open Functor

private theorem Exec.witness {Y : DGCat.{0}} {a : I → (Y ⟶ C)} {b : Y ⟶ K.cat}
    (h : K.Exec a b) {f F} (l : ∀ i, (a i).h ≅ f i) (t : b.h ≅ F) :
    Nonempty (K.Tube f F) := by
  obtain ⟨s,m,rfl⟩ := h
  exact ⟨⟨s.h, isoWhiskerLeft _ (DMap.hMk K.q).symm ≪≫
    (DMap.hComp s K.promote).symm ≪≫ t,
    fun i => isoWhiskerLeft _ (K.eval i).hArr.symm ≪≫
      (DMap.hComp s (K.small i)).symm ≪≫ eqToIso (congrArg DMap.h (m i)) ≪≫ l i⟩⟩

lemma Exec.rollTube {b : C ⟶ K.cat} (h : K.Exec (fun _ => 𝟙 _) b) :
    K.rollTube b.h := h.witness (fun _ => DMap.hId C) (Iso.refl _)

lemma Via.wires {a : C ⟶ D} {b : K.cat ⟶ L.cat} {f F}
    (h : K.Via L _root_.id (fun _ => a) b) (l : a.h ≅ f) (t : b.h ≅ F) :
    K.Wires L f F :=
  Exec.witness h
    (fun i => DMap.hComp (K.small i) a ≪≫ isoWhiskerRight (K.eval i).hArr _
      ≪≫ isoWhiskerLeft _ l)
    (DMap.hComp K.promote b ≪≫ isoWhiskerRight (DMap.hMk K.q) _ ≪≫ isoWhiskerLeft _ t)

namespace Tube


omit [Stable C] in
private lemma ext {x y : K.pre.Obj} {a b : x ⟶ y}
    (h : ∀ i, (K.eval i).h.map a = (K.eval i).h.map b) : a = b :=
  DGCat.pi_hom_ext (X := x.1) (Y := y.1) h

omit [Stable C] in
private lemma all {x y : K.pre.Obj}
    (f : ∀ i, (K.eval i).h.obj x ⟶ (K.eval i).h.obj y) :
    ∃ a : x ⟶ y, ∀ i, (K.eval i).h.map a = f i :=
  ⟨DGCat.piHom f, DGCat.proj_piHom f⟩

omit [Stable C] in
private lemma realize {F G : X ⥤ K.pre.Obj}
    (f : ∀ i, F ⋙ (K.eval i).h ⟶ G ⋙ (K.eval i).h) :
    ∃ a : F ⟶ G, ∀ i x, (K.eval i).h.map (a.app x) = (f i).app x := by
  have t (x) := all (x := F.obj x) (y := G.obj x) (fun i => (f i).app x)
  choose a ha using t
  refine ⟨⟨a,fun x y g => ext fun i => ?_⟩, fun i x => ha x i⟩
  rw [map_comp,map_comp,ha,ha]
  exact (f i).naturality g

omit [Stable C] in
private lemma realizeIso {F G : X ⥤ K.pre.Obj}
    (f : ∀ i, F ⋙ (K.eval i).h ≅ G ⋙ (K.eval i).h) :
    ∃ a : F ≅ G, ∀ i x, (K.eval i).h.map (a.hom.app x) = (f i).hom.app x := by
  obtain ⟨a,ha⟩ := realize (fun i => (f i).hom)
  obtain ⟨b,hb⟩ := realize (fun i => (f i).inv)
  refine ⟨⟨a,b,?_,?_⟩,ha⟩
  · ext x
    exact ext fun i => by
      rw [NatTrans.comp_app,map_comp,ha,hb,NatTrans.id_app,(K.eval i).h.map_id]
      exact ((f i).app x).hom_inv_id
  · ext x
    exact ext fun i => by
      rw [NatTrans.comp_app,map_comp,hb,ha,NatTrans.id_app,(K.eval i).h.map_id]
      exact ((f i).app x).inv_hom_id

attribute [local irreducible] DGCat.instCategoryObj

variable {f g : C.Obj ⥤ D.Obj} {F G : K.cat.Obj ⥤ L.cat.Obj}
  (p : L.Tube (fun i => (K.eval i).h ⋙ f) (K.q.h ⋙ F))
  (q : L.Tube (fun i => (K.eval i).h ⋙ g) (K.q.h ⋙ G))

/-- Lower triangle comparison. -/
private def source (i x) : (L.eval i).h.obj (p.s.obj x) ≅ f.obj ((K.eval i).h.obj x) :=
  (p.low i).app x

private def target (x) : L.q.h.obj (p.s.obj x) ≅ F.obj (K.q.h.obj x) :=
  p.top.app x

private theorem draw (v : K.Valid) (a : f ⟶ g) :
    ∃ (b : p.s ⟶ q.s) (A : F ⟶ G),
      (∀ i x, (L.eval i).h.map (b.app x) ≫ (source q i x).hom =
        (source p i x).hom ≫ a.app ((K.eval i).h.obj x)) ∧
      ∀ x, L.q.h.map (b.app x) ≫ (target q x).hom =
        (target p x).hom ≫ A.app (K.q.h.obj x) := by
  obtain ⟨b,hb⟩ := realize (fun i => (p.low i).hom ≫ whiskerLeft (K.eval i).h a ≫ (q.low i).inv)
  obtain ⟨A,hA⟩ := descend v.verdier.toFractions
    (p.top.inv ≫ whiskerRight b L.q.h ≫ q.top.hom)
  refine ⟨b,A,fun i x => ?_,fun x => ?_⟩
  · have t : (L.eval i).h.map (b.app x) =
        (source p i x).hom ≫ a.app _ ≫ (source q i x).inv := hb i x
    rw [t,Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  · have t : A.app (K.q.h.obj x) =
        (target p x).inv ≫ L.q.h.map (b.app x) ≫ (target q x).hom := hA x
    rw [t,Iso.hom_inv_id_assoc]

variable {J : C.Obj ⥤ K.cat.Obj} {H : D.Obj ⥤ L.cat.Obj}
  (l : K.Tube (fun _ => 𝟭 _) J) (m : L.Tube (fun _ => 𝟭 _) H)

private def l0 (i x) : (K.eval i).h.obj (l.s.obj x) ≅ x := (l.low i).app x
private def t0 (x) : K.q.h.obj (l.s.obj x) ≅ J.obj x := l.top.app x

private theorem diagonal :
    ∃ (k : ∀ x, p.s.obj (l.s.obj x) ⟶ m.s.obj (f.obj x)) (e : J ⋙ F ≅ f ⋙ H),
      (∀ i x, (L.eval i).h.map (k x) ≫ (l0 m i _).hom =
        (source p i (l.s.obj x)).hom ≫ f.map (l0 l i x).hom) ∧
      ∀ x, L.q.h.map (k x) ≫ (t0 m _).hom =
        (target p (l.s.obj x)).hom ≫ F.map (t0 l x).hom ≫ e.hom.app x := by
  let d (i) : (l.s ⋙ p.s) ⋙ (L.eval i).h ≅ (f ⋙ m.s) ⋙ (L.eval i).h :=
    isoWhiskerLeft l.s (p.low i) ≪≫ isoWhiskerRight (l.low i) f ≪≫
      (isoWhiskerLeft f (m.low i)).symm
  obtain ⟨k,hk⟩ := realizeIso d
  let e : J ⋙ F ≅ f ⋙ H :=
    isoWhiskerRight l.top.symm F ≪≫ isoWhiskerLeft l.s p.top.symm ≪≫
      isoWhiskerRight k L.q.h ≪≫ isoWhiskerLeft f m.top
  refine ⟨k.hom.app, e,fun i x => ?_,fun x => ?_⟩
  · have t : (L.eval i).h.map (k.hom.app x) =
        (source p i _).hom ≫ f.map (l0 l i x).hom ≫ (l0 m i _).inv :=
      hk i x
    erw [t,Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  · change _ = _ ≫ _ ≫ F.map (t0 l x).inv ≫
      (target p (l.s.obj x)).inv ≫ L.q.h.map (k.hom.app x) ≫ (t0 m _).hom
    erw [← Category.assoc (F.map _), ← F.map_comp, Iso.hom_inv_id,
      F.map_id,Category.id_comp,Iso.hom_inv_id_assoc]


private lemma nat_l (i) {x y} (a : x ⟶ y) :
    (L.eval i).h.map (m.s.map a) ≫ (l0 m i y).hom =
      (l0 m i x).hom ≫ a := (m.low i).hom.naturality a

private lemma nat_t {x y} (a : x ⟶ y) :
    L.q.h.map (m.s.map a) ≫ (t0 m y).hom =
      (t0 m x).hom ≫ H.map a := m.top.hom.naturality a

include l m p q
private theorem main (v : K.Valid) :
    ∃ (e : J ⋙ F ≅ f ⋙ H) (d : J ⋙ G ≅ g ⋙ H),
      ∀ (a : f ⟶ g), ∃ A : F ⟶ G,
        (∀ x, A.app (J.obj x) ≫ d.hom.app x = e.hom.app x ≫ H.map (a.app x)) ∧
        ∀ x : K.pre.Obj, (∀ i, a.app (x.1 i) = 0) → A.app (K.ob x) = 0 := by
  obtain ⟨c,e,cl,ct⟩ := diagonal p l m
  obtain ⟨j,d,jl,jt⟩ := diagonal q l m
  refine ⟨e,d,fun a => ?_⟩
  obtain ⟨b,A,bl,bt⟩ := draw p q v a
  refine ⟨A,fun x => ?_,?_⟩
  · have k : b.app (l.s.obj x) ≫ j x = c x ≫ m.s.map (a.app x) := by
      refine ext fun i => ?_
      rw [map_comp,map_comp, ← cancel_mono (l0 m i (g.obj x)).hom,
        Category.assoc,jl,← Category.assoc,bl,Category.assoc,
        ← a.naturality, Category.assoc _ ((L.eval i).h.map _), nat_l,
        ← Category.assoc, ← cl, Category.assoc]
    let a1 : F.obj (J.obj x) ⟶ H.obj (f.obj x) := e.hom.app x
    let a2 : G.obj (J.obj x) ⟶ H.obj (g.obj x) := d.hom.app x
    specialize ct x
    specialize jt x
    change _ = _ ≫ _ ≫ a1 at ct
    change _ = _ ≫ _ ≫ a2 at jt
    change _ ≫ a2 = a1 ≫ _
    rw [← cancel_epi (F.map (t0 l x).hom),
      ← Category.assoc, A.naturality, Category.assoc,
      ← cancel_epi (target p (l.s.obj x)).hom,
      ← Category.assoc, ← bt, Category.assoc,
      ← jt, ← Category.assoc, ← map_comp, k, map_comp,Category.assoc,
      nat_t, ← Category.assoc, ct, Category.assoc, Category.assoc]
  · intro x hx
    have z : b.app x = 0 := by
      refine ext fun i => ?_
      have t : a.app ((K.eval i).h.obj x) = 0 := hx i
      rw [← cancel_mono (source q i x).hom, bl,t, comp_zero,
        Functor.map_zero,zero_comp]
    change A.app (K.q.h.obj x) = 0
    rw [← cancel_epi (target p x).hom, ← bt,z,Functor.map_zero,zero_comp,comp_zero]

end Tube

theorem Wires.transmit {f g : C.Obj ⥤ D.Obj} {F G : K.cat.Obj ⥤ L.cat.Obj}
    {J : C.Obj ⥤ K.cat.Obj} {H : D.Obj ⥤ L.cat.Obj} (v : K.Valid)
    (l : K.rollTube J) (m : L.rollTube H)
    (p : K.Wires L f F) (q : K.Wires L g G) :
    ∃ (e : J ⋙ F ≅ f ⋙ H) (d : J ⋙ G ≅ g ⋙ H),
      ∀ (a : f ⟶ g), ∃ A : F ⟶ G,
        (∀ x, A.app (J.obj x) ≫ d.hom.app x = e.hom.app x ≫ H.map (a.app x)) ∧
        ∀ x : K.pre.Obj, (∀ i, a.app (x.1 i) = 0) → A.app (K.ob x) = 0 :=
  Tube.main p.some q.some l.some m.some v

end OAI.NumberTheory.Langlands.BUP
