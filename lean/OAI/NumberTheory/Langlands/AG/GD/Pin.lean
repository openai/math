module

public import OAI.NumberTheory.Langlands.AG.Twist
public import OAI.NumberTheory.Langlands.AG.GD.Effective
import OAI.NumberTheory.Langlands.AG.GD.Composition

/-! # Frames in groupoids with a pinned object -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.GD
open Space Gr

variable {k : Type} [CommRing k] {X : Space k} (G : GD X) (H : Space k) [Gr H]

structure Pin where
  x : pt k ⟶ X
  arrow : H ⟶ G.arr
  src {A} (g : H A) : G.src.app (arrow.app g) = x.app ⟨⟩
  tgt {A} (g : H A) : G.tgt.app (arrow.app g) = x.app ⟨⟩
  one {A} : arrow.app (1 : H A) = G.id.app (x.app ⟨⟩)
  mul {A} (g h : H A) : arrow.app (g*h) =
    G.comp (arrow.app h) (arrow.app g) (by rw [src,tgt])
  full {A} (a : G.arr A) : G.src.app a = x.app ⟨⟩ → G.tgt.app a = x.app ⟨⟩ →
    ∃! g, arrow.app g = a
  surj : ZarSurj (pb.fst G.tgt x ≫ G.src)

variable {G H} {A : CommAlgCat.{0} k}

lemma reassoc (a b c : G.arr A) (h i) :
    G.comp a (G.comp b c h) i =
      G.comp (G.comp a b (by rwa [G.src_comp] at i)) c (by rw [G.tgt_comp]; exact h) :=
  (G.assoc ..).symm

lemma unprepend (a b : G.arr A) (h i) :
    G.comp (G.inv.app a) (G.comp a b h) i = b :=
  (reassoc ..).trans ((G.comp_congr (h' := by simp [h]) (G.inv_comp ..) rfl).trans (G.id_comp ..))

lemma unprepend' (a b : G.arr A) (h i) :
    G.comp a (G.comp (G.inv.app a) b h) i = b := by
  have hh := h
  rw [G.tgt_inv] at hh
  exact (reassoc ..).trans ((G.comp_congr (h' := by simp [hh]) (G.comp_inv ..) rfl).trans (G.id_comp ..))

lemma append' (a b : G.arr A) (h i) :
    G.comp (G.comp a (G.inv.app b) h) b i = a := by
  have hh := h
  rw [G.src_inv] at hh
  exact (G.assoc ..).trans ((G.comp_congr (h' := by simp [hh]) rfl (G.inv_comp ..)).trans (G.comp_id ..))

namespace Pin

open Langlands

variable (P : G.Pin H)

abbrev F := pb G.tgt P.x
def π : P.F ⟶ X := pb.fst .. ≫ G.src

lemma ext {u v : P.F A} (e : u.val.1 = v.val.1) : u = v :=
  Subtype.ext (Prod.ext e rfl)

def ac : Ac H P.F where
  act g u := ⟨(G.comp u.val.1 (P.arrow.app g) (u.property.trans (P.src g).symm),⟨⟩),
    (G.tgt_comp ..).trans (P.tgt g)⟩
  one_act u := P.ext ((G.comp_congr rfl P.one).trans (G.comp_id _ _ (by rw [G.src_id]; exact u.property)))
  mul_act g h u := P.ext ((G.comp_congr (h' := by rw [G.src_comp,P.src]; exact u.property)
    rfl (P.mul g h)).trans (reassoc ..))
  natural _ _ _ := P.ext ((G.map_comp ..).trans (G.comp_congr rfl (P.arrow.naturality ..).symm))


lemma torsor : P.ac.IsTorsor P.π where
  inv _ _ _ := G.src_comp ..
  unique u v h := by
    have e : G.tgt.app (G.inv.app u.val.1) = G.src.app v.val.1 := (G.tgt_inv _).trans h
    obtain ⟨g,hg,hu⟩ := P.full (G.comp _ _ e)
      (by rw [G.src_comp,G.src_inv]; exact u.property)
      ((G.tgt_comp ..).trans v.property)
    refine ⟨g,P.ext ((G.comp_congr (h' := by simp) rfl hg).trans (unprepend' ..)),?_⟩
    rintro g' rfl
    exact hu g' (unprepend ..).symm
  surj := P.surj

variable {U S : Space k} (b : Ac H U) (u : U ⟶ S) (t : S ⟶ X)

/-- Lift of a torsor: equivariant frame for the family over S. -/
def Fits : Prop :=
  ∃ f : U ⟶ P.F, f ≫ P.π = u ≫ t ∧ b.Equivariant P.ac f

variable {b u t}

lemma twist [Zariski U] [ZariskiSep S] [ZariskiSep P.F]
    (hb : b.IsTorsor u) (ht : P.Fits b u t) :
    ∃ r, P.ac.IsTwist b P.π (pb.fst G.src t ≫ G.tgt) r := by
  obtain ⟨f,hf,ef⟩ := ht
  have sq := hb.isPullback P.torsor ef hf
  have src {A} (v : U A) : G.src.app (f.app v).val.1 = t.app (u.app v) :=
    congrArg (·.app v) hf
  let r : P.F ×ₛ U ⟶ pb G.src t := {
    app := fun z => ⟨(G.comp (f.app z.2).val.1 (G.inv.app z.1.val.1)
        (by rw [G.src_inv]; exact (f.app z.2).property.trans z.1.property.symm), u.app z.2),
      (G.src_comp ..).trans (src z.2)⟩
    naturality := fun φ z => Subtype.ext (Prod.ext
      ((G.map_comp ..).trans (G.comp_congr
        (congrArg (·.val.1) (f.naturality φ z.2).symm)
        (G.inv.naturality ..).symm)).symm (u.naturality ..)) }
  have tg {A} (a : P.F A) (v : U A) :
      G.tgt.app (r.app (a,v)).val.1 = G.src.app a.val.1 :=
    (G.tgt_comp ..).trans (G.tgt_inv ..)
  have cp {A} (a : P.F A) (v : U A) :
      G.comp _ _ (tg a v) = (f.app v).val.1 :=
    append' ..
  refine ⟨r,P.torsor,?_,isPullback_of_app (hom_ext (fun _ z => (tg z.1 z.2).symm)) ?_ ?_⟩
  · rintro A g ⟨a,v⟩
    refine Subtype.ext (Prod.ext ?_ (hb.inv g v))
    have h := (cp (P.ac.act g a) (b.act g v)).trans (congrArg (·.val.1) (ef g v))
    apply G.cancel_right (h.trans ?_) (i := (tg a v).trans (G.src_comp ..).symm)
    exact ((reassoc ..).trans (G.comp_congr (cp a v) rfl)).symm
  · rintro A ⟨a,v⟩ ⟨a',v'⟩ e h
    change a = a' at e
    subst a'
    refine Prod.ext rfl (sq.app_ext (P.ext ?_) (congrArg (·.val.2) h))
    exact (cp a v).symm.trans ((G.comp_congr (congrArg (·.val.1) h) rfl).trans (cp a v'))
  · intro A a z e
    have h : G.tgt.app z.val.1 = G.src.app a.val.1 := e.symm
    obtain ⟨v,ev,hv⟩ := sq.exists_app ⟨(G.comp _ _ h,⟨⟩),(G.tgt_comp ..).trans a.property⟩
      z.val.2 ((G.src_comp ..).trans z.property)
    exact ⟨(a,v),rfl,Subtype.ext (Prod.ext (G.cancel_right
      ((cp a v).trans (congrArg (·.val.1) ev))) hv)⟩



section

variable {K : Space k} [Gr K] {v : K ⟶ H} (hv : IsHom v) {a : Ac K U}
include hv

lemma fit_spec_along {p : ℕ} [Fact p.Prime] [ZeroCast k p] [PerfectRing k p] (eff : Effective p G)
    [PerfectLocal p U] [PerfectRing A p] {u : U ⟶ Spec A} (hb : a.IsTorsor u) :
    ∃ t, ∃ f : U ⟶ P.F, f ≫ P.π = u ≫ t ∧ a.Equivariant (P.ac.along hv) f := by
  choose diff hd uniq using fun {A} (x y : U A) e => hb.unique x y e
  let M : Map (pair u) G (toPt _ ≫ P.x) := {
    arr := {
      app := fun z => P.arrow.app (v.app (diff _ _ z.property))
      naturality := by
        intro A B φ z
        rw [← P.arrow.naturality, ← v.naturality]
        congr 1
        refine congrArg _ (uniq _ _ _ _ ?_).symm
        exact (a.natural ..).symm.trans (congrArg (U.map φ) (hd ..)) }
    src := fun _ => P.src _
    tgt := fun _ => P.tgt _
    comp := by
      rintro A ⟨⟨x,y⟩,h⟩ ⟨⟨y',z⟩,g⟩ e
      change y = y' at e
      subst y'
      symm
      refine (P.mul _ _).symm.trans (congrArg _ ?_)
      rw [← hv.mul]
      refine congrArg _ (uniq _ _ _ _ ?_)
      exact (a.mul_act ..).trans ((congrArg _ (hd x y h)).trans (hd y z g)) }
  obtain ⟨t,⟨C⟩⟩ := eff hb.surj M
  refine ⟨t, pb.lift (C.arr ≫ G.inv) (toPt _)
    (hom_ext fun _ x => (G.tgt_inv ..).trans (C.edge x).src),
    hom_ext (fun _ x => (G.src_inv ..).trans (C.edge x).tgt),?_⟩
  intro A g x
  have e := C.comp x (a.act g x) (hb.inv g x).symm
  have d := uniq x (a.act g x) (hb.inv g x).symm g rfl
  apply P.ext
  let y := a.act g x
  have ey : G.tgt.app (P.arrow.app (v.app g)) = G.src.app (C.arr.app y) :=
    (P.tgt _).trans (C.edge y).src.symm
  have ex : G.tgt.app (G.inv.app (C.arr.app x)) = G.src.app (P.arrow.app (v.app g)) :=
    (G.tgt_inv _).trans ((C.edge x).src.trans (P.src _).symm)
  have id : G.id.app (G.tgt.app (C.arr.app y)) = G.id.app (G.tgt.app (C.arr.app x)) := by
    rw [(C.edge y).tgt,(C.edge x).tgt,hb.inv g x]
  change G.inv.app (C.arr.app y) = G.comp _ _ ex
  apply G.cancel_right ((G.inv_comp _ (by simp)).trans (id.trans ?_)) (i := (G.tgt_comp ..).trans ey)
  symm
  exact (G.assoc ..).trans ((G.comp_congr rfl ((G.comp_congr (congrArg _ (congrArg v.app d)) rfl).trans e)).trans
    (G.inv_comp _ (by simp)))

lemma fit_aff_along {p : ℕ} [Fact p.Prime] [ZeroCast k p] [PerfectRing k p] (eff : Effective p G)
    [PerfectLocal p U] [PerfectRing A p] (i : Spec A ≅ S) (hb : a.IsTorsor u) :
    ∃ t, ∃ f : U ⟶ P.F, f ≫ P.π = u ≫ t ∧ a.Equivariant (P.ac.along hv) f := by
  have hb' : a.IsTorsor (u ≫ i.inv) := {
    inv := fun _ g x => congrArg i.inv.app (hb.inv g x)
    unique := fun x y e => hb.unique x y (by
      have w := congrArg i.hom.app e
      change (u ≫ i.inv ≫ i.hom).app x = (u ≫ i.inv ≫ i.hom).app y at w
      rwa [i.inv_hom_id, Category.comp_id] at w)
    surj := hb.surj.comp (fun _ x => ZLocal.of_forall fun φ =>
      ⟨i.hom.app _, congrArg (·.app ((Spec A).map φ x)) i.hom_inv_id⟩) }
  obtain ⟨t,f,e,h⟩ := P.fit_spec_along (A := A) (U := U) (p := p) hv @eff hb'
  exact ⟨i.inv ≫ t,f,e,h⟩

end

lemma fit_spec {p : ℕ} [Fact p.Prime] [ZeroCast k p] [PerfectRing k p] (eff : Effective p G)
    [PerfectLocal p U] [PerfectRing A p] {u : U ⟶ Spec A} (hb : b.IsTorsor u) :
    ∃ t, P.Fits b u t := by
  exact P.fit_spec_along (IsHom.id H) @eff hb

lemma fit_aff {p : ℕ} [Fact p.Prime] [ZeroCast k p] [PerfectRing k p] (eff : Effective p G)
    [PerfectLocal p U] [PerfectRing A p] (i : Spec A ≅ S) (hb : b.IsTorsor u) :
    ∃ t, P.Fits b u t := by
  exact P.fit_aff_along (IsHom.id H) @eff i hb

end Pin
end OAI.NumberTheory.Langlands.AG.GD
