module

public import OAI.NumberTheory.BSD.C06.Lex.LaxBasic
public import OAI.NumberTheory.BSD.C06.Lex.WidthGrid
import OAI.NumberTheory.BSD.AG.Pos.Koszul
import OAI.NumberTheory.BSD.C06.Lex.Biprod
import OAI.NumberTheory.BSD.Cat.Mat.Link
import OAI.NumberTheory.BSD.Cat.ExactIso

/-!
# Criterion for lexification by probe cogeneration and sites

* Existence if the composite admits a lex extension from some
  cogenerators; unit bijective there.
* Existence from the pencil criterion on a site.
* For `Respectful` push, good lexification when there is a site of
  acyclics. By embedding into probes we recover injectivity
  everywhere, and bijectivity on acyclics.
* Thus on widths with `HasGood` we get `GoodLexification`,
  `Respectful.good_lexify`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.LexMod
open AG ShaFiniteness ShaFiniteness.Stage Function

variable {S : LexChart} {C D : Stage}
variable {P : AddFun C D} {F : LexMod S C} {G : LexMod S D}

private lemma transfer {X Y X' Y' : C.Obj} {f : X ⟶ₒ Y} {f' : X' ⟶ₒ Y'}
    {e : X ≅ₒ X'} {d : Y ≅ₒ Y'}
    (h : d.hom.comp f = f'.comp e.hom) :
    (P.mapIso d).hom.comp (P.map f) = (P.map f').comp (P.mapIso e).hom :=
  (P.map_comp ..).symm.trans ((congrArg P.map h).trans (P.map_comp ..))

namespace Respectful

theorem ofVB
    (hi : ∀ {U V} {f : U ⟶ᵥ V}, f.Inj → Injective (P.map (F.hom f)))
    (hs : ∀ {U V W}, F.Acyclic U → ∀ {f : U ⟶ᵥ V} {g : V ⟶ᵥ W}, VB.SES f g →
      (P.map (F.hom f)).Short (P.map (F.hom g))) : F.Respectful P := by
  let e (U : S.Obj) := P.mapIso (F.toVB U)
  have h (U V : S.Obj) (f : U.vb ⟶ᵥ V.vb) :
      (e V).hom.comp (P.map (F.map U V f)) = (P.map (F.hom f)).comp (e U).hom :=
    transfer (Obj.Hom.ext (F.toVB_map U V f))
  exact {
    injective := fun U V f hf =>
      (Obj.Hom.injective_iff_of_iso _ _ (h U V f)).mpr (hi hf)
    short := fun U V W a f g s =>
      (Obj.Hom.short_iff_of_iso _ _ _ (h U V f) (h V W g)).mpr (hs a s) }

private lemma prod_short {A B B' C' : C.Obj}
    {u : A ⟶ₒ B} {v : A ⟶ₒ B'} {w : B ⟶ₒ C'} {x : B' ⟶ₒ C'}
    (h : (P.map (u.prod v)).Short (P.map (w.desc x))) :
    ((P.map u).prod (P.map v)).Short ((P.map w).desc (P.map x)) :=
  h.transport _ _ _
    ((AddFun.Link.relHom_iff ..).mp ((P.root_rel_map u).prod (P.root_rel_map v)))
    ((AddFun.Link.relHom_iff ..).mp ((P.root_rel_map w).desc (P.root_rel_map x)))

theorem prod_ses (h : F.Respectful P) (U V W Z : S.Obj) (a : F.Acyclic U.vb)
    {u : U.vb ⟶ᵥ V.vb} {v : U.vb ⟶ᵥ W.vb} {w : V.vb ⟶ᵥ Z.vb} {x : W.vb ⟶ᵥ Z.vb}
    (s : VB.SES (u.prod v) (w.coprod x)) :
    ((P.map (F.map U V u)).prod (P.map (F.map U W v))).Short
      ((P.map (F.map V Z w)).desc (P.map (F.map W Z x))) :=
  prod_short <| (h.short U (.ofVB _) Z a s).transport
    (P.mapIso (.refl _)) (P.mapIso (F.prodObjIso V W)) (P.mapIso (.refl _))
    (transfer (F.prodObjIso_comp_map_prod V W U u v)) (transfer (F.map_coprod V W Z w x))

end Respectful

namespace LaxMap

variable (l : LaxMap P F G)

theorem pi {ι : Type} [Fintype ι] [DecidableEq ι] (U : ι → S.Obj)
    (hb : ∀ i, Bijective (l.app (U i))) :
    Bijective (l.on (VB.pi fun i => (U i).vb)) := by
  let e := (P.mapIso (F.piObjIso U)).trans (P.piIso _)
  have he (x : P.obj (F.on (VB.pi fun i => (U i).vb))) (i : ι) :
      G.piObjIso U (l.on _ x) i = l.app (U i) (e x i) := by
    have eq : P.map (F.map (.ofVB _) (U i) (VB.proj (fun j => (U j).vb) i)) x = e x i :=
      DFunLike.congr_fun (P.map_comp (Obj.eval _ i) (F.piObjIso U).hom) x
    rw [←eq]
    exact (l.naturality_apply ..).symm
  constructor
  · intro x y h
    apply e.injective
    funext i
    apply (hb i).injective
    rw [←he, ←he, h]
  · intro y
    choose x hx using fun i => (hb i).surjective (G.piObjIso U y i)
    refine ⟨e.symm x, (G.piObjIso U).injective ?_⟩
    funext i
    rw [he, e.apply_symm_apply, hx]

theorem injective_of_inj (U V : S.Obj) {f : U.vb ⟶ᵥ V.vb}
    (h : Injective (P.map (F.map U V f))) (hv : Injective (l.app V)) :
    Injective (l.app U) :=
  fun _ _ e => h (hv (by rw [l.naturality_apply, l.naturality_apply, e]))

theorem bijective_of_ses (U V W : S.Obj) {f : U.vb ⟶ᵥ V.vb} {g : V.vb ⟶ᵥ W.vb}
    (s : VB.SES f g)
    (e : (P.map (F.map U V f)).LExact (P.map (F.map V W g)))
    (hv : Bijective (l.app V)) (hw : Injective (l.app W)) : Bijective (l.app U) := by
  refine ⟨l.injective_of_inj U V e.1 hv.injective, ?_⟩
  have t := G.map_ses U V W s
  intro y
  obtain ⟨z,hz⟩ := hv.surjective (G.map U V f y)
  have hz' : P.map (F.map V W g) z = 0 := hw (by
    rw [l.naturality_apply, hz, _root_.map_zero]
    exact (Obj.Hom.exact_iff.mp t.2 _).mp ⟨_,rfl⟩)
  obtain ⟨x,rfl⟩ := (Obj.Hom.exact_iff.mp e.2 z).mpr hz'
  exact ⟨x,t.1 ((l.naturality_apply U V f x).symm.trans hz)⟩

variable {I : Type*} (U : I → S.Obj) (h : Cogen U) (hp : F.Respectful P)
variable (hb : ∀ i, Bijective (l.app (U i)))
include h hp hb

theorem injective_of_cogen (V : S.Obj) : Injective (l.app V) := by
  obtain ⟨i,n,f,hf⟩ := h V.vb
  exact l.injective_of_inj V (.ofVB _) (hp.injective _ _ hf)
    (l.pi (fun _ : Fin n => U i) (fun _ => hb i)).injective

theorem bijective_of_cogen [LexCogenAPI]
    (V : S.Obj) (a : F.Acyclic V.vb) : Bijective (l.app V) := by
  obtain ⟨i,n,f,hf⟩ := h V.vb
  obtain ⟨Z,g,s⟩ := LexCogenAPI.cokernel hf
  have q := hp.short V (.ofVB _) (.ofVB Z) a s
  exact l.bijective_of_ses V (.ofVB _) (.ofVB Z) s ⟨q.1,q.2.1⟩
    (l.pi (fun _ : Fin n => U i) (fun _ => hb i))
    (l.injective_of_cogen U h hp hb _)

end LaxMap

section cogen

variable {I : Type*} (U : I → S.Obj)

namespace LaxMap

def data (l : LaxMap P F G) : (F.data.push P).Hom G.data :=
  ⟨l.app, l.naturality⟩

def ofData (l : (F.data.push P).Hom G.data) : LaxMap P F G :=
  ⟨l.app, l.naturality⟩

def restrict (l : LaxMap P F G) :
    ((F.restrict U).push P).Hom (G.restrict U) :=
  l.data.restrict U

theorem restrict_app (l : LaxMap P F G) (i) :
    (l.restrict U).app i = l.app (U i) := rfl

def restrictIso (l : LaxMap P F G) (hb : ∀ i, Bijective (l.app (U i))) :
    ((F.restrict U).push P).Iso (G.restrict U) :=
  (l.restrict U).iso hb

end LaxMap

variable [LexCogenAPI] (h : Cogen U)
include h

theorem bijective_restrict_laxMap :
    Bijective (fun l : LaxMap P F G => l.restrict U) := by
  let e : LaxMap P F G ≃ (F.data.push P).Hom G.data :=
    ⟨LaxMap.data, LaxMap.ofData, fun _ => rfl, fun _ => rfl⟩
  exact (bijective_restrict_data U h).comp e.bijective

theorem LaxMap.cogen_ext {l m : LaxMap P F G}
    (he : ∀ i, l.app (U i) = m.app (U i)) : l = m :=
  (bijective_restrict_laxMap U h).injective (SecData.Hom.ext he)

/-- Universal iff bijective on a cogenerating family admitting an extension:
here the implication not needing prior existence of the extension. -/
theorem LaxMap.universal_of_cogen (l : LaxMap P F G)
    (hb : ∀ i, Bijective (l.app (U i))) : l.Universal := by
  intro H
  constructor
  · intro a b k
    refine Hom.cogen_ext U h fun i => ?_
    exact (Obj.Hom.cancel_right (hb i).surjective).mp (congrArg (·.app (U i)) k)
  · intro m
    let e := l.restrictIso U hb
    let b := (m.restrict U).comp e.symm.hom
    refine ⟨extendHom U h b, cogen_ext U h fun i => ?_⟩
    change ((extendHom U h b).app (U i)).comp (e.app i).hom = (m.restrict U).app i
    rw [extendHom_app]
    simp [b, Obj.Hom.assoc]

theorem lexifies_of_cogen
    (e : ((F.restrict U).push P).Iso (G.restrict U)) :
    F.Lexifies P ∧ ∀ i, Bijective ((F.lexUnit P).app (U i)) := by
  obtain ⟨l, hl⟩ := (bijective_restrict_laxMap U h).surjective e.hom
  change l.restrict U = e.hom at hl
  have hb (i) : Bijective (l.app (U i)) := by
    rw [← l.restrict_app U i, hl]; exact (e.app i).bijective
  have hu := l.universal_of_cogen U h hb
  refine ⟨hu.lexifies, fun i => ?_⟩
  rw [← hu.iso_app hu.lexifies.universal (U i)]
  exact ((hu.iso hu.lexifies.universal).app (U i)).bijective.comp (hb i)

end cogen

section site

variable {I R : Type} (U : I → S.Obj)
variable {L : I → AG.Line S.X} {s : AG.Line.Setup S.X R}
variable (hs : s.IsSite L) (e : ∀ i, (L i).vb ≃ᵥ (U i).vb)
include hs e

theorem Respectful.pencilFull (h : F.Respectful P)
    (a : ∀ i, F.Acyclic (U i).vb) :
    ((F.restrict U).push P).PencilFull s := by
  intro i r
  obtain ⟨j, ⟨u⟩⟩ := step_of_stable U hs.toStable e i r
  obtain ⟨k, ⟨v⟩⟩ := step_of_stable U hs.toStable e j r
  have g := h.prod_ses _ _ _ _ (a i) ((s.pen r).ses_link u v)
  rw [F.map_neg, P.map_neg] at g
  exact ⟨j,k,u,v,g⟩

variable [LexCogenAPI] [LexSiteAPI]

theorem lexifies_of_pencilLex (h : ((F.restrict U).push P).PencilLex s) :
    F.Lexifies P ∧ ∀ i, Bijective ((F.lexUnit P).app (U i)) := by
  obtain ⟨G, ⟨d⟩⟩ := exists_of_pencilLex U hs e h
  exact lexifies_of_cogen U (cogen_of_site U hs e) d.symm

theorem acyclic_lexify_of_pencilFull (h : ((F.restrict U).push P).PencilFull s) (i) :
    (F.lexify P).Acyclic (U i).vb := by
  have hb := (lexifies_of_pencilLex U hs e h.pencilLex).2
  exact (F.lexify P).acyclic_of_pencilFull U hs e
    (h.iso ((F.lexUnit P).restrictIso U hb)) i

theorem Respectful.goodLexification_of_site (h : F.Respectful P)
    (a : ∀ i, F.Acyclic (U i).vb) :
    F.GoodLexification P := by
  have hc := cogen_of_site U hs e
  obtain ⟨hl,hb⟩ := lexifies_of_pencilLex U hs e (h.pencilFull U hs e a).pencilLex
  exact ⟨hl, (F.lexUnit P).injective_of_cogen U hc h hb,
    (F.lexUnit P).bijective_of_cogen U hc h hb⟩

end site

end OAI.NumberTheory.BSD.LexMod

namespace OAI.NumberTheory.BSD.LexMod.Respectful
open AG ShaFiniteness ShaFiniteness.Stage RankCircuits.EC

variable [LexCogenAPI] [LexSiteAPI] [stage.GradeAPI] [stage.SetupAPI]
variable {E : Geo} {J : Scope} {C D : Stage}
variable {F : LexMod (widthChart E J) C} {P : AddFun C D}

theorem goodLexification (h : F.Respectful P) (a : F.HasGood) :
    F.GoodLexification P := by
  let U (x : {W // F.Good W}) := widthTag E J x.val
  exact h.goodLexification_of_site U (a.isGrid.site_tagLine E) (fun _ => .refl _)
    (fun x => x.property.isAcyclic)

theorem good_lexify (h : F.Respectful P) {W : Width} (a : F.Good W) :
    (F.lexify P).Good W := by
  let U (x : {W // F.Good W}) := widthTag E J x.val
  have hs := a.hasGood.isGrid.site_tagLine E
  have k := h.pencilFull U hs (fun _ => .refl _) (fun x => x.property.isAcyclic)
  exact ⟨a.valid, fun d =>
    acyclic_lexify_of_pencilFull U hs (fun _ => .refl _) k ⟨_, a.add_diag d⟩⟩

theorem hasGood_lexify (h : F.Respectful P) (a : F.HasGood) :
    (F.lexify P).HasGood := by
  obtain ⟨_,a⟩ := a
  exact (h.good_lexify a).hasGood

theorem goodPD_lexify (h : F.Respectful P) (a : F.GoodPD) :
    (F.lexify P).GoodPD :=
  fun W hw hp => h.good_lexify (a W hw hp)

end OAI.NumberTheory.BSD.LexMod.Respectful
