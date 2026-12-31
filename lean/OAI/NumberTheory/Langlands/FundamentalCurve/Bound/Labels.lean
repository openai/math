module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Quay
public import OAI.NumberTheory.Langlands.FundamentalCurve.Bound.Pro
public import OAI.NumberTheory.Langlands.FundamentalCurve.Bound.Steady
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.StageSheaf
import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Quay.Plant

/-!
Stage objects (in particular the two legs) match along inclusion.
Also: Refines for unary quotient.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Bound
open CategoryTheory Sites

open Opposite Function

variable {k Z : Type} [CommRing k] [Group Z] {s : Size}

section
variable {D : Display k} [IsSite D]

abbrev snip (s : Size) : D.Psh ⥤ (small s D).Sh :=
  (Functor.whiskeringLeft _ _ _).obj (send s D).functor.op ⋙ presheafToSheaf _ _

def mateIso (s : Size) :
    presheafToSheaf (small s D).J (Type 1) ⋙ includeSheaf s D ≅
      spread s D ⋙ presheafToSheaf D.J _ :=
  Adjunction.leftAdjointUniq
    ((sheafificationAdjunction _ _).comp (adj s D))
    (((send s D).functor.op.lanAdjunction _).comp (sheafificationAdjunction _ _))

/-- Canonical comparison, exhibiting sheafification from bounded labels.
Its naturality centers all maps of presentations at once. -/
def snipMap (s : Size) :
    snip s ⋙ includeSheaf s D ⟶ presheafToSheaf D.J _ :=
  let A := (send s D).functor.op.lanAdjunction (Type 1)
  Functor.whiskerLeft ((Functor.whiskeringLeft _ _ _).obj (send s D).functor.op)
    (mateIso s).hom ≫ Functor.whiskerRight A.counit (presheafToSheaf D.J _)

lemma snipMap_iso {P : D.Psh} (h : IsIso (counit s P)) :
    IsIso ((snipMap s).app P) :=
  ((mateIso s).app (narrow s P) ≪≫
    (presheafToSheaf D.J _).mapIso (asIso (counit s P))).isIso_hom

end

open Steady Context
variable {F : Frame k Z}

lemma spread_frame [F.Vertical] (h : Steady s F) (P : F.site.Psh)
    (mark : ∀ {X} (M : Mark s X), Bijective (P.map M.f.op)) :
    IsIso (counit s P) := by
  rw [NatTrans.isIso_iff_isIso_app]
  rintro ⟨X⟩
  rw [isIso_iff_bijective]
  constructor
  · intro x y w
    obtain ⟨A,a,x,rfl⟩ := germ_surj _ x
    obtain ⟨B,b,y,rfl⟩ := germ_surj _ y
    obtain ⟨M,u,v,rfl,rfl⟩ := h.pair a b A.data.property B.data.property
    let Y := cut M.test M.ok
    have e : P.map u.op x = P.map v.op y := by
      apply (mark M).1
      erw [counit_germ,counit_germ,op_comp,op_comp,Functor.map_comp_apply,Functor.map_comp_apply]
        at w
      exact w
    exact ((germ_move _ M.f (show Y ⟶ A from u) x).trans (congrArg _ e)).trans
      (germ_move _ M.f (show Y ⟶ B from v) y).symm
  · intro x
    obtain ⟨M⟩ := h.start X
    obtain ⟨y,rfl⟩ := (mark M).2 x
    exact ⟨_, counit_germ P (A := cut M.test M.ok) M.f y⟩

variable {X : F.site.Test} (M : Mark s X)

lemma reflect_contact (i j : Label (F.idx X)) (h : F.Contact X i j) :
    F.Contact M.test i j := by
  have eq : F.contactIdeal X (Subst.pull (𝟙 (F.idx X)) i) (Subst.pull (𝟙 (F.idx X)) j) =
      (F.contactIdeal M.test i j).map (coeff (baseMap M.f)) :=
    F.contactIdeal_pull M.f i j
  unfold Frame.Contact at *
  rw [id_pull,id_pull,h] at eq
  have st : Stretch (baseMap M.f) := M.base.symm ▸ M.stretch
  refine bot_unique (fun x hx => ?_)
  have z := Ideal.mem_map_of_mem (coeff (baseMap M.f)) hx
  rw [← eq] at z
  change x = 0
  apply st.injective
  rw [map_zero]
  exact z

lemma reflect_rel (i j : Label (F.idx X)) (h : F.Rel X i j) : F.Rel M.test i j := by
  induction h with
  | rel _ _ h =>
    obtain ⟨z,w⟩ := h
    exact .rel _ _ ⟨z,reflect_contact M _ _ w⟩
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ a b => exact .trans _ _ _ a b

variable (sep : Bool) (c : Context Z)

private abbrev label (X : F.site.Test) (a : F.idx X ⟶ c) :
    (F.space sep c).quot.obj (op X) := Quotient.mk _ (.up a)

private lemma label_move (a : F.idx X ⟶ c) :
    (F.space sep c).quot.map M.f.op (label sep c M.test a) = label sep c X a :=
  congrArg (label sep c X) (Category.id_comp a)

lemma label_bij : Bijective ((F.space sep c).quot.map M.f.op) := by
  constructor
  · intro x y e
    obtain ⟨⟨a⟩,rfl⟩ := Quotient.exists_rep x
    obtain ⟨⟨b⟩,rfl⟩ := Quotient.exists_rep y
    have w : F.Agree sep X a b := Quotient.exact
      (((label_move M sep c a).symm.trans e).trans (label_move M sep c b))
    apply Quotient.sound
    change F.Agree sep M.test a b
    cases sep
    · exact w
    · exact fun j => reflect_rel M _ _ (w j)
  · intro x
    obtain ⟨⟨a⟩,rfl⟩ := Quotient.exists_rep x
    exact ⟨_,label_move M sep c a⟩

/-- The label presheaf, raw or separated, at any context: the bounded
construction (narrow first, then sheafify there) recovers exactly the
same object via inclusion, naturally. -/
theorem stage_iso [F.Vertical] (h : Steady s F) :
    IsIso ((snipMap s).app (F.space sep c).quot) :=
  snipMap_iso (spread_frame h _ (fun M => label_bij M sep c))

end OAI.NumberTheory.Langlands.FundamentalCurve.Bound

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Bound
open CategoryTheory Sites Ambient

variable {k Z : Type} [Field k] [Group Z] {F : Frame k Z} [Quay F] {s : Size}

abbrev remount {X} (M : Steady.Mark s ((Quay.plant F).obj X)) :
    (Quay.deck F).quot.Test :=
  (Quay.deck F).incl.obj M.dst

/-- Refinement on the unary quotient site. -/
theorem deck_refines (h : Steady s F) : Refines s (Quay.deck F).quot := by
  let p := Quay.plant F
  have ff {X Y} : Function.Bijective (p.map (X := X) (Y := Y)) := Stem.ff
  exact {
    hit X := by
      obtain ⟨M⟩ := h.start (p.obj X)
      obtain ⟨a,_⟩ := (ff (X := X) (Y := remount M)).2 M.f
      exact ⟨_,a,M.ok⟩
    pair {X A B} a b ha hb := by
      obtain ⟨M,u,v,g,k⟩ := h.pair (p.map a) (p.map b) ha hb
      obtain ⟨c,e⟩ := (ff (X := X) (Y := remount M)).2 M.f
      obtain ⟨u,rfl⟩ := (ff (X := remount M) (Y := A)).2 u
      obtain ⟨v,rfl⟩ := (ff (X := remount M) (Y := B)).2 v
      exact ⟨_,c,u,v,M.ok,ff.1 (by rw [DisplayMap.map_comp,e]; exact g),
        ff.1 (by rw [DisplayMap.map_comp,e]; exact k)⟩
    eq {X A B} a f g ha hb e := by
      obtain ⟨M,u,j,k⟩ := h.eq (p.map a) (p.map f) (p.map g) ha hb
        (by rw [← DisplayMap.map_comp, ← DisplayMap.map_comp,e])
      obtain ⟨c,v⟩ := (ff (X := X) (Y := remount M)).2 M.f
      obtain ⟨u,rfl⟩ := (ff (X := remount M) (Y := A)).2 u
      exact ⟨_,c,u,M.ok,ff.1 (by rw [DisplayMap.map_comp,v]; exact j),
        ff.1 (by rw [DisplayMap.map_comp,DisplayMap.map_comp]; exact k)⟩
  }

end OAI.NumberTheory.Langlands.FundamentalCurve.Bound
