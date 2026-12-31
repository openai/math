module

public import OAI.NumberTheory.Langlands.DG.Lax
public import OAI.NumberTheory.Langlands.DG.Strictify
import OAI.NumberTheory.Langlands.DG.HubSlice.HubBinary
import OAI.NumberTheory.Langlands.DG.Comma.CommaStable
import OAI.NumberTheory.Langlands.DG.CommaKernel
import OAI.NumberTheory.Langlands.DG.Fibration

/-!
# Constructing enhanced lax pullbacks

Strictify each leg and use the strict comma model. Transfer along
source-equivalences on every layer.
-/

namespace OAI.NumberTheory.Langlands.DG

open CategoryTheory Category

namespace IsLax

variable {A B C D : Type} [Category.{0} A] [Category.{0} B]
    [Category.{0} C] [Category.{0} D] {p : D ⥤ A} {q : D ⥤ B}

private lemma iso_transfer {f f' : A ⥤ C} {g g' : B ⥤ C}
    (a : f' ≅ f) (b : g' ≅ g)
    {r : ∀ X, f.obj (p.obj X) ⟶ g.obj (q.obj X)}
    (h : IsLax f g p q r) :
    IsLax f' g' p q (fun X => a.hom.app _ ≫ r X ≫ b.inv.app _) where
  iso := h.iso
  natural l := by
    rw [assoc, assoc, ← b.inv.naturality, a.hom.naturality_assoc,
      ← assoc (r _), h.natural, assoc]
  full i j c := h.full i j (by
    rw [assoc, assoc, ← b.inv.naturality, a.hom.naturality_assoc,
      cancel_epi, ← assoc, ← assoc (f.map i), cancel_mono] at c; exact c)
  essSurj e := by
    obtain ⟨X,i,j,t⟩ := h.essSurj (a.inv.app _ ≫ e ≫ b.hom.app _)
    refine ⟨X,i,j,?_⟩
    rw [assoc, assoc, ← b.inv.naturality, ← assoc (r X), t]
    simp

private lemma equiv_transfer {E E' : Type} [Category.{0} E] [Category.{0} E']
    {F : E ⥤ C} {G : E' ⥤ C}
    {u : A ⥤ E} {v : B ⥤ E'} [u.IsEquivalence] [v.IsEquivalence]
    {r : ∀ X, F.obj (u.obj (p.obj X)) ⟶ G.obj (v.obj (q.obj X))}
    (h : IsLax (u ⋙ F) (v ⋙ G) p q r) :
    IsLax F G (p ⋙ u) (q ⋙ v) r where
  natural l := h.natural l
  iso l i j := by
    change IsIso (u.map (p.map l)) at i
    change IsIso (v.map (q.map l)) at j
    exact h.iso _ (isIso_of_reflects_iso _ u) (isIso_of_reflects_iso _ v)
  full i j c := by
    obtain ⟨i,rfl⟩ := u.map_surjective i
    obtain ⟨j,rfl⟩ := v.map_surjective j
    obtain ⟨l,rfl,rfl⟩ := h.full i j c
    exact ⟨l,rfl,rfl⟩
  essSurj {x y} e := by
    let a := u.objObjPreimageIso x
    let b := v.objObjPreimageIso y
    obtain ⟨X,i,j,t⟩ := h.essSurj (F.map a.hom ≫ e ≫ G.map b.inv)
    refine ⟨X,u.mapIso i ≪≫ a,v.mapIso j ≪≫ b,?_⟩
    change r X ≫ G.map (v.map j.hom ≫ b.hom) = F.map (u.map i.hom ≫ a.hom) ≫ e
    erw [G.map_comp,F.map_comp,← assoc,t,assoc,assoc,assoc,← G.map_comp,
      Iso.inv_hom_id,G.map_id,comp_id,assoc]
    rfl

end IsLax

open HubSlice

-- Layer evaluation compares composites through a match.
set_option backward.isDefEq.lazyProjDelta false

variable {A B C D E E' : DGCat.{0}}

private def Panel (f : Fam A C) (g : Fam B C) (p : Fam D A) (q : Fam D B) : Prop :=
  ∃ r : ∀ k X, (f k).obj ((p k).obj X) ⟶ (g k).obj ((q k).obj X),
    (∀ k, IsLax (f k) (g k) (p k) (q k) (r k)) ∧ Coherent _ _ r

-- Separate the Step.act defeq from enhanced functor composition.
private lemma pull_coherent
    {a b : ∀ k, (layer D k).Obj → (layer C k).Obj}
    {h : ∀ k X, a k X ⟶ b k X} (t : Coherent a b h)
    {K L : Shape} (r : K.Hom L) (X : Diag L D) :
    Aligned (h (some K) ((r.pull _).obj X)) ((r.pull C).h.map (h (some L) X)) :=
  t _ _ (.pull r) X

private lemma to_lax {F : Enh A C} {G : Enh B C} {p : Enh D A} {q : Enh D B}
    [Stable D] (h : Panel (e F) (e G) (e p) (e q)) : Nonempty (Lax F G) := by
  obtain ⟨r,h,t⟩ := h
  exact ⟨⟨D,p,q,r none,h none,
    fun K => r (some K), fun K => h (some K),
    fun _ X j => (t _ _ (.vertex j) X).symm.eq, pull_coherent t⟩⟩

private lemma panel_transfer {F : Enh E C} {G : Enh E' C}
    {f : Fam A C} {g : Fam B C} {p : Strict D A} {q : Strict D B}
    [Stable D] (h : Panel f g (s p) (s q)) {u : Strict A E} {v : Strict B E'}
    (hu : ∀ k, (s u k).IsEquivalence)
    (hv : ∀ k, (s v k).IsEquivalence)
    (a : Linked (fun k => s u k ⋙ e F k) f)
    (b : Linked (fun k => s v k ⋙ e G k) g) :
    Nonempty (Lax F G) := by
  obtain ⟨a,α,_⟩ := a
  obtain ⟨b,_,β⟩ := b
  obtain ⟨r,h,t⟩ := h
  apply to_lax (p := (u.comp p).enh) (q := (v.comp q).enh)
  rw [e_enh,e_enh,s_comp,s_comp]
  exact ⟨_,fun k => ((h k).iso_transfer (a k) (b k)).equiv_transfer,
    (α.pre p).comp (t.comp (β.pre q))⟩

open Comma in
private lemma strict_panel (f : Strict A C) (g : Strict B C) :
    Panel (s f) (s g) (s (p f g)) (s (q f g)) := by
  refine ⟨commaEdge f g, ?_,commaCoherent f g⟩
  rintro (_|K)
  · exact (isComma f g).isLax
  · exact (isComma_post f g K).isLax

private lemma panel_strictify [StrictifyLaw] [Stable A] [Stable C] (F : Enh A C) :
    ∃ (B : DGCat.{0}) (_ : Stable B) (u : Strict B A) (f : Strict B C),
      (∀ k, (s u k).IsEquivalence) ∧ Linked (fun k => s u k ⋙ e F k) (s f) := by
  obtain ⟨B,u,f,st,hu,⟨a⟩⟩ := F.strictify
  refine ⟨B,st,u,f,?_,?_⟩
  · rintro (_|K)
    · exact hu.isEquivalence
    · exact (hu.post K).isEquivalence
  · rw [← e_enh, ← e_enh, ← e_comp]
    exact linked a

public theorem proveLaxLaw [StrictifyLaw] : LaxLaw where
  lax F G := by
    obtain ⟨_,_,_,f,u,a⟩ := panel_strictify F
    obtain ⟨_,_,_,g,v,b⟩ := panel_strictify G
    exact panel_transfer (strict_panel f g) u v a b

end OAI.NumberTheory.Langlands.DG
