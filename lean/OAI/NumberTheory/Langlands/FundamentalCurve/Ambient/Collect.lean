module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Lens
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.SitesView

/-!
Colimit presentations along dense views.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ambient

open CategoryTheory
open Sites

variable {C : Type 2} [Category.{1} C]
variable {I : Type 1} [SmallCategory I]
variable {A B : C}

/-- Unbundled colimit cocone. -/
structure Collect (a : I ⥤ C) (t : ∀ i, a.obj i ⟶ A) : Prop where
  natural {i j} (f : i ⟶ j) : a.map f ≫ t j = t i
  ext {W : C} {f g : A ⟶ W} : (∀ i, t i ≫ f = t i ≫ g) → f = g
  desc {W : C} (v : ∀ i, a.obj i ⟶ W) :
    (∀ {i j} (f : i ⟶ j), a.map f ≫ v j = v i) → ∃ g : A ⟶ W, ∀ i, t i ≫ g = v i

namespace Collect

variable {a b : I ⥤ C} {t : ∀ i, a.obj i ⟶ A} {s : ∀ i, b.obj i ⟶ B}

lemma transport (h : Collect a t) (e : ∀ i, a.obj i ≅ b.obj i)
    (he : ∀ {i j} (f : i ⟶ j), a.map f ≫ (e j).hom = (e i).hom ≫ b.map f)
    (s : ∀ i, b.obj i ⟶ A) (hs : ∀ i, (e i).hom ≫ s i = t i) :
    Collect b s where
  natural f := by
    rw [← cancel_epi (e _).hom, hs, ← Category.assoc, ← he, Category.assoc, hs]
    exact h.natural f
  ext hf := h.ext (by intro i; rw [← hs,Category.assoc,Category.assoc,hf])

  desc v hv := by
    obtain ⟨g,hg⟩ := h.desc (fun i => (e i).hom ≫ v i)
      (fun f => by rw [← Category.assoc,he,Category.assoc,hv])
    exact ⟨g,fun i => by rw [← cancel_epi (e i).hom, ← Category.assoc, hs, hg]⟩

lemma iso (h : Collect a t) (k : Collect b s) (e : ∀ i, a.obj i ≅ b.obj i)
    (he : ∀ {i j} (f : i ⟶ j), a.map f ≫ (e j).hom = (e i).hom ≫ b.map f) :
    ∃ v : A ≅ B, ∀ i, t i ≫ v.hom = (e i).hom ≫ s i := by
  have l := h.transport e he (fun i => (e i).inv ≫ t i) (by simp)
  obtain ⟨f,hf⟩ := l.desc _ k.natural
  obtain ⟨g,hg⟩ := k.desc _ l.natural
  exact ⟨⟨f,g,l.ext (by intro i; rw [← Category.assoc _ f,hf,hg,Category.comp_id]),
    k.ext (by intro i; rw [← Category.assoc,hg,hf,Category.comp_id])⟩,
    fun i => by rw [← hf]; simp⟩

variable {k l : Type} [Field k] [Field l] {e : Retag k l}
variable {D : Display k} {E : Display l} [IsSite D] [IsSite E]

lemma along {a : E.Test ⥤ C} {t : ∀ i, a.obj i ⟶ A} (h : Collect a t)
    (hs : ∀ B, Presheaf.IsSheaf E.J (take a B))
    (v : View e D E) [IsDenseView v] :
    Collect (v.functor ⋙ a) (fun i => t (v.obj i)) where
  natural f := h.natural _
  ext {W f g} hfg := by
    let m : (A ⟶ W) → (take a W).sections :=
      fun u => mkGsec (fun i => t i ≫ u) (by
        intro i j p
        change a.map p ≫ t i ≫ u = t j ≫ u
        rw [← Category.assoc,h.natural])
    have he : m f = m g := (v.sections_bijective _ (hs W)).1 (ext_gsec hfg)
    exact h.ext (congrFun (congrArg gsec he))
  desc {W} q hq := by
    obtain ⟨m,hm⟩ := (v.sections_bijective _ (hs W)).2 (mkGsec q (fun _ _ => hq))
    obtain ⟨g,hg⟩ := h.desc (gsec m) (fun p => rsec_gsec m p)
    exact ⟨g,fun i => (hg _).trans (congrFun (congrArg gsec hm) i)⟩

end Collect
end OAI.NumberTheory.Langlands.FundamentalCurve.Ambient
