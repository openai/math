module

public import OAI.NumberTheory.Langlands.AG.SpaceLocal

/-!
# Zariski sheaf API

To construct points of a sheaf, one can glue from a covering sieve or
glue from a locally defined graph. See `Zariski.exists_point` and
`Zariski.exists_hom`.
-/

@[expose] public section

open CategoryTheory
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [CommRing k] {A B C : CommAlgCat.{0} k}

open Space
variable {X Y : Space k}

namespace Zariski

instance (priority := low) [Zariski X] : ZariskiSep X := by
  constructor
  intro A x y h
  let S : Subsp (Spec A) :=
    { mem := fun φ => X.map φ x = X.map φ y
      map := by
        intro _ _ ψ φ e
        change X.map φ x = X.map φ y at e
        erw [Spec_map, map_comp, map_comp, e] }
  let f := S.ι ≫ ofPoint x
  exact (existsUnique_glue S h f).unique (fun _ _ _ => rfl) (fun _ _ h => Eq.symm h)

lemma mk' [ZariskiSep X]
    (h : ∀ {A} (S : Subsp (Spec A)), ZLocal A S.mem → ∀ (f : S.space ⟶ X),
      ∃ x : X A, ∀ ⦃B⦄ (φ : A ⟶ B) (hφ : S.mem φ), X.map φ x = f.app ⟨φ,hφ⟩) :
    Zariski X := by
  constructor
  intro A S hS f
  obtain ⟨x,hx⟩ := h S hS f
  exact ⟨x, hx, fun y hy => LocEq.eq (hS.mono fun φ hφ => (hy φ hφ).trans (hx φ hφ).symm)⟩


section

variable [Zariski X] (S : Subsp (Spec A)) (hS : ZLocal A S.mem) (f : S.space ⟶ X)

lemma exists_glue (hS : ZLocal A S.mem) (f : S.space ⟶ X) :
    ∃ x : X A, ∀ ⦃B⦄ (φ : A ⟶ B) (hφ : S.mem φ), X.map φ x = f.app ⟨φ,hφ⟩ :=
  (existsUnique_glue S hS f).exists

/-- Glue a point from a sieve. -/
def glue (hS : ZLocal A S.mem) (f : S.space ⟶ X) : X A :=
  (exists_glue S hS f).choose

lemma glue_spec (φ : A ⟶ B) (hφ : S.mem φ) :
    X.map φ (glue S hS f) = f.app ⟨φ,hφ⟩ :=
  (exists_glue S hS f).choose_spec φ hφ

end

/-- Construct a point by gluing. Provide a relation on `(φ : A ⟶ B)`
and `(x : X B)` which is single-valued and locally total. -/
lemma exists_point [Zariski X]
    (R : ∀ {B}, (A ⟶ B) → X B → Prop)
    (map : ∀ {B C} (ψ : B ⟶ C) {φ : A ⟶ B} {x}, R φ x → R (φ ≫ ψ) (X.map ψ x))
    (uniq : ∀ {B} {φ : A ⟶ B} {x y}, R φ x → R φ y → x = y)
    (cover : ZLocal A fun φ => ∃ x, R φ x) :
    ∃ x : X A, ∀ ⦃B⦄ (φ : A ⟶ B) (y), R φ y → X.map φ x = y := by

  let S : Subsp (Spec A) :=
    { mem := fun φ => ∃ x, R φ x
      map := by rintro _ _ ψ _ ⟨x,h⟩; exact ⟨_,map ψ h⟩ }
  have h {B} (p : S.space B) : ∃ x, R p.val x := p.property
  choose g hg using @h
  let f : S.space ⟶ X :=
    { app := g
      naturality := fun ψ p => uniq (hg _) (map ψ (hg p)) }
  obtain ⟨x,hx⟩ := exists_glue S cover f
  exact ⟨x, fun _ φ y hy => (hx φ ⟨y,hy⟩).trans (uniq (hg _) hy)⟩

/-- Construct a morphism into a Zariski sheaf by gluing. Provide a relation
which is single-valued and locally total. -/
lemma exists_hom [Zariski Y] (R : ∀ {A}, X A → Y A → Prop)
    (map : ∀ {A B} (φ : A ⟶ B) {x y}, R x y → R (X.map φ x) (Y.map φ y))
    (uniq : ∀ {A} {x : X A} {y y'}, R x y → R x y' → y = y')
    (cover : ∀ {A} (x : X A), ZLocal A fun φ => ∃ y, R (X.map φ x) y) :
    ∃ f : X ⟶ Y, ∀ ⦃A⦄ (x : X A) (y), R x y → f.app x = y := by
  have h {A} (x : X A) : ∃ y : Y A, ∀ ⦃B⦄ (φ : A ⟶ B) (z),
      R (X.map φ x) z → Y.map φ y = z :=
    exists_point (fun φ => R (X.map φ x)) (by
      intro _ _ ψ _ _ h; rw [map_comp]; exact map ψ h) (fun h => uniq h) (cover x)

  choose g hg using @h
  have hn {A B} (φ : A ⟶ B) (x : X A) : g (X.map φ x) = Y.map φ (g x) := by
    apply LocEq.eq
    apply (cover (X.map φ x)).mono
    rintro _ ψ ⟨z,hz⟩
    rw [hg _ _ z hz, ← map_comp, hg x _ z (by rwa [map_comp])]
  refine ⟨⟨g, hn⟩, fun A x y h => ?_⟩
  simpa only [map_id] using hg x (𝟙 A) y (by rwa [map_id])

end Zariski

variable {Z : Space k} {f : X ⟶ Y}

lemma ZarSurj.hom_ext [ZariskiSep Z] (h : ZarSurj f) {g g' : Y ⟶ Z}
    (e : f ≫ g = f ≫ g') : g = g' := by
  refine Space.hom_ext fun _ y => LocEq.eq ((h y).mono ?_)
  rintro _ φ ⟨x,hx⟩
  rw [← g.naturality, ← g'.naturality, ← hx]
  exact congrArg (·.app x) e

lemma ZarSurj.exists_desc [Zariski Z] (h : ZarSurj f) (g : X ⟶ Z)
    (hg : ∀ {A} (x x' : X A), f.app x = f.app x' → g.app x = g.app x') :
    ∃ l : Y ⟶ Z, f ≫ l = g := by
  let R {A} (y : Y A) (z : Z A) := ∃ x, f.app x = y ∧ g.app x = z
  obtain ⟨l,hl⟩ := Zariski.exists_hom R
    (by
      rintro _ _ φ _ _ ⟨x,rfl,rfl⟩
      exact ⟨_, f.naturality φ x, g.naturality φ x⟩)
    (by
      rintro _ _ _ _ ⟨x,rfl,rfl⟩ ⟨x',e,rfl⟩
      exact hg x x' e.symm)
    (fun y => (h y).mono (by rintro _ _ ⟨x,hx⟩; exact ⟨_,x,hx,rfl⟩))
  exact ⟨l, Space.hom_ext fun _ x => hl _ _ ⟨x,rfl,rfl⟩⟩


namespace ZarEquiv

lemma exists_desc [Zariski Z] (h : ZarEquiv f) (g : X ⟶ Z) :
    ∃ l : Y ⟶ Z, f ≫ l = g :=
  h.surj.exists_desc g fun _ _ e => ((h.inj e).app g).eq

variable [Zariski Z]

/-- Descend a morphism along a Zariski equivalence. -/
def desc (h : ZarEquiv f) (g : X ⟶ Z) : Y ⟶ Z :=
  (h.exists_desc g).choose

@[reassoc (attr := simp)]
lemma comp_desc (h : ZarEquiv f) (g : X ⟶ Z) : f ≫ h.desc g = g :=
  (h.exists_desc g).choose_spec

@[simp]
lemma desc_app (h : ZarEquiv f) (g : X ⟶ Z) (x : X A) :
    (h.desc g).app (f.app x) = g.app x :=
  congrArg (·.app x) (h.comp_desc g)

/-- Precomposition equivalence. -/
@[simps]
def homEquiv (h : ZarEquiv f) : (Y ⟶ Z) ≃ (X ⟶ Z) where
  toFun g := f ≫ g
  invFun := h.desc
  left_inv _ := h.surj.hom_ext (h.comp_desc _)
  right_inv := h.comp_desc

lemma isIso [Zariski X] [ZariskiSep Y] (h : ZarEquiv f) : IsIso f :=
  ⟨h.desc (𝟙 X), h.comp_desc _, h.surj.hom_ext (by simp)⟩

end ZarEquiv


variable {g : Y ⟶ Z}

lemma ZarInj.of_mono (f : X ⟶ Y) [h : Mono f] : ZarInj f :=
  fun _ _ _ e => LocEq.of_eq ((mono_iff_injective f).mp h _ e)

lemma ZarInj.mono [ZariskiSep X] (h : ZarInj f) : Mono f :=
  (mono_iff_injective f).mpr fun _ _ _ e => (h e).eq

lemma ZarInj.locEq (h : ZarInj f) {x y : X A}
    (e : LocEq (f.app x) (f.app y)) : LocEq x y :=
  LocEq.of_local (e.mono fun _ h' => h (by simpa only [Hom.naturality]))

lemma ZarInj.comp (hf : ZarInj f) (hg : ZarInj g) : ZarInj (f ≫ g) :=
  fun _ _ _ e => hf.locEq (hg e)

lemma ZarSurj.comp (hf : ZarSurj f) (hg : ZarSurj g) : ZarSurj (f ≫ g) := by
  intro A z
  refine (hg z).bind ?_
  rintro _ φ ⟨y,e⟩
  refine (hf y).mono ?_
  rintro _ ψ ⟨x,hx⟩
  exact ⟨x, by rw [comp_app, hx, g.naturality, e, map_comp]⟩

lemma ZarEquiv.comp (hf : ZarEquiv f) (hg : ZarEquiv g) : ZarEquiv (f ≫ g) :=
  ⟨hf.inj.comp hg.inj, hf.surj.comp hg.surj⟩

lemma Subsp.Covering.zarEquiv {S : Subsp X} (h : S.Covering) : ZarEquiv S.ι :=
  ⟨ZarInj.of_mono _, by rwa [ZarSurj, Subsp.range_ι]⟩

end OAI.NumberTheory.Langlands.AG
