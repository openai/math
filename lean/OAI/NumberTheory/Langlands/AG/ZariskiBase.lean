module

public import OAI.NumberTheory.Langlands.AG.SpaceBaseChange
public import OAI.NumberTheory.Langlands.AG.SpaceZariski

/-! # Zariski locality and base change -/

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG
open Space

variable {k l : Type} [CommRing k] [CommRing l] (σ : k →+* l)
variable {A B C : CommAlgCat.{0} l} {D : CommAlgCat.{0} k}

lemma restrictAlg_factor (φ : restrictAlg σ A ⟶ D) :
    ∃ (B : CommAlgCat.{0} l) (ψ : A ⟶ B) (e : restrictAlg σ B ≅ D),
      restrictMap σ ψ ≫ e.hom = φ := by
  let := (φ.hom.toRingHom.comp (algebraMap l A)).toAlgebra
  let ψ : A ⟶ CommAlgCat.of l D := CommAlgCat.ofHom
    ({φ.hom.toRingHom with commutes' := fun _ ↦ rfl} : A →ₐ[l] D)
  exact ⟨_, ψ, {
    hom := ConcreteCategory.ofHom (C := CommAlgCat k)
      { RingHom.id D with commutes' := φ.hom.commutes }
    inv := ConcreteCategory.ofHom (C := CommAlgCat k)
      { RingHom.id D with commutes' := fun _ ↦ (φ.hom.commutes _).symm }
    hom_inv_id := rfl
    inv_hom_id := rfl
  }, by ext; rfl⟩

lemma restrictAlg_lift (φ : A ⟶ B) (ψ : A ⟶ C)
    (δ : restrictAlg σ B ⟶ restrictAlg σ C)
    (e : restrictMap σ φ ≫ δ = restrictMap σ ψ) :
    ∃ f : B ⟶ C, φ ≫ f = ψ ∧ restrictMap σ f = δ := by
  let g : B →+* C := δ.hom.toRingHom
  have t (r : l) : g (algebraMap l B r) = algebraMap l C r := by
    rw [← φ.hom.commutes, ← ψ.hom.commutes]
    exact ConcreteCategory.congr_hom e _
  exact ⟨CommAlgCat.ofHom ({g with commutes' := t} : B →ₐ[l] C),
    by ext; exact ConcreteCategory.congr_hom e _, rfl⟩

lemma Near.of_restrict {p : PrimeSpectrum A}
    {P : ∀ {D}, (restrictAlg σ A ⟶ D) → Prop}
    (m : ∀ {D D'} (φ : restrictAlg σ A ⟶ D) (δ : D ⟶ D'), P φ → P (φ ≫ δ))
    (h : Near p (fun φ ↦ P (restrictMap σ φ))) :
    Near (A := restrictAlg σ A) p P := by
  obtain ⟨s, hs, t⟩ := h
  refine ⟨s, hs, fun D φ u ↦ ?_⟩
  obtain ⟨B, ψ, e, rfl⟩ := restrictAlg_factor σ φ
  apply m _ _ (t ψ ?_)
  have : IsUnit (((restrictMap σ ψ ≫ e.hom) ≫ e.inv) s) :=
    u.map e.inv.hom
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at this
  exact this

variable {X Y : Space k} {f : X ⟶ Y}

set_option backward.isDefEq.respectTransparency.types false in
lemma locEq_baseChange (x y : (X.baseChange σ) A) :
    LocEq x y ↔ LocEq (X := X) x y := by
  constructor
  · intro h p
    exact Near.of_restrict σ
      (by intros; simp only [map_comp]; congr 1) (h p)
  · intro h p
    obtain ⟨s, hs, t⟩ := h p
    exact ⟨s, hs, fun _ φ ↦ t (restrictMap σ φ)⟩

instance [ZariskiSep X] : ZariskiSep (X.baseChange σ) :=
  ⟨fun h ↦ ((locEq_baseChange σ _ _).mp h).eq⟩

lemma ZarInj.baseChange (h : ZarInj f) : ZarInj (f.baseChange σ) :=
  fun _ _ _ e ↦ (locEq_baseChange σ _ _).mpr (h e)

lemma ZarSurj.baseChange (h : ZarSurj f) : ZarSurj (f.baseChange σ) := by
  intro A x p
  obtain ⟨s, hs, t⟩ := h x p
  exact ⟨s, hs, fun _ φ ↦ t (restrictMap σ φ)⟩

lemma ZarEquiv.baseChange (h : ZarEquiv f) : ZarEquiv (f.baseChange σ) :=
  ⟨h.inj.baseChange σ, h.surj.baseChange σ⟩

instance [Zariski X] : Zariski (X.baseChange σ) := by
  refine Zariski.mk' fun {A} S h f ↦ ?_
  let R {D} (φ : restrictAlg σ A ⟶ D) (x : X D) : Prop :=
    ∃ (B : CommAlgCat.{0} l) (ψ : A ⟶ B) (δ : restrictAlg σ B ⟶ D)
      (hp : S.mem ψ), restrictMap σ ψ ≫ δ = φ ∧ X.map δ (f.app ⟨ψ, hp⟩) = x
  have hm {D D'} (e : D ⟶ D') {φ x} : R φ x → R (φ ≫ e) (X.map e x) := by
    rintro ⟨B, ψ, δ, hp, rfl, rfl⟩
    exact ⟨B, ψ, δ ≫ e, hp, by simp, map_comp ..⟩
  have hu {B} (ψ : A ⟶ B) (x) : R (restrictMap σ ψ) x →
      ∃ hp : S.mem ψ, f.app ⟨ψ, hp⟩ = x := by
    rintro ⟨C, u, δ, hp, e, rfl⟩
    obtain ⟨v, rfl, rfl⟩ := restrictAlg_lift σ u ψ δ e
    exact ⟨S.map v hp, f.naturality v ⟨u, hp⟩⟩
  have hr {B} (ψ : A ⟶ B) (hp : S.mem ψ) : R (restrictMap σ ψ) (f.app ⟨ψ, hp⟩) :=
    ⟨B, ψ, 𝟙 _, hp, Category.comp_id _, map_id ..⟩
  refine (Zariski.exists_point R hm ?_ ?_).imp fun x hx _ ψ hp ↦ hx _ _ (hr ψ hp)
  · intro D φ x y hx hy
    obtain ⟨B, ψ, e, rfl⟩ := restrictAlg_factor σ φ
    have hy' := hm e.inv hy
    have hx' := hm e.inv hx
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at hx' hy'
    obtain ⟨_, hx''⟩ := hu _ _ hx'
    obtain ⟨_, hy''⟩ := hu _ _ hy'
    have := congrArg (X.map e.hom) (hx''.symm.trans hy'')
    simpa only [← map_comp, Iso.inv_hom_id, map_id] using this
  · intro p
    refine Near.of_restrict σ ?_ ((h p).mono fun ψ hp ↦ ⟨_, hr ψ hp⟩)
    rintro _ _ _ e ⟨x, hx⟩
    exact ⟨_, hm e hx⟩

end OAI.NumberTheory.Langlands.AG
