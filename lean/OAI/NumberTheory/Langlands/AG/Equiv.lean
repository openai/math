module

public import OAI.NumberTheory.Langlands.AG.Space.Lift
public import OAI.NumberTheory.Langlands.AG.PerfectionCore
public import OAI.NumberTheory.Langlands.AG.SpaceZariski

/-!
# Perfect equivalences and locality of perfect spaces

A space `X` is said to have `PerfectLocal` if the map
`X(core A) → X(A)` is a Zariski local equivalence.
Then maps from it to Zariski sheaves can be constructed just
by giving them on perfect algebras.
-/

@[expose] public section

noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG
open Space

variable {k : Type} [CommRing k] (p : ℕ)
variable {X Y Z : Space k}

/-- A morphism bijective on perfect affine tests. -/
def PerfectEquiv (f : X ⟶ Y) : Prop :=
  ∀ (A : CommAlgCat.{0} k) [PerfectRing A p], Function.Bijective (f.app : X A → Y A)

namespace PerfectEquiv

lemma of_isIso (f : X ⟶ Y) [h : IsIso f] :
    PerfectEquiv p f :=
  fun A _ ↦ (isIso_iff_bijective f).mp h A

variable {p} {f : X ⟶ Y} {g : Y ⟶ Z}

lemma comp (hf : PerfectEquiv p f) (hg : PerfectEquiv p g) :
    PerfectEquiv p (f ≫ g) :=
  fun A _ ↦ (hg A).comp (hf A)

lemma of_comp_left (h : PerfectEquiv p (f ≫ g)) (hf : PerfectEquiv p f) :
    PerfectEquiv p g :=
  fun A _ ↦ (Function.Bijective.of_comp_iff _ (hf A)).mp (h A)

lemma of_comp_right (h : PerfectEquiv p (f ≫ g)) (hg : PerfectEquiv p g) :
    PerfectEquiv p f :=
  fun A _ ↦ (Function.Bijective.of_comp_iff' (hg A) _).mp (h A)

end PerfectEquiv

variable [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

lemma PerfectEquiv.proj (X : Space k) :
    PerfectEquiv p (perfection.proj p X) :=
  fun _ _ ↦ perfection.proj_bijective p

lemma PerfectEquiv.perfection_iff (f : X ⟶ Y) :
    PerfectEquiv p (f.perfection p) ↔ PerfectEquiv p f := by
  constructor
  · intro h
    apply PerfectEquiv.of_comp_left _ (.proj p X)
    exact h.comp (.proj p Y)
  · intro h
    apply PerfectEquiv.of_comp_right _ (.proj p Y)
    exact (PerfectEquiv.proj p X).comp h

/-- Precomposition with the perfect core functor. -/
def Space.onCore (X : Space k) : Space k where
  obj A := X (core p A)
  map φ := X.map (core.map p φ)
  map_id x := by simp
  map_comp φ ψ x := by simp [core.map_comp]

/-- Canonical map. -/
@[simps] def Space.coreProj (X : Space k) : X.onCore p ⟶ X where
  app := X.map (core.proj p _)
  naturality φ x := by
    change X.map _ (X.map (core.map p φ) x) = _
    erw [← X.map_comp, core.map_proj, X.map_comp]

/-- A space is locally equivalent to itself evaluated on perfect cores. -/
class PerfectLocal (X : Space k) : Prop where
  zarEquiv : ZarEquiv (X.coreProj p)

namespace PerfectLocal
variable [PerfectLocal p X]

set_option backward.isDefEq.respectTransparency.types false in
lemma hom_ext [ZariskiSep Y] {f g : X ⟶ Y}
    (h : ∀ A : CommAlgCat.{0} k, ∀ [PerfectRing A p] (x : X A), f.app x = g.app x) :
    f = g := by
  apply (zarEquiv (p := p)).surj.hom_ext
  refine Space.hom_ext fun A x ↦ ?_
  simp only [comp_app, coreProj_app, Hom.naturality, h]

variable [Zariski Y]
variable (f : ∀ {A : CommAlgCat.{0} k} [PerfectRing A p], X A → Y A)
variable (hf : ∀ {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]
  (φ : A ⟶ B) (x : X A), f (X.map φ x) = Y.map φ (f x))

include hf in
/-- Construct a map by specifying on perfect affines. -/
def lift : X ⟶ Y :=
  (zarEquiv (p := p)).desc {
    app := fun x ↦ Y.map (core.proj p _) (f x)
    naturality := by
      intro A B φ x
      change Y.map _ (f (X.map (core.map p φ) x)) = _
      erw [hf, ← Y.map_comp, core.map_proj, Y.map_comp]
  }

set_option backward.isDefEq.respectTransparency.types false in
@[simp] lemma lift_app {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A) :
    (lift p f hf).app x = f x := by
  let y : X.onCore p A := X.map (inv (core.proj p A)) x
  have hy : (X.coreProj p).app y = x := by
    rw [coreProj_app]
    unfold y
    rw [← X.map_comp, IsIso.inv_hom_id, X.map_id]
  rw [← hy, lift, ZarEquiv.desc_app, coreProj_app, hf]

end PerfectLocal

namespace PerfectEquiv
variable {p} {f : X ⟶ Y}

lemma hom_injective (h : PerfectEquiv p f) [ZariskiSep X]
    (T : Space k) [PerfectLocal p T] :
    Function.Injective (fun g : T ⟶ X ↦ g ≫ f) :=
  fun _ _ e ↦ PerfectLocal.hom_ext p fun A _ x ↦
    (h A).injective (congrArg (·.app x) e)

lemma hom (h : PerfectEquiv p f) [Zariski X] [ZariskiSep Y]
    (T : Space k) [PerfectLocal p T] :
    Function.Bijective (fun g : T ⟶ X ↦ g ≫ f) := by
  refine ⟨h.hom_injective T, fun g ↦ ?_⟩
  choose x hx using fun (A : CommAlgCat.{0} k) (_ : PerfectRing A p) (t : T A) ↦
    (h A).surjective (g.app t)
  refine ⟨PerfectLocal.lift p (fun {_} _ ↦ x _ inferInstance) ?_, PerfectLocal.hom_ext p ?_⟩
  · intro A B _ _ φ t
    apply (h B).injective
    rw [hx, g.naturality, f.naturality, hx]
  · intro A _ t
    rw [Space.comp_app, PerfectLocal.lift_app, hx]

lemma isIso (h : PerfectEquiv p f) [PerfectLocal p X] [PerfectLocal p Y]
    [Zariski X] [ZariskiSep Y] : IsIso f := by
  obtain ⟨g, hg⟩ := (h.hom Y).surjective (𝟙 Y)
  exact ⟨g, (h.hom X).injective (by simp [show g ≫ f = 𝟙 Y from hg]), hg⟩

end PerfectEquiv
end OAI.NumberTheory.Langlands.AG
