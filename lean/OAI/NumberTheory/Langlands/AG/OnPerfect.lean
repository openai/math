module

public import OAI.NumberTheory.Langlands.AG.PerfectionCore
public import OAI.NumberTheory.Langlands.AG.Space.Sheafify

/-!
# Spaces initially described only on perfect algebras

Given a functor on perfect test algebras, we extend to general tests by
precomposing with `core` (the left Kan extension). Usually we want to
sheafify the result.
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG

/-- Functor on perfect test algebras. -/
structure OnPerfect (p : ℕ) (k : Type) [CommRing k] where
  obj (A : CommAlgCat.{0} k) [PerfectRing A p] : Type
  map {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p] (φ : A ⟶ B) :
    obj A → obj B
  map_id {A : CommAlgCat.{0} k} [PerfectRing A p] (x : obj A) : map (𝟙 _) x = x
  map_comp {A B C : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p] [PerfectRing C p]
      (φ : A ⟶ B) (ψ : B ⟶ C) (x : obj A) :
    map (φ ≫ ψ) x = map ψ (map φ x)

namespace OnPerfect

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
    (F : OnPerfect p k) {A B : CommAlgCat.{0} k}

/-- Precomposition with core. -/
def raw : Space k where
  obj A := F.obj (core p A)
  map φ := F.map (core.map p φ)
  map_id x := by rw [core.map_id, F.map_id]
  map_comp φ ψ x := by rw [core.map_comp, F.map_comp]

/-- Associated sheaf. -/
abbrev space := F.raw.sheafify

/-- Original points embed into the un-sheafified version. -/
def rawEquiv (A : CommAlgCat.{0} k) [PerfectRing A p] :
    F.obj A ≃ F.raw A where
  toFun := F.map (inv (core.proj p A))
  invFun := F.map (core.proj p A)
  left_inv _ := by rw [← F.map_comp, IsIso.inv_hom_id, F.map_id]
  right_inv _ := by erw [← F.map_comp, IsIso.hom_inv_id, F.map_id]

lemma rawEquiv_map [PerfectRing A p] [PerfectRing B p] (φ : A ⟶ B) (x : F.obj A) :
    F.rawEquiv B (F.map φ x) = F.raw.map φ (F.rawEquiv A x) := by
  change F.map _ _ = F.map (core.map p φ) (F.map _ _)
  rw [← F.map_comp, ← F.map_comp]
  congr 1
  exact core.ext p (by simp)

/-- A point on a perfect test gives a point of the space. -/
def point [PerfectRing A p] (x : F.obj A) : F.space A :=
  F.raw.toSheafify.app (F.rawEquiv A x)

lemma point_map [PerfectRing A p] [PerfectRing B p] (φ : A ⟶ B) (x : F.obj A) :
    F.point (F.map φ x) = F.space.map φ (F.point x) := by
  rw [point, rawEquiv_map, Space.Hom.naturality]; rfl

lemma proj_point (x : F.raw A) :
    F.space.map (core.proj p A) (F.point (A := core p A) x) =
      F.raw.toSheafify.app x := by
  erw [point, ← Space.Hom.naturality]
  congr 1
  change F.map (core.map ..) (F.map _ _) = x
  erw [← F.map_comp, core.map_proj_self, IsIso.inv_hom_id, F.map_id]

section

variable {X : Space k}

set_option backward.isDefEq.respectTransparency.types false in
/-- Equality out can be checked on original points. -/
lemma hom_ext [ZariskiSep X] {f g : F.space ⟶ X}
    (h : ∀ (A : CommAlgCat.{0} k) [PerfectRing A p] (x : F.obj A),
      f.app (F.point x) = g.app (F.point x)) : f = g := by
  apply F.raw.zarEquiv_toSheafify.surj.hom_ext
  refine Space.hom_ext fun A x => ?_
  rw [Space.comp_app, Space.comp_app, ← proj_point, f.naturality, g.naturality, h]

variable (f : ∀ {A : CommAlgCat.{0} k} [PerfectRing A p], F.obj A → X A)
  (hf : ∀ {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]
    (φ : A ⟶ B) (x : F.obj A), f (F.map φ x) = X.map φ (f x))

include hf in
/-- Left Kan extension. -/
def rawLift : F.raw ⟶ X where
  app {A} x := X.map (core.proj p A) (f x)
  naturality φ x := by
    change X.map _ (f (F.map _ x)) = _
    erw [hf, ← X.map_comp, core.map_proj, X.map_comp]

variable [Zariski X]

include hf in
/-- Give a map out by giving it on perfect tests. -/
def lift : F.space ⟶ X :=
  F.raw.zarEquiv_toSheafify.desc (F.rawLift f hf)

@[simp]
lemma lift_point [PerfectRing A p] (x : F.obj A) :
    (F.lift f hf).app (F.point x) = f x := by
  rw [lift, point, ZarEquiv.desc_app]
  change X.map _ (f (F.map _ x)) = _
  rw [hf, ← X.map_comp, IsIso.inv_hom_id, X.map_id]

end

end OnPerfect
end OAI.NumberTheory.Langlands.AG
