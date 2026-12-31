module

public import OAI.NumberTheory.Langlands.AG.OnPerfect

/-! # Maps given on perfect tests -/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.OnPerfect

variable {p : ℕ} {k : Type} [CommRing k]

structure Hom (F G : OnPerfect p k) where
  app {A : CommAlgCat.{0} k} [PerfectRing A p] : F.obj A → G.obj A
  naturality {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]
    (φ : A ⟶ B) (x : F.obj A) : app (F.map φ x) = G.map φ (app x)

instance : Category (OnPerfect p k) where
  Hom := Hom
  id _ := ⟨fun x => x, fun _ _ => rfl⟩
  comp f g := ⟨fun x => g.app (f.app x), fun φ x => by rw [f.naturality, g.naturality]⟩

variable [Fact p.Prime] [ZeroCast k p] [PerfectRing k p] {F G H : OnPerfect p k}

namespace Hom

def onSpace (f : F ⟶ G) : F.space ⟶ G.space :=
  F.lift (fun x => G.point (f.app x)) (fun φ x => by rw [f.naturality, point_map])

@[simp] lemma onSpace_point (f : F ⟶ G) {A : CommAlgCat.{0} k} [PerfectRing A p] (x : F.obj A) :
    f.onSpace.app (F.point x) = G.point (f.app x) := by
  simp [onSpace]

@[simp] lemma id_onSpace : onSpace (𝟙 F) = 𝟙 _ :=
  F.hom_ext fun _ _ _ => by rw [onSpace_point]; rfl

lemma comp_onSpace (f : F ⟶ G) (g : G ⟶ H) :
    (f ≫ g).onSpace = f.onSpace ≫ g.onSpace :=
  F.hom_ext fun _ _ _ => by rw [Space.comp_app, onSpace_point, onSpace_point, onSpace_point]; rfl

end Hom
end OAI.NumberTheory.Langlands.AG.OnPerfect
