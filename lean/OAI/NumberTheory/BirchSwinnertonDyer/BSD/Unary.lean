module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Arc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Extend.UnaryProof.UnaryProof


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD

open P3 P3.Extend P2 Rect Arc

variable {C : Type*} [Category* C] [Preadditive C]
  {P W : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup W] [Lattice W] [IsOrderedAddMonoid W] [Mass P W] [Flexible P]
  {o o' : W} {F G : Arc P ⥤ C} {r : P → P → Prop}
  (h : Arced o F) (g : Arced o' G)

namespace P3.Cross

include h g in
theorem toSecs_bijective (hr : Abundant r) :
    Function.Bijective (toSecs (F := F) (G := G) (r := r)) :=
  Extend.UnaryProof.toSecs_bijective h g hr

variable (hr : Abundant r)

/-- Extend a cross operator on sections to arcs. -/
def toArcs (s : Cross (secs P ⋙ F) (secs P ⋙ G) r)
    (h : Arced o F) (g : Arced o' G) (hr : Abundant r) :
    Cross F G (Arc.Rel r) :=
  ((toSecs_bijective h g hr).surjective s).choose

@[simp]
theorem toSecs_toArcs (s : Cross (secs P ⋙ F) (secs P ⋙ G) r) :
    (s.toArcs h g hr).toSecs = s :=
  ((toSecs_bijective h g hr).surjective s).choose_spec

@[simp]
theorem toArcs_sec (s : Cross (secs P ⋙ F) (secs P ⋙ G) r)
    (a b : P) (hab : r a b) :
    (s.toArcs h g hr).app (sec a) (sec b) hab = s.app a b hab :=
  congrArg (fun t => t.app a b hab) (s.toSecs_toArcs h g hr)

end P3.Cross

namespace P2.Rect.Arced

include h g in
theorem ext_sec {η θ : F ⟶ G} (he : ∀ a, η.app (sec a) = θ.app (sec a)) : η = θ := by
  let E (f : F ⟶ G) : Cross F G (Arc.Rel Eq) :=
    (Cross.ofNat f).restrict fun a b => (rel_eq a b).mp
  have es : (E η).toSecs = (E θ).toSecs := Cross.ext (by
    rintro a b rfl
    simpa [E] using! he a)
  have ea := (Cross.toSecs_bijective h g abundant_eq).injective es
  ext i
  have := congrArg (fun t => t.app i i ((rel_eq ..).mpr rfl)) ea
  simpa [E] using this

/-- Extend a natural transformation on sections to all arcs. -/
def ofSecs (h : Arced o F) (g : Arced o' G)
    (η : secs P ⋙ F ⟶ secs P ⋙ G) : F ⟶ G :=
  (((Cross.ofNat η).toArcs h g abundant_eq).restrict
      (fun a b => (rel_eq a b).mpr)).toNat

@[simp]
theorem ofSecs_sec (η : secs P ⋙ F ⟶ secs P ⋙ G) (a : P) :
    (h.ofSecs g η).app (sec a) = η.app a := by simp [ofSecs]

end P2.Rect.Arced
end BSD

end OAI.NumberTheory.BirchSwinnertonDyer
