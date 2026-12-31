module

public import OAI.NumberTheory.Langlands.AG.SpaceBasic

/-!
# Inverse systems of spaces

We index by a preorder and use a pointwise description of limits.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AG

open CategoryTheory

variable {k : Type} [CommRing k] {ι : Type} [Preorder ι]

variable (k ι) in
/-- Inverse system of spaces. -/
structure InvSystem where
  obj : ι → Space k
  map {i j} (h : i ≤ j) : obj j ⟶ obj i
  map_refl (i) : map (le_refl i) = 𝟙 (obj i)
  map_trans {i j l} (h : i ≤ j) (h' : j ≤ l) : map h' ≫ map h = map (h.trans h')

namespace InvSystem

variable (s : InvSystem k ι) {X : Space k}

attribute [simp] map_refl

/-- Limiting cone. -/
structure IsLimit (π : (i : ι) → X ⟶ s.obj i) : Prop where
  comm {i j} (h : i ≤ j) : π j ≫ s.map h = π i
  lift {A : CommAlgCat.{0} k} (x : (i : ι) → s.obj i A)
    (h : ∀ {i j} (e : i ≤ j), (s.map e).app (x j) = x i) :
    ∃ y : X A, ∀ i, (π i).app y = x i
  uniq {A : CommAlgCat.{0} k} (x y : X A) : (∀ i, (π i).app x = (π i).app y) → x = y

/-- Componentwise limit. -/
def lim : Space k where
  obj A := { x : (i : ι) → s.obj i A // ∀ {i j} (h : i ≤ j), (s.map h).app (x j) = x i }
  map f x := ⟨fun i => (s.obj i).map f (x.1 i), fun h => by
    rw [Space.Hom.naturality, x.2 h]⟩
  map_id x := Subtype.ext (funext fun _ => Space.map_id _ _)
  map_comp f g x := Subtype.ext (funext fun _ => Space.map_comp _ _ _ _)

/-- Projections. -/
def proj (i : ι) : s.lim ⟶ s.obj i where
  app x := x.val i
  naturality _ _ := rfl

lemma isLimit_proj : s.IsLimit s.proj where
  comm h := Space.hom_ext fun _ x => x.property h
  lift x h := ⟨⟨x, h⟩, fun _ => rfl⟩
  uniq _ _ h := Subtype.ext (funext h)

/-- Reindexing. -/
def reindex {J : Type} [Preorder J] {f : J → ι} (hf : Monotone f) : InvSystem k J where
  obj j := s.obj (f j)
  map h := s.map (hf h)
  map_refl _ := s.map_refl _
  map_trans h h' := s.map_trans (hf h) (hf h')

end InvSystem
end OAI.NumberTheory.Langlands.AG
