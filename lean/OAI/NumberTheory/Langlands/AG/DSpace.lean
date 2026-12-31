module

public import OAI.NumberTheory.Langlands.AG.SpaceBasic

/-!
# Dependent spaces

A `DSpace X` presents a space over X by giving the functor of points
relative to X. This is sometimes more convenient than `Over X`;
for example, base change becomes strict.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AG
open CategoryTheory

variable {k : Type} [CommRing k]

/-- A Space over X by its fibers. -/
structure DSpace (X : Space k) where
  obj {A} : X A → Type
  map {A B} {x : X A} {y : X B} (φ : A ⟶ B) (_ : X.map φ x = y) : obj x → obj y
  map_id {A} (x : X A) (v : obj x) : map (𝟙 _) (X.map_id _) v = v
  map_map {A B C} {x : X A} {y : X B} {z : X C} (φ : A ⟶ B) (ψ : B ⟶ C)
      (h : X.map φ x = y) (h' : X.map ψ y = z) (v : obj x) :
    map ψ h' (map φ h v) = map (φ ≫ ψ) (by rw [X.map_comp, h, h']) v

namespace DSpace

variable {X Y : Space k} (D : DSpace X)

private lemma eq_map {A B} {x : X A} {y : X B} (φ : A ⟶ B) (h : X.map φ x = y)
    (v : D.obj x) :
    (⟨_, D.map φ rfl v⟩ : Σ a : X B, D.obj a) = ⟨_, D.map φ h v⟩ := by cases h; rfl

/-- Total space. -/
def space : Space k where
  obj A := Σ x : X A, D.obj x
  map φ t := ⟨_, D.map φ rfl t.2⟩
  map_id x := by rw [D.eq_map _ (X.map_id _), D.map_id]
  map_comp φ ψ t := by rw [D.eq_map _ (X.map_comp ..), D.map_map]

def π : D.space ⟶ X where
  app t := t.1
  naturality _ _ := rfl

variable {A B : CommAlgCat.{0} k}

lemma map_eq (φ : A ⟶ B) (u : D.space A) (v : D.space B)
    (h : X.map φ u.1 = v.1) :
    D.space.map φ u = v ↔ D.map φ h u.2 = v.2 := by
  obtain ⟨y, v⟩ := v
  change _ = y at h
  subst y
  exact Sigma.mk.inj_iff.trans (by simp)

lemma fst {φ : A ⟶ B} {u : D.space A} {v : D.space B}
    (h : D.space.map φ u = v) : X.map φ u.1 = v.1 :=
  congrArg Sigma.fst h

lemma snd {φ : A ⟶ B} {u : D.space A} {v : D.space B}
    (h : D.space.map φ u = v) : D.map φ (D.fst h) u.2 = v.2 :=
  (D.map_eq ..).mp h

/-- Base change. -/
def pull (f : Y ⟶ X) : DSpace Y where
  obj y := D.obj (f.app y)
  map φ h := D.map φ (by rw [← f.naturality, h])
  map_id _ := D.map_id _
  map_map _ _ _ _ _ := D.map_map ..

def pullMap (f : Y ⟶ X) : (D.pull f).space ⟶ D.space where
  app u := ⟨f.app u.1, u.2⟩
  naturality φ u := ((D.map_eq _ _ _ (f.naturality φ u.1).symm).mpr rfl).symm

variable {ι : Type} (F : ι → DSpace X)

/-- Product over X. -/
def pi : DSpace X where
  obj x := ∀ i, (F i).obj x
  map φ h v i := (F i).map φ h (v i)
  map_id _ _ := funext fun i => (F i).map_id ..
  map_map _ _ _ _ _ := funext fun i => (F i).map_map ..

def proj (i : ι) : (pi F).space ⟶ (F i).space where
  app u := ⟨u.1, u.2 i⟩
  naturality _ _ := rfl

end DSpace
end OAI.NumberTheory.Langlands.AG
