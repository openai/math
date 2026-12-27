module

public import Mathlib.CategoryTheory.Idempotents.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Retract.RetractMore

/-!
# Splittings of idempotents

Basic API to use exact handed splittings in constructions by transport of
projectors. Supports also arrows not preserving projectors but mapping
their kernels into kernels (see `π_map` below).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

variable {C : Type*} [Category* C]
  {X Y Z : C} {e : X ⟶ X} {f : Y ⟶ Y} {g : Z ⟶ Z}

structure IdemSplit (e : X ⟶ X) where
  obj : C
  ι : obj ⟶ X
  π : X ⟶ obj
  ι_π : ι ≫ π = 𝟙 obj
  π_ι : π ≫ ι = e

namespace IdemSplit

attribute [reassoc (attr := simp)] ι_π
attribute [reassoc] π_ι

/-- Full summand. -/
abbrev full (he : e = 𝟙 X) : IdemSplit e where
  obj := X
  ι := 𝟙 X
  π := 𝟙 X
  ι_π := Category.id_comp _
  π_ι := (Category.id_comp _).trans he.symm

section
variable [IsIdempotentComplete C]

theorem nonempty (h : e ≫ e = e) : Nonempty (IdemSplit e) := by
  obtain ⟨Y,i,p,h₁,h₂⟩ := IsIdempotentComplete.idempotents_split X e h
  exact ⟨⟨Y,i,p,h₁,h₂⟩⟩

def choose (h : e ≫ e = e) : IdemSplit e :=
  Classical.choice (nonempty h)

/-- If the flag is true, definitionally the full summand. -/
abbrev flag (h : e ≫ e = e) :
    (b : Bool) → (b = true → e = 𝟙 X) → IdemSplit e :=
  Bool.rec (motive := fun b => (b = true → e = 𝟙 X) → IdemSplit e)
    (fun _ => choose h) (fun he => full (he rfl))

end

variable (E : IdemSplit e) (F : IdemSplit f) (G : IdemSplit g)

abbrev retract : Retract E.obj X := ⟨E.ι, E.π, E.ι_π⟩

instance : IsSplitMono E.ι := ⟨⟨⟨_, E.ι_π⟩⟩⟩
instance : IsSplitEpi E.π := ⟨⟨⟨_, E.ι_π⟩⟩⟩

@[reassoc] lemma ι_e : E.ι ≫ e = E.ι := by
  exact (congrArg (E.ι ≫ ·) E.π_ι.symm).trans (by simp)

@[reassoc] lemma e_π : e ≫ E.π = E.π := by
  rw [← E.π_ι_assoc, E.ι_π, Category.comp_id]

/-- Transport map by sandwiching. -/
def map (u : X ⟶ Y) : E.obj ⟶ F.obj :=
  E.ι ≫ u ≫ F.π

@[simp]
lemma map_id : E.map E (𝟙 X) = 𝟙 E.obj := by simp [map]

lemma map_e : E.map E e = 𝟙 E.obj := by rw [map, E.e_π, E.ι_π]

@[reassoc]
lemma sandwich (u : X ⟶ Y) :
    E.π ≫ E.map F u ≫ F.ι = e ≫ u ≫ f := by
  simp only [map, Category.assoc, E.π_ι_assoc, F.π_ι]

@[reassoc]
lemma π_map (u : X ⟶ Y) (h : e ≫ u ≫ f = u ≫ f) :
    E.π ≫ E.map F u = u ≫ F.π := by
  rw [← cancel_mono F.ι, Category.assoc, E.sandwich, h, Category.assoc, F.π_ι]

@[reassoc]
lemma map_ι (u : X ⟶ Y) (h : e ≫ u ≫ f = e ≫ u) :
    E.map F u ≫ F.ι = E.ι ≫ u := by
  rw [← cancel_epi E.π, E.sandwich, h, E.π_ι_assoc]

lemma comm (u : X ⟶ Y) (h : e ≫ u = u ≫ f) :
    E.retract.Comm F.retract (E.map F u) u where
  i := by
    change E.ι ≫ _ = _ ≫ F.ι
    rw [map, Category.assoc, Category.assoc, F.π_ι, ← h, E.ι_e_assoc]
  r := by
    change _ ≫ F.π = E.π ≫ _
    rw [map, E.π_ι_assoc, ← Category.assoc, h, Category.assoc, F.e_π]

lemma map_map (u : X ⟶ Y) (v : Y ⟶ Z) :
    E.map F u ≫ F.map G v = E.map G (u ≫ f ≫ v) := by
  simp only [map, Category.assoc, F.π_ι_assoc]

lemma map_comp (u : X ⟶ Y) (v : Y ⟶ Z) (h : f ≫ v ≫ g = v ≫ g) :
    E.map G (u ≫ v) = E.map F u ≫ F.map G v := by
  rw [map, Category.assoc, ← F.π_map G v h, ← Category.assoc (f:=u), ← Category.assoc]
  rfl

section
variable [Preadditive C]

@[simp] lemma map_zero : E.map F 0 = 0 := by simp [map]

lemma map_add (u v : X ⟶ Y) :
    E.map F (u+v) = E.map F u + E.map F v := by simp [map]

end

end IdemSplit
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
