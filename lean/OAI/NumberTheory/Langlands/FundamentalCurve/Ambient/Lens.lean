module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Glue

/-!
Working inside an abstract category via a realization of display tests.
Any equivalence to the display topos gives such a realization Lens,
with observe recovering the equivalence (LensBuild).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ambient

open CategoryTheory
open Sites

open Function Opposite Limits
variable {k l : Type} [Field k] [Field l]
variable {C : Type 2} [Category.{1} C]
variable {D : Display k}
def take (f : D.Test ⥤ C) (A : C) : D.Psh :=
  f.op ⋙ yoneda.obj A

def see (f : D.Test ⥤ C) (h : ∀ A, Presheaf.IsSheaf D.J (take f A)) : C ⥤ D.Sh where
  obj A := ⟨_, h A⟩
  map g := ⟨Functor.whiskerLeft f.op (yoneda.map g)⟩

/-- Realization exhibiting C as the site topos. -/
structure Lens (D : Display k) (C : Type 2) [Category.{1} C] extends D.Test ⥤ C where
  sheaf (A) : Presheaf.IsSheaf D.J (take toFunctor A)
  equiv : (see toFunctor sheaf).IsEquivalence
  full {X Y} (a : obj X ⟶ obj Y) :
    Locally X (fun Z p => ∃ b : Z ⟶ Y, map b = map p ≫ a)
  faithful {X Y} {a b : X ⟶ Y} (e : map a = map b) :
    Locally X (fun _ p => p ≫ a = p ≫ b)

namespace Lens

variable (L : Lens D C)

abbrev test (A : C) : D.Psh := take L.toFunctor A

def observe : C ⥤ D.Sh := see L.toFunctor L.sheaf

instance : L.observe.IsEquivalence := L.equiv

variable {A B : C} {X Y : D.Test}

lemma ext {u v : A ⟶ B}
    (h : ∀ {X} (f : L.obj X ⟶ A), f ≫ u = f ≫ v) : u = v := by
  apply L.observe.map_injective
  ext X f
  exact h f

lemma desc (s : ∀ {X}, (L.obj X ⟶ A) → (L.obj X ⟶ B))
    (hs : ∀ {X Y} (p : Y ⟶ X) f, s (L.map p ≫ f) = L.map p ≫ s f) :
    ∃ g : A ⟶ B, ∀ {X} (f : L.obj X ⟶ A), f ≫ g = s f := by
  let t : L.test A ⟶ L.test B :=
    { app := fun _ => ↾fun f => s f
      naturality := fun _ _ p => by ext; exact hs p.unop _ }
  obtain ⟨g,hg⟩ := L.observe.map_surjective (show L.observe.obj A ⟶ L.observe.obj B from ⟨t⟩)
  exact ⟨g, fun {X} f => congrArg (fun h : L.observe.obj A ⟶ L.observe.obj B => asec h.hom X f) hg⟩

lemma sep {u v : L.obj X ⟶ A}
    (h : Locally X (fun _ p => L.map p ≫ u = L.map p ≫ v)) : u = v :=
  Locally.eq (L.sheaf A) h

lemma build (P : ∀ {X}, (L.obj X ⟶ A) → (L.obj X ⟶ B) → Prop)
    (ex : ∀ {X} (f : L.obj X ⟶ A), Locally X (fun _ p => ∃ u, P (L.map p ≫ f) u))
    (pull : ∀ {X Y} (p : Y ⟶ X) f u, P f u → P (L.map p ≫ f) (L.map p ≫ u))
    (un : ∀ {X} (f : L.obj X ⟶ A) u v, P f u → P f v → u = v) :
    ∃ g : A ⟶ B, ∀ {X} (f : L.obj X ⟶ A) u, P f u → f ≫ g = u := by
  have claim : ∀ {X} (f : L.obj X ⟶ A), ∃ v, ∀ {Y} (p : Y ⟶ X) u,
      P (L.map p ≫ f) u → L.map p ≫ v = u :=
    fun f => (existsUnique_glue (L.sheaf B) _ (ex f)
      (fun _ p u h _ q => by rw [L.map_comp,Category.assoc]; exact pull q _ _ h)
      (fun _ _ => un _)).exists
  choose s hs using @claim
  obtain ⟨g,hg⟩ := L.desc (A := A) (B := B) (fun f => s f) (by
    intro X Y p f
    apply L.sep
    refine (ex (L.map p ≫ f)).mono ?_
    rintro Z q ⟨u,h⟩
    rw [hs _ q u h, ← Category.assoc, ← L.map_comp,hs _ _ u (by simpa using h)])
  exact ⟨g, fun f u h => by rw [hg]; simpa using hs f (𝟙 _) u (by simpa)⟩

lemma iso (g : A ⟶ B)
    (inj : ∀ {X} (u v : L.obj X ⟶ A), u ≫ g = v ≫ g → u = v)
    (surj : ∀ {X} (f : L.obj X ⟶ B), Locally X (fun _ p => ∃ u, u ≫ g = L.map p ≫ f)) :
    IsIso g := by
  obtain ⟨j,hj⟩ := L.build (fun f u => u ≫ g = f) surj
    (by intros; subst_vars; rw [Category.assoc])
    (fun f u v hu hv => inj u v (hu.trans hv.symm))
  refine ⟨j,L.ext (fun f => by simpa using hj _ f rfl),L.ext fun f => L.sep ?_⟩
  refine (surj f).mono ?_
  rintro _ p ⟨u,hu⟩
  rw [← Category.assoc, ← Category.assoc _ j g, hj _ _ hu, hu, Category.comp_id]

end Lens
end OAI.NumberTheory.Langlands.FundamentalCurve.Ambient
