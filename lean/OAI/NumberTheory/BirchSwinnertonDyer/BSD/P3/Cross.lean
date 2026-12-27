module

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Preadditive.Basic


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3

open CategoryTheory

variable {A B : Type*} [Preorder A] [Preorder B] {C : Type*} [Category* C]

/-- A natural transformation across `r`. Equivalently, restrict both
diagrams to the subposet of `A × B` satisfying `r`, using first and second
projection respectively, then give a natural transformation. -/
structure Cross (F : A ⥤ C) (G : B ⥤ C) (r : A → B → Prop) where
  app (a : A) (b : B) (h : r a b) : F.obj a ⟶ G.obj b
  naturality {a a' : A} {b b' : B} (ha : a ≤ a') (hb : b ≤ b') (h : r a b) (h' : r a' b') :
    F.map (homOfLE ha) ≫ app a' b' h' = app a b h ≫ G.map (homOfLE hb)

namespace Cross

variable {F : A ⥤ C} {G : B ⥤ C} {r : A → B → Prop}

attribute [reassoc] naturality

@[ext]
theorem ext {s t : Cross F G r} (h : ∀ a b h, s.app a b h = t.app a b h) : s = t := by
  cases s
  cases t
  congr
  funext a b h'
  exact h a b h'

@[reassoc]
theorem pre (s : Cross F G r) {a a' : A} {b : B} (ha : a ≤ a') (h : r a b) (h' : r a' b) :
    F.map (homOfLE ha) ≫ s.app a' b h' = s.app a b h := by
  simpa using s.naturality ha le_rfl h h'

@[reassoc]
theorem post (s : Cross F G r) {a : A} {b b' : B} (hb : b ≤ b') (h : r a b) (h' : r a b') :
    s.app a b h ≫ G.map (homOfLE hb) = s.app a b' h' := by
  simpa using (s.naturality le_rfl hb h h').symm

/-- Restrict the relation. -/
@[simps]
def restrict (s : Cross F G r) {r' : A → B → Prop} (h : ∀ a b, r' a b → r a b) :
    Cross F G r' where
  app a b hr := s.app a b (h a b hr)
  naturality ha hb _ _ := s.naturality ha hb _ _

/-- Pull back both diagrams. -/
@[simps]
def pull {A' B' : Type*} [Preorder A'] [Preorder B']
    (s : Cross F G r) (i : A' ⥤ A) (j : B' ⥤ B)
    {r' : A' → B' → Prop} (h : ∀ a b, r' a b → r (i.obj a) (j.obj b)) :
    Cross (i ⋙ F) (j ⋙ G) r' where
  app a b hr := s.app _ _ (h a b hr)
  naturality ha hb _ _ := s.naturality (leOfHom <| i.map (homOfLE ha))
    (leOfHom <| j.map (homOfLE hb)) _ _

/-- Apply a functor. -/
@[simps]
def map {C' : Type*} [Category* C'] (s : Cross F G r) (H : C ⥤ C') :
    Cross (F ⋙ H) (G ⋙ H) r where
  app a b hr := H.map (s.app a b hr)
  naturality ha hb h h' := by
    simpa only [Functor.map_comp] using! congrArg (fun x => H.map x) (s.naturality ha hb h h')

/-- Compatibility with changes of presentations. -/
@[simps]
def whisker {F' : A ⥤ C} {G' : B ⥤ C} (s : Cross F G r)
    (l : F' ⟶ F) (r' : G ⟶ G') : Cross F' G' r where
  app a b hr := l.app a ≫ s.app a b hr ≫ r'.app b
  naturality ha hb h h' := by
    simp only [l.naturality_assoc, s.naturality_assoc ha hb h h', r'.naturality,
      Category.assoc]

variable [Preadditive C]

instance : Zero (Cross F G r) where
  zero.app _ _ _ := 0
  zero.naturality _ _ _ _ := by simp

instance : Add (Cross F G r) where
  add s t :=
    { app := fun _ _ h => s.app _ _ h + t.app _ _ h
      naturality := fun ha hb h h' => by
        rw [Preadditive.comp_add, Preadditive.add_comp, s.naturality ha hb h h',
          t.naturality ha hb h h'] }

instance : Neg (Cross F G r) where
  neg s :=
    { app := fun _ _ h => -s.app _ _ h
      naturality := fun ha hb h h' => by
        rw [Preadditive.comp_neg, Preadditive.neg_comp, s.naturality ha hb h h'] }

instance : Sub (Cross F G r) where
  sub s t :=
    { app := fun _ _ h => s.app _ _ h - t.app _ _ h
      naturality := fun ha hb h h' => by
        rw [Preadditive.comp_sub, Preadditive.sub_comp, s.naturality ha hb h h',
          t.naturality ha hb h h'] }

instance : SMul ℕ (Cross F G r) where
  smul n s :=
    { app := fun _ _ h => n • s.app _ _ h
      naturality := fun ha hb h h' => by
        rw [Preadditive.comp_nsmul, Preadditive.nsmul_comp, s.naturality ha hb h h'] }

instance : SMul ℤ (Cross F G r) where
  smul n s :=
    { app := fun _ _ h => n • s.app _ _ h
      naturality := fun ha hb h h' => by
        rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp, s.naturality ha hb h h'] }

omit [Preadditive C] in theorem app_injective : Function.Injective (app (F := F) (G := G) (r := r)) := by
  intro x y h
  cases x; cases y; congr

instance : AddCommGroup (Cross F G r) :=
  Function.Injective.addCommGroup
    (fun s : Cross F G r => fun p : {p : A × B // r p.1 p.2} => s.app _ _ p.2)
    (fun _ _ h => Cross.ext fun a b h' => congrFun h ⟨(a, b), h'⟩)
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

variable (a : A) (b : B) (h : r a b)

/-- Evaluation is additive. -/
def evalAdd : Cross F G r →+ (F.obj a ⟶ G.obj b) where
  toFun s := s.app a b h
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma zero_app : (0 : Cross F G r).app a b h = 0 := rfl

@[simp] lemma add_app (s t : Cross F G r) :
    (s + t).app a b h = s.app a b h + t.app a b h := rfl

@[simp] lemma neg_app (s : Cross F G r) :
    (-s).app a b h = -s.app a b h := rfl

@[simp] lemma sub_app (s t : Cross F G r) :
    (s - t).app a b h = s.app a b h - t.app a b h := rfl

@[simp] lemma sum_app {ι : Type*} (s : Finset ι) (t : ι → Cross F G r) :
    (∑ i ∈ s, t i).app a b h = ∑ i ∈ s, (t i).app a b h := map_sum (evalAdd a b h) t s

end Cross
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3
