module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ovate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BatchAdj

/-!
# Batch adjunctions in the retract image

Both adjunctions, and compatibility with sensing.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ovate

open CategoryTheory

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
    {F : A ⥤ C} {G : B ⥤ D}
    {L : A ⥤ B} {R : B ⥤ A} {l : C ⥤ D} {r : D ⥤ C}

section

variable (s : L ⋙ G ≅ F ⋙ l) (t : R ⋙ F ≅ G ⋙ r)
  (a : L ⊣ R) (b : l ⊣ r)


def enter (x) : x ⟶ R.obj (L.obj x) := a.unit.app x
def leave (x) : L.obj (R.obj x) ⟶ x := a.counit.app x

lemma in_bears (h : ∀ x,
    F.map (enter a x) ≫ (corner t _).hom ≫ r.map (corner s x).hom = enter b _)
    (X : Ovate F) :
    X.Bears (out t (out s X)) (enter b _) := by
  obtain ⟨e,he⟩ := X.takes
  refine ⟨e ≫ enter a _, ?_⟩
  change F.map _ = X.r ≫ enter b _ ≫
    r.map (l.map X.i ≫ (corner s _).inv) ≫ (corner t _).inv
  have n : X.i ≫ enter b _ = enter b _ ≫ r.map (l.map X.i) :=
    b.unit.naturality X.i
  rw [F.map_comp,he,r.map_comp]
  simp only [Category.assoc]
  congr 1
  rw [← reassoc_of% n, ← h]
  simp

lemma out_bears (h : ∀ y,
    (corner s _).hom ≫ l.map (corner t y).hom ≫ leave b _ = G.map (leave a y))
    (X : Ovate G) :
    (out s (out t X)).Bears X (leave b _) := by
  obtain ⟨e,he⟩ := X.takes
  refine ⟨leave a _ ≫ e, ?_⟩
  change G.map _ = ((corner s _).hom ≫
    l.map ((corner t _).hom ≫ r.map X.r)) ≫ leave b _ ≫ X.i
  have n : l.map (r.map X.r) ≫ leave b _ = leave b _ ≫ X.r :=
    b.counit.naturality X.r
  rw [G.map_comp, he, ← h, l.map_comp]
  simp only [Category.assoc, reassoc_of% n]

def adjunction
    (h : ∀ x, F.map (enter a x) ≫ (corner t _).hom ≫ r.map (corner s x).hom = enter b _)
    (k : ∀ y, (corner s _).hom ≫ l.map (corner t y).hom ≫ leave b _ = G.map (leave a y)) :
    map s ⊣ map t where
  unit :=
    { app := fun X => send _ _ _ (in_bears s t a b h X)
      naturality := fun _ _ f => ext (by
        simp
        exact b.unit.naturality (read f)) }
  counit :=
    { app := fun X => send _ _ _ (out_bears s t a b k X)
      naturality := fun _ _ f => ext (by
        simp
        exact b.counit.naturality (read f)) }
  left_triangle_components X := ext (by
    simp
    exact b.left_triangle_components _)
  right_triangle_components X := ext (by
    simp
    exact b.right_triangle_components _)

end

-- Now L pull, R total.
variable {a : BatchAdj L R} {b : BatchAdj l r}
    (H : a.Hom b F G)

def batch : BatchAdj (map H.pullIso) (map H.totalIso) where
  left := adjunction _ _ a.left b.left H.incl (fun x => (H.map_fold x).symm)
  right := adjunction _ _ a.right b.right (fun x => by
    change F.map (a.diag x) ≫ (H.total _).hom ≫ r.map (H.pull x).hom = b.diag _
    simp [H.map_diag]) H.proj
  split X := ext (by
    simp only [read_comp, adjunction, read_send]
    exact (b.split X.carrier).trans (read_id (X := X)).symm)

lemma batch_incl (X) :
    read ((batch H).incl X) = b.incl _ := read_send ..

lemma batch_proj (X) :
    read ((batch H).proj X) = b.proj _ := read_send ..

def batchSquare :
    (batch H).Hom b (sense F) (sense G) where
  pull _ := Iso.refl _
  total _ := Iso.refl _
  pull_nat f := by
    erw [Category.comp_id, Category.id_comp]
    exact read_map _ f
  total_nat f := by
    erw [Category.comp_id, Category.id_comp]
    exact read_map _ f
  incl X := by
    erw [l.map_id, Category.id_comp, Category.comp_id]
    exact batch_incl ..
  proj X := by
    erw [l.map_id, Category.id_comp, Category.id_comp]
    exact (batch_proj ..).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ovate
