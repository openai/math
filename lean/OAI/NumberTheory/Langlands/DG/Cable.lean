module

public import OAI.NumberTheory.Langlands.DG.ShapeCat

/-! # Hom elements bundled with endpoints -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

open CategoryTheory

/-- A pair of objects with a graded hom element. -/
structure Cable (C : DGCat) where
  x : C.Obj
  y : C.Obj
  val : C.hom x y

namespace Cable

variable {C D E : DGCat.{0}}

theorem ext {c d : Cable C} (h : c.x = d.x) (k : c.y = d.y) (e : c.val ≍ d.val) : c = d := by
  rcases c with ⟨_,_,_⟩
  rcases d with ⟨_,_,_⟩
  cases h
  cases k
  cases eq_of_heq e
  rfl

theorem val_inj {x y} {a b : C.hom x y}
    (h : (⟨x,y,a⟩ : Cable C) = ⟨x,y,b⟩) : a = b := by cases h; rfl

def map (F : Strict C D) (c : Cable C) : Cable D := ⟨_,_,F.map c.val⟩

theorem map_id (c : Cable C) : map (.id C) c = c := rfl

theorem map_comp (c : Cable C) (f : Strict C D) (g : Strict D E) :
    map (g.comp f) c = map g (map f c) := rfl

abbrev degree (c : Cable C) (n : ℤ) := Deg n c.val

def d (c : Cable C) : Cable C := ⟨_,_,(C.hom _ _).d c.val⟩

def cycle (c : Cable C) := c.d.val = 0

theorem map_d (F : Strict C D) (c : Cable C) : map F c.d = (map F c).d :=
  ext rfl rfl (heq_of_eq (F.map.d _).symm)


theorem cycle.map (F : Strict C D) {c : Cable C} (h : c.cycle) : (map F c).cycle := by
  change (D.hom _ _).d (F.map c.val) = 0
  rw [F.map.d,show (C.hom _ _).d c.val = 0 from h]
  exact map_zero _

variable {A B S : Shape}

abbrev pull (f : A ⟶ B) := map (f.pull C)
abbrev post (p : Strict C D) := map (p.post A)

theorem pull_id (c : Cable (A ⤇ C)) : pull (𝟙 A) c = c := by
  change map ((Shape.Hom.id A).pull C) c = c
  rw [Shape.Hom.id_pull,map_id]

theorem pull_comp (f : A ⟶ B) (g : B ⟶ S) (c : Cable (S ⤇ C)) :
    pull (f ≫ g) c = pull f (pull g c) := by
  change map ((g.comp f).pull C) c = _
  rw [Shape.Hom.comp_pull,map_comp]

theorem post_pull (p : Strict C D) (f : A ⟶ B) (c : Cable (B ⤇ C)) :
    post p (pull f c) = pull f (post p c) := by
  unfold post pull
  rw [←map_comp,←map_comp,p.post_pull]

end Cable
end OAI.NumberTheory.Langlands.DG
