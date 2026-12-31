module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Coeff

/-!
# Transitions between spaces with coefficients
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Coeff

open CategoryTheory

variable {X Y Z U V W : Spc}

/-- Pullback followed by coefficient change. -/
structure Step (A : Coeff X) (B : Coeff Y) where
  f : Y ⟶ X
  τ : (A.pull f).Hom B

namespace Step
variable {A : Coeff X} {B : Coeff Y} {C : Coeff Z}
variable (t : A.Step B) (s : B.Step C)

/-- Composition, in transition order. -/
def next : A.Step C where
  f := s.f ≫ t.f
  τ := s.τ.comp (t.τ.pull s.f)

def pull (A : Coeff X) (f : Y ⟶ X) : A.Step (A.pull f) := ⟨f, id _⟩

variable {u : U ⟶ X} {v : V ⟶ Y} {w : W ⟶ Z}

def cross (g : V ⟶ U) (e : g ≫ u = v ≫ t.f) :
    (A.val u).Hom (B.val v) :=
  (t.τ.app v).comp (A.res g e)

abbrev run : A.Ob.Hom B.Ob := t.cross t.f rfl

lemma cross_congr {g g' : V ⟶ U} (h : g = g') (e : g ≫ u = v ≫ t.f) :
    t.cross g e = t.cross g' (h ▸ e) := by subst g'; rfl

lemma cross_res {u' : W ⟶ X} (g : V ⟶ U) (e : g ≫ u = v ≫ t.f)
    (h : U ⟶ W) (d : h ≫ u' = u) :
    (t.cross g e).comp (A.res h d) =
      t.cross (g ≫ h) (by rw [Category.assoc, d, e]) := by
  ext i x
  exact congrArg _ (A.res_res h g d e i x)

lemma res_cross (g : V ⟶ U) (e : g ≫ u = v ≫ t.f)
    {v' : W ⟶ Y} (h : W ⟶ V) (d : h ≫ v = v') :
    (B.res h d).comp (t.cross g e) =
      t.cross (h ≫ g) (by rw [Category.assoc, e, ← d]; rfl) := by
  subst v'
  ext i x
  exact (t.τ.natural ..).trans (congrArg _ (A.res_res g h e rfl i x))

lemma cross_cross (g : V ⟶ U) (e : g ≫ u = v ≫ t.f)
    (h : W ⟶ V) (d : h ≫ v = w ≫ s.f) :
    (s.cross h d).comp (t.cross g e) =
      (t.next s).cross (h ≫ g)
        (by rw [Category.assoc, e, ← Category.assoc, d]; rfl) :=
  congrArg ((s.τ.app w).comp ·) (t.res_cross g e h d)

def over (g : V ⟶ U) (e : g ≫ u = v ≫ t.f) :
    (A.pull u).Step (B.pull v) where
  f := g
  τ := {
    app := fun a => t.cross (𝟙 _) (by rw [Category.id_comp]; exact congrArg (a ≫ ·) e)
    natural := by
      intro W T a b i x
      have c : 𝟙 _ ≫ a ≫ g ≫ u = (a ≫ v) ≫ t.f := by
        rw [Category.id_comp, e]; rfl
      have d : 𝟙 _ ≫ b ≫ a ≫ g ≫ u = (b ≫ a ≫ v) ≫ t.f := by
        rw [Category.id_comp, e]; rfl
      exact congrArg (fun m : Cx.Hom .. => m.f i x)
        ((t.res_cross _ c b rfl).trans (t.cross_res _ d b rfl).symm)
  }

lemma pull_res {W' : Spc} {a : W ⟶ U} {b : W' ⟶ U}
    (A : Coeff X) (u : U ⟶ X) (h : W' ⟶ W) (d : h ≫ a = b) :
    (A.pull u).res h d =
      A.res h (u := a ≫ u) (v := b ≫ u) (by rw [← d]; rfl) := by subst b; rfl

lemma over_cross {W' : Spc} {a : W ⟶ U} {b : W' ⟶ V}
    (g : V ⟶ U) (e : g ≫ u = v ≫ t.f)
    (h : W' ⟶ W) (d : h ≫ a = b ≫ g) :
    (t.over g e).cross h (u := a) (v := b) d =
      t.cross h (u := a ≫ u) (v := b ≫ v)
        (by rw [← Category.assoc, d, Category.assoc, e]; rfl) := by
  have c : 𝟙 _ ≫ (b ≫ g) ≫ u = (b ≫ v) ≫ t.f := by
    rw [Category.id_comp, Category.assoc, e]; rfl
  change (t.cross _ c).comp ((A.pull u).res h d) = _
  rw [pull_res, cross_res]
  rfl

lemma over_run (g : V ⟶ U) (e : g ≫ u = v ≫ t.f) :
    (t.over g e).run = t.cross g e :=
  t.over_cross (a := 𝟙 _) (b := 𝟙 _) g e g rfl

end Step
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Coeff
