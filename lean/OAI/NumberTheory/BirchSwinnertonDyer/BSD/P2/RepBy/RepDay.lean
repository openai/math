module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RepBy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BiAdd.Coherence

/-!
# Represented Day products

Representative arrows for biadditive products of representatives,
and coherence formulas.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RepBy
open _root_.CategoryTheory CategoryTheory SharedCat

universe h
variable {P Q R P' Q' R' : Type*} [Category.{h} P] [Category.{h} Q] [Category.{h} R]
  [Category.{h} P'] [Category.{h} Q'] [Category.{h} R']
  [Preadditive P] [Preadditive Q] [Preadditive R]
  [Preadditive P'] [Preadditive Q'] [Preadditive R']

variable {X X' : Obj P} {Y Y' : Obj Q} {x x' : P} {y y' : Q}
variable (r : RepBy X x) (s : RepBy Y y) (r' : RepBy X' x') (s' : RepBy Y' y')

variable (μ : BiAdd P Q R)

def day : RepBy (μ.day.obj X Y) (μ.obj x y) :=
  ⟨μ.day.iso r.iso s.iso⟩

lemma day_iso : (r.day s μ).iso = μ.day.iso r.iso s.iso := rfl

lemma map_day (a : x ⟶ x') (b : y ⟶ y') :
    (reps R).map (μ.map a b) = μ.day.map ((reps P).map a) ((reps Q).map b) :=
  (Category.id_comp _).symm.trans ((μ.dayReps.naturality a b).symm.trans
    (Category.comp_id _))

variable {r s r' s'} in
lemma Rel.day {f : X ⟶ X'} {g : Y ⟶ Y'} {a : x ⟶ x'} {b : y ⟶ y'}
    (hf : r.Rel r' f a) (hg : s.Rel s' g b) :
    (r.day s μ).Rel (r'.day s' μ) (μ.day.map f g) (μ.map a b) := by
  have h := congrArg₂ μ.day.map hf.hom hg.hom
  rw [μ.day.map_comp, μ.day.map_comp] at h
  rw [Rel, map_day]
  exact h

lemma day_send (f : X ⟶ X') (g : Y ⟶ Y') :
    (r.day s μ).send (r'.day s' μ) (μ.day.map f g) = μ.map (r.send r' f) (s.send s' g) :=
  ((r.rel_send r' f).day μ (s.rel_send s' g)).send

lemma day_back (a : x ⟶ x') (b : y ⟶ y') :
    (r.day s μ).back (r'.day s' μ) (μ.map a b) = μ.day.map (r.back r' a) (s.back s' b) :=
  ((r.rel_back r' a).day μ (s.rel_back s' b)).back

/-- Freezing a represented second argument, Day is change. -/
def freezeRight : μ.day.right Y ≅ Obj.change (μ.right y) :=
  μ.day.flip.toFunctor.mapIso s.iso ≪≫ μ.dayRightReps y

lemma freezeRight_hom (X : Obj P) : (s.freezeRight μ).hom.app X =
    μ.day.map (𝟙 _) s.iso.hom := Category.comp_id _

@[simp] lemma day_right_refl : r.day (refl y) μ = r.change (μ.right y) := by
  apply RepBy.ext
  apply Iso.ext
  exact (Category.comp_id _).symm.trans
    (((μ.dayRightReps y).hom.naturality r.iso.hom).trans (Category.id_comp _))

lemma rel_freezeRight :
    (r.day s μ).Rel (r.change (μ.right y)) ((s.freezeRight μ).hom.app X) (𝟙 _) := by
  have h := (Rel.id r).day μ (Rel.iso s)
  rw [day_right_refl, BiAdd.map_id] at h
  rw [freezeRight_hom]
  exact h

/-- Freezing a represented first argument, Day is change. -/
def freezeLeft : μ.day.left X ≅ Obj.change (μ.left x) :=
  μ.day.toFunctor.mapIso r.iso ≪≫ μ.dayLeftReps x

lemma freezeLeft_hom (Y : Obj Q) : (r.freezeLeft μ).hom.app Y =
    μ.day.map r.iso.hom (𝟙 _) := Category.comp_id _

@[simp] lemma day_left_refl : (refl x).day s μ = s.change (μ.left x) := by
  apply RepBy.ext
  apply Iso.ext
  exact (Category.comp_id _).symm.trans
    (((μ.dayLeftReps x).hom.naturality s.iso.hom).trans (Category.id_comp _))

lemma rel_freezeLeft :
    (r.day s μ).Rel (s.change (μ.left x)) ((r.freezeLeft μ).hom.app Y) (𝟙 _) := by
  have h := (Rel.iso r).day μ (Rel.id s)
  rw [day_left_refl, BiAdd.map_id] at h
  rw [freezeLeft_hom]
  exact h

variable {μ}

section
variable {ν : BiAdd P' Q' R'} {F : P ⥤ P'} {G : Q ⥤ Q'} {H : R ⥤ R'}
variable [F.Additive] [G.Additive] [H.Additive]

lemma compare_repr (e : μ.Compare ν F G H) (x : P) (y : Q) :
    (reps R').map (e.app x y).hom =
      (e.day.app ((reps P).obj x) ((reps Q).obj y)).hom := by
  rfl

lemma rel_compare (e : μ.Compare ν F G H) :
    ((r.change F).day (s.change G) ν).Rel ((r.day s μ).change H)
      (e.day.app X Y).hom (e.app x y).hom := by
  rw [Rel,compare_repr]
  exact (e.day.naturality r.iso.hom s.iso.hom).symm

end

section
variable {ν : BiAdd Q P' Q'} {ρ : BiAdd R P' R'} {σ : BiAdd P Q' R'}

lemma assoc_repr (e : μ.Assoc ν ρ σ) (x : P) (y : Q) (z : P') :
    (reps R').map (e.app x y z).hom =
      (e.day.app ((reps P).obj x) ((reps Q).obj y) ((reps P').obj z)).hom := by
  rfl

lemma rel_assoc (e : μ.Assoc ν ρ σ) {Z : Obj P'} {z} (t : RepBy Z z) :
    ((r.day s μ).day t ρ).Rel (r.day (s.day t ν) σ)
      (e.day.app X Y Z).hom (e.app x y z).hom := by
  rw [Rel,assoc_repr]
  exact (e.day.naturality r.iso.hom s.iso.hom t.iso.hom).symm

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RepBy
