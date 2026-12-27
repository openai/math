module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spiral.Shape
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Reverb.Axis
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Sound
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Program
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Complex
public import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.Down

/-!
# From raw tests to a recurrence, and its limit-axis equation

A junction identifies a raw system, pulled to recurrence test stars,
with the star system of a recurrence (on test arrows). From this we can
give a finite recipe for a projection map: formally evaluating at centers,
following through the junction, then the local readout to lanes. It is
clearly natural in intertwining arrows, and we specify that it is a
quasi-isomorphism by giving an axis with that recipe.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spiral

open _root_.CategoryTheory CategoryTheory Limits P3.Stars P3.Raw P3.Paired Reverb
open Rope (Sys Lines program)

variable {P : Rope.Config} {e : ℕ ↪o ℝ} {D : Set ℝ} {n : Node}
  {A B : Type*} [Category* A] [Category* B]
  {r : Ready P e D n} {X : Subtype (n.Ok D) ⥤ A} {R : Sys P A}

/-- Identify tests with recurrence stars. -/
structure Junction (r : Ready P e D n) (X : Subtype (n.Ok D) ⥤ A)
    (R : Sys P A) where
  jet (a : Rope.Test P) : X.obj (r.test a) ⟶ R.obj a
  iso (a) : IsIso (jet a)
  naturality {a b} (h : a ≤ b) :
    X.map (homOfLE (r.mono h)) ≫ jet b = jet a ≫ R.arr h

namespace Junction

attribute [instance] Junction.iso
attribute [reassoc] Junction.naturality

variable [Abelian A] [Abelian B] {y : A ⥤ B} [y.Additive]
  [HasLimitsOfShape ℕᵒᵖ B]
variable (j : Junction r X R) (F : FaceLimit (X ⋙ y))

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

variable (r) in
/-- Projection to a test. -/
abbrev watch (a : Rope.Test P) :
    F.diagram.obj ((r.test a).val.face) ⟶ y.obj (X.obj (r.test a)) :=
  F.proj (r.test a) Finset.Subset.rfl

variable (r) in
/-- Tap of a test (type-annotated in the image of y). -/
abbrev intake (d k : ℤ) (a : Rope.Test P) :
    ((whole e d).obj F.diagram).X k ⟶ y.obj (X.obj (r.test a)) :=
  tap e d F k (r.test a)

/-- Conditions to apply the axis comparison. -/
structure Standing (j : Junction r X R) (F : FaceLimit (X ⋙ y)) : Prop where
  laws : R.Laws
  sx : Subdivision (X ⋙ y)
  epi (a : Rope.Test P) : Epi (F.proj (r.test a) Finset.Subset.rfl)

/-- Projection recipe in degree k to paired degree m, used for k=m+d. -/
def flash (Y : Pair A ℤ) (L : Lines R Y.R) (d k m : ℤ) :
    ((whole e d).obj F.diagram).X k ⟶ y.obj (Y.complex.X m) :=
  ∑ i, intake r F d k (P.cell 1 m i) ≫
    y.map (j.jet _ ≫ (program P).read L (std _) m i)

variable (Y : Pair A ℤ) (L : Lines R Y.R)

variable (e) in
abbrev Arise := Axis y ((tower e 0).obj F.diagram) Y.complex
variable (e) in
abbrev Alight := Axis y ((tower e (-1)).obj F.diagram)
  (CochainComplex.down.obj Y.complex)

/-- The projection recipe gives an axis, both in face-card grading and down. -/
structure HasProjection : Prop where
  up : ∃ a : Arise e F Y, ∀ k, a.hom.f k = j.flash F Y L 0 k k
  down : ∃ a : Alight e F Y, ∀ k, a.hom.f k = j.flash F Y L (-1) k (k+1)

/-- Correctness: in particular provides paired complexes by
`Rope.Script.Sound.pair`, then the comparison `HasProjection` for them. -/
structure Result : Prop where
  sound : (program P).Sound R
  sees {Y : Pair A ℤ} {L : Lines R Y.R} :
    (program P).Realizes Y L → j.HasProjection F Y L

section Pick
variable {j F Y L} (h : j.HasProjection F Y L)

def HasProjection.arise : Arise e F Y := h.up.choose
def HasProjection.alight : Alight e F Y := h.down.choose

lemma HasProjection.arise_f (k) :
    h.arise.hom.f k = j.flash F Y L 0 k k :=
  h.up.choose_spec k

lemma HasProjection.alight_f (k) :
    h.alight.hom.f k = j.flash F Y L (-1) k (k+1) :=
  h.down.choose_spec k

end Pick

variable {n' : Node} {r' : Ready P e D n'}
  {X' : Subtype (n'.Ok D) ⥤ A} {R' : Sys P A}
  (j' : Junction r' X' R') (F' : FaceLimit (X' ⋙ y))

/-- A comparison of faces linking on recurrence tests to a system map. -/
def Link (u : F.diagram ⟶ F'.diagram) (p : R ⟶ R') : Prop :=
  ∀ a, ∃ w : X.obj (r.test a) ⟶ X'.obj (r'.test a),
    u.app _ ≫ watch r' F' a = watch r F a ≫ y.map w ∧
    w ≫ j'.jet a = j.jet a ≫ p.app a

variable {j F Y L j' F'} {Y' : Pair A ℤ} {L' : Lines R' Y'.R}
  {u : F.diagram ⟶ F'.diagram} {p : R ⟶ R'}
  (a : Link j F j' F' u p)
  (v : Y ⟶ Y') (b : L.Inter L' p v.f)
include a b

omit [y.Additive] in
lemma Link.flash (d k m) :
    ((whole e d).map u).f k ≫ j'.flash F' Y' L' d k m =
      j.flash F Y L d k m ≫ y.map (((Pair.complexFunctor A ℤ).map v).f m) := by
  rw [Junction.flash, Junction.flash, Preadditive.comp_sum, Preadditive.sum_comp]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  obtain ⟨w,hw,e'⟩ := a (P.cell 1 m i)
  let v' := ((Pair.complexFunctor A ℤ).map v).f m
  have q : w ≫ j'.jet _ ≫ (program P).read L' (std _) m i =
      (j.jet _ ≫ (program P).read L (std _) m i) ≫ v' := by
    rw [← Category.assoc, e', Category.assoc, Category.assoc]
    exact congrArg (j.jet _ ≫ ·)
      (b.read (program P) (std _) (std _) m i).symm
  have f : ((whole e d).map u).f k ≫ intake r' F' d k (P.cell 1 m i) =
      intake r F d k (P.cell 1 m i) ≫ y.map w :=
    map_tap e d F k F' u _ _ _ _ hw
  rw [← Category.assoc, f, Category.assoc, ← Functor.map_comp, Category.assoc,
    ← Functor.map_comp, q]

variable (h : j.HasProjection F Y L) (h' : j'.HasProjection F' Y' L')

lemma Link.arise :
    h.arise.Square h'.arise ((tower e 0).map u) ((Pair.complexFunctor A ℤ).map v) := by
  ext k
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, h'.arise_f, h.arise_f]
  exact a.flash v b ..

lemma Link.alight :
    h.alight.Square h'.alight ((tower e (-1)).map u)
      (CochainComplex.down.map ((Pair.complexFunctor A ℤ).map v)) := by
  ext k
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, h'.alight_f, h.alight_f]
  exact a.flash v b ..

end Junction
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spiral
