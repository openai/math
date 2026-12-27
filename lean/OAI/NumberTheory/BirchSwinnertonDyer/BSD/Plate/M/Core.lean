module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Band
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.BQ
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Elementary

/-!
# Core specification for PathMark class calculus

`Cell` specifies how to compose graded arrows and lift diagram morphisms.
`Core` adds Betti pullback and requires that a pure arrow inducing a
Betti isomorphism have an inverse of opposite bidegree. The
[canonical model](Inside/Model.lean) realizes these laws.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

namespace M

abbrev Obj := Dia (QP ℚ)

/-- The point as an object. -/
abbrev point : Obj := Dia.of (QP.trivial ℚ)

namespace Inside

/-- Graded arrow calculus, before realizations or tensor. -/
structure Cell where
  hom : Obj → Obj → Band
  lift : ∀ {X Y : Obj} {i}, X.Hom Y i →+ hom X Y
  comp : ∀ {X Y Z}, hom X Y →+ hom Y Z →+ hom X Z
  lift_pure : ∀ {X Y : Obj} {i} (u : X.Hom Y i), (hom ..).Pure (i,0) (lift u)
  lift_seq : ∀ {X Y Z : Obj} {i j} (u : X.Hom Y i) (v : Y.Hom Z j),
    lift (u.seq v) = comp (lift u) (lift v)
  assoc : ∀ {X Y Z W} (f : hom X Y) (g : hom Y Z) (h : hom Z W),
    comp (comp f g) h = comp f (comp g h)
  id_comp : ∀ {X Y} (f : hom X Y), comp (lift X.id) f = f
  comp_id : ∀ {X Y} (f : hom X Y), comp f (lift Y.id) = f
  pure_comp : ∀ {X Y Z} {p q : Grid} {f : hom X Y} {g : hom Y Z},
    (hom ..).Pure p f → (hom ..).Pure q g → (hom ..).Pure (p+q) (comp f g)


open Function

/-- A sufficient condition for the Betti map of a diagram arrow to be
a split injection respecting realization structures. -/
def Split {A X : Obj} (s : A ⟶ᵈ X) : Prop :=
  ∀ i, ¬ X.BQ.Vanishes i →
    ∃ W : Obj, ∃ t : W ⟶ᵈ A, Bijective ((t ≫ᵈ s).BQ.slice i)

/-- For a pure map of co-degree `a` to descend through `s`: require its pull
carry into the range, and that relevant edge degrees contain no cokernel.
(Somewhat crude criterion, sufficient for the Chern class argument.) -/
def Fits {A X : Obj} (s : A ⟶ᵈ X) (a : ℤ) (Y : Obj) (f : Y.BQ →ₗ[ℚ] A.BQ) : Prop :=
  (∀ y, ∃ x, s.BQ x = f y) ∧
  ∀ i, ¬ Y.BQ.Vanishes i → ∀ z, A.BQ.Deg (i+a-1) z → ∃ x, s.BQ x = z

/-- Core specification, including data for right tensoring.
Tensor laws and edge calculus specified separately. -/
structure Core extends Cell where
  pull : ∀ {X Y}, hom X Y →+ (Y.BQ →ₗ[ℚ] X.BQ)
  pull_lift : ∀ {X Y : Obj} {i} (u : X.Hom Y i) (x), pull (lift u) x = u.BQ x
  pull_comp : ∀ {X Y Z} (f : hom X Y) (g : hom Y Z) (x),
    pull (comp f g) x = pull f (pull g x)

  degree : ∀ {X Y p} {f : hom X Y},
    (hom ..).Pure p f → Y.BQ.OfDeg X.BQ p.1 (pull f)
  right : ∀ {X Y} (Z : Obj), hom X Y →+ hom (X.tensor Z) (Y.tensor Z)
  iso : ∀ {X Y p} {f : hom X Y},
    (hom ..).Pure p f → Bijective (pull f) →
    ∃ g, (hom ..).Pure (-p) g ∧ comp f g = lift X.id ∧ comp g f = lift Y.id
  pad : ∀ (X : Obj) (p : Grid), 0 ≤ p.2 →
    ∃ Y, ∃ f : hom Y X, (hom ..).Pure p f ∧ Bijective (pull f)
  gap : ∀ {X Y p} {f : hom X Y},
    (hom ..).Pure p f → pull f = 0 →
    (∀ i, ¬ Y.BQ.Vanishes i → X.BQ.Vanishes (i+p.1-1)) → f = 0
  gm : ∃ f : hom (Dia.of (QP.gm ℚ)) point,
    (hom ..).Pure (1,1) f ∧ pull f ≠ 0
  descend : ∀ {A X Y : Obj} {s : A ⟶ᵈ X}, Split s →
    ∀ {p} {f : hom A Y}, (hom ..).Pure p f → Fits s p.1 Y (pull f) →
    ∃ g, (hom ..).Pure p g ∧ comp (lift s) g = f
  epi : ∀ {A X Y : Obj} {s : A ⟶ᵈ X}, Split s →
    ∀ {p} {f : hom X Y}, (hom ..).Pure p f → comp (lift s) f = 0 → f = 0
  epi_right : ∀ {A X Y Z : Obj} {s : A ⟶ᵈ X}, Split s →
    ∀ {p} {f : hom (X.tensor Z) Y}, (hom ..).Pure p f →
      comp (right Z (lift s)) f = 0 → f = 0

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside
