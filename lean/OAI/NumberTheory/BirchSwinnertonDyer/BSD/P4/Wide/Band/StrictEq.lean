module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.Hom.BandStrict
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Tame

/-!
# Literal identification of bands

`Band.Hom.StrictEq` is stronger than `StrictIso`: the bands agree
literally and the morphism is the induced one. `Band.Hom.Same`
is heterogeneous equality of arrows (including equality of domains
and codomains). A commuting square with strict equalities as its two
vertical arrows gives sameness of the horizontal arrows. In particular
all tameness conditions automatically transfer: this doesn't even need
any control of the input data specifying the vertical arrows.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.P4.Wide.Band

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]

section
variable {X Y Z W : Band C}

namespace Hom

/-- The morphism is the identity associated to an equality of bands. -/
structure StrictEq (f : X ⟶ Y) : Prop where
  obj : X = Y
  eq : f = eqToHom obj

/-- Literal agreement of band morphisms. -/
inductive Same : {X Y Z W : Band C} → (X ⟶ Y) → (Z ⟶ W) → Prop where
  | refl {X Y : Band C} (f : X ⟶ Y) : Same f f

namespace Same

variable {f : X ⟶ Y} {g : Z ⟶ W}

lemma src (h : Same f g) : X = Z := by cases h; rfl

lemma tgt (h : Same f g) : Y = W := by cases h; rfl

lemma symm (h : Same f g) : Same g f := by cases h; exact .refl _


lemma trans {A B : Band C} {k : A ⟶ B} (h : Same f g) (h' : Same g k) : Same f k := by
  cases h
  exact h'

lemma heq (h : Same f g) : HEq f g := by cases h; rfl

lemma eq {f' : X ⟶ Y} (h : Same f f') : f = f' := eq_of_heq h.heq

lemma comm (h : Same f g) : f ≫ eqToHom h.tgt = eqToHom h.src ≫ g := by cases h; simp

lemma allows (h : Same f g) : f.Allows = g.Allows := by cases h; rfl

lemma fits (h : Same f g) : f.Fits = g.Fits := by cases h; rfl

lemma app (h : Same f g) {k k' l l'} {hk : f.Allows k k'} {hl : f.Allows l l'}
    {hk' : g.Allows k k'} {hl' : g.Allows l l'} :
    HEq (f.app hk hl) (g.app hk' hl') := by cases h; rfl

lemma app_comm (h : Same f g) {k k' l l'} (hk : f.Allows k k') (hl : f.Allows l l')
    (hk' : g.Allows k k') (hl' : g.Allows l l') :
    f.app hk hl ≫ eqToHom (by rw [h.tgt]) = eqToHom (by rw [h.src]) ≫ g.app hk' hl' := by
  cases h; simp

end Same
namespace StrictEq

variable {f : X ⟶ Y} {g : Y ⟶ Z}

lemma id (X : Band C) : StrictEq (𝟙 X) := ⟨rfl, rfl⟩

lemma strictIso (h : StrictEq f) : f.StrictIso := by
  rcases h with ⟨rfl,rfl⟩
  exact StrictIso.id X


lemma fits (h : StrictEq f) : f.Fits 1 := h.strictIso.fits

lemma B (h : StrictEq f) (k l) : X.B k l = Y.B k l := by rw [h.obj]

lemma app (h : StrictEq f) (k l) :
    f.app (h.fits.refl k) (h.fits.refl l) = eqToHom (h.B k l) := by
  rcases h with ⟨rfl,rfl⟩
  exact app_id_self ..

lemma comp (h : StrictEq f) (h' : StrictEq g) : StrictEq (f ≫ g) := by
  rcases h with ⟨rfl,rfl⟩
  simpa using h'

lemma cancel (h : StrictEq f) (h' : StrictEq (f ≫ g)) : StrictEq g := by
  rcases h with ⟨rfl,rfl⟩
  simpa using h'

lemma square {p : X ⟶ Z} {q : Y ⟶ W} {a : Z ⟶ W}
    (hp : StrictEq p) (hq : StrictEq q) (e : f ≫ q = p ≫ a) :
    Same f a := by
  rcases hp with ⟨rfl,rfl⟩
  rcases hq with ⟨rfl,rfl⟩
  simp at e
  subst a
  exact .refl _


private lemma band_eq (e : ∀ k l, X.B k l = Y.B k l)
    (h : ∀ ⦃i j k l⦄ (a : k ≤ i) (b : l ≤ j),
      X.tr a b ≫ eqToHom (e k l) = eqToHom (e i j) ≫ Y.tr a b) : X = Y := by
  have e₀ : X.B = Y.B := by funext; apply e
  rcases X with ⟨⟨BX,tX,_⟩,_⟩
  rcases Y with ⟨⟨BY,tY,_⟩,_⟩
  change BX = BY at e₀
  subst BY
  have : @tX = @tY := by
    funext i j k l a b
    simpa using h a b
  subst tY
  rfl

lemma of_app (hf : f.Fits 1) (e : ∀ k l, X.B k l = Y.B k l)
    (h : ∀ k l, f.app (hf.refl k) (hf.refl l) = eqToHom (e k l)) : StrictEq f := by
  have z : X = Y := band_eq e fun _ _ _ _ a b => by rw [← h, ← h]; exact hf.naturality a b
  subst Y
  refine ⟨rfl, ext_strict hf (Fits.id X) fun k l => ?_⟩
  simp [h]

end StrictEq
end Hom
end

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.Hom

variable {I : Type} {T : TameSys C} {u' : I → ℝ} {X Y Z W : I → Band C}
  {f : ∀ i, X i ⟶ Y i} {g : ∀ i, Z i ⟶ W i}


lemma same_family
    {P : {x y : I → Band C} → (∀ i, x i ⟶ y i) → Prop}
    (h : P f) (e : ∀ i, Same (f i) (g i)) : P g := by
  have ex : X = Z := funext fun i => (e i).src
  have ey : Y = W := funext fun i => (e i).tgt
  subst Z; subst W
  have eg : f = g := funext fun i => (e i).eq
  exact eg ▸ h

lemma MapTest.same (h : MapTest T u' f) (e : ∀ i, Same (f i) (g i)) : MapTest T u' g :=
  same_family (P := @MapTest _ _ _ _ T u') h e

lemma MapTame.same (h : MapTame T u' f) (e : ∀ i, Same (f i) (g i)) : MapTame T u' g :=
  same_family (P := @MapTame _ _ _ _ T u') h e

end BSD.P4.Wide.Band

end OAI.NumberTheory.BirchSwinnertonDyer
