module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.DelayBasic
public import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Coloring for additive algorithms

Several arguments, notably those about deleted joins, construct cochains in
additive categories while keeping control on the allowed operations that enter.
Examples include a delay bound, equivariance, and smallness modulo an ideal. We
use a common interface for such requirements. Each object `X` in a diagram is
equipped with a "color", i.e., an additive subgroup of arrows from some test object
(or family of test objects) into `X`. We check that every operation used preserves
colors. No compatibility between colors of different objects is assumed.

For example, a delay requirement can be imposed via a potential (depth shift)
attached to each object. Test all objects and weights; the color at each object
consists of arrows with delay at least that object's potential minus the test
weight. A color-preserving arrow is exactly an arrow with delay at least the change
of potential. This file includes this translation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Preadditive

universe w w' v u

namespace BSD.SharedCat

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {I : Type w} {T : I → C} {X Y Z : C}

/-- A color on `X` (relative to a family `T` of tests): a family of subgroups
of maps into `X`. -/
abbrev Color (T : I → C) (X : C) := ∀ i, AddSubgroup (T i ⟶ X)

namespace Color

/-- A map is good if it preserves colors. -/
def Good (x : Color T X) (y : Color T Y) (f : X ⟶ Y) : Prop :=
  ∀ ⦃i⦄ ⦃h : T i ⟶ X⦄, h ∈ x i → h ≫ f ∈ y i


variable {x : Color T X} {y : Color T Y} {z : Color T Z}

namespace Good

@[simp] lemma zero : Good x y 0 :=
  fun i _ _ => by simp

@[simp] lemma id : Good x x (𝟙 _) :=
  fun _ _ h => by simpa using h

lemma comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : Good x y f) (hg : Good y z g) :
    Good x z (f ≫ g) :=
  fun _ _ h => by simpa using hg (hf h)

lemma add {f g : X ⟶ Y} (hf : Good x y f) (hg : Good x y g) :
    Good x y (f + g) :=
  fun i _ h => by simpa using (y i).add_mem (hf h) (hg h)

lemma neg {f : X ⟶ Y} (hf : Good x y f) :
    Good x y (-f) :=
  fun i _ h => by simpa using (y i).neg_mem (hf h)

lemma sub {f g : X ⟶ Y} (hf : Good x y f) (hg : Good x y g) :
    Good x y (f - g) :=
  fun i _ h => by simpa using (y i).sub_mem (hf h) (hg h)

lemma sum {ι : Type*} {s : Finset ι} {f : ι → (X ⟶ Y)} (h : ∀ i ∈ s, Good x y (f i)) :
    Good x y (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

lemma zsmul {f : X ⟶ Y} (hf : Good x y f) (n : ℤ) :
    Good x y (n • f) :=
  fun i _ h => by simpa [comp_zsmul] using (y i).zsmul_mem (hf h) n

end Good


/-- A good map that also reflects colors. -/
def Strict (x : Color T X) (y : Color T Y) (f : X ⟶ Y) : Prop :=
  ∀ ⦃i⦄ (h : T i ⟶ X), h ≫ f ∈ y i ↔ h ∈ x i

theorem Strict.good {f : X ⟶ Y} (hf : Strict x y f) : Good x y f :=
  fun _ h => (hf h).mpr

theorem Strict.cancel {f : Y ⟶ Z} (hf : Strict y z f) {g : X ⟶ Y} :
    Good x z (g ≫ f) → Good x y g :=
  fun hg _ _ h => (hf _).mp (by simpa using hg h)

theorem Strict.of_retract {f : X ⟶ Y} (hf : Good x y f) {g : Y ⟶ X}
    (hg : Good y x g) (h : f ≫ g = 𝟙 _) : Strict x y f :=
  fun _ _ => ⟨fun h' => by simpa [h] using hg h', fun h' => hf h'⟩

section induced

variable {J : Type*} {F : J → C} (π : ∀ j, X ⟶ F j) (c : ∀ j, Color T (F j))

/-- Color induced by a family of projections. -/
def induced : Color T X := fun i =>
  { carrier := {h | ∀ j, h ≫ π j ∈ c j i}
    zero_mem' := fun j => by simp
    neg_mem' := fun h j => by simpa using (c j i).neg_mem (h j)
    add_mem' := fun h h' j => by simpa using (c j i).add_mem (h j) (h' j) }


lemma mem_induced {i} {h : T i ⟶ X} :
    h ∈ induced π c i ↔ ∀ j, h ≫ π j ∈ c j i := Iff.rfl

lemma good_induced (j : J) : Good (induced π c) (c j) (π j) :=
  fun _ _ h => h j

lemma good_induced_iff {f : Y ⟶ X} :
    Good y (induced π c) f ↔ ∀ j, Good y (c j) (f ≫ π j) :=
  ⟨fun h _ => h.comp (good_induced ..),
    fun h _ _ hm j => by simpa using h j hm⟩

end induced

variable {J : Type w'} {S : J → C}

/-- Combine colors on separate tests, to impose two requirements. -/
def both (x : Color T X) (x' : Color S X) : Color (Sum.elim T S) X
  | .inl i => x i
  | .inr j => x' j

@[simp] lemma good_both {x' : Color S X} {y' : Color S Y} {f : X ⟶ Y} :
    Good (both x x') (both y y') f ↔ Good x y f ∧ Good x' y' f :=
  ⟨fun h => ⟨fun i => @h (.inl i), fun j => @h (.inr j)⟩,
    fun ⟨h,h'⟩ => by rintro (i|j); exact @h i; exact @h' j⟩

@[simp] lemma strict_both {x' : Color S X} {y' : Color S Y} {f : X ⟶ Y} :
    Strict (both x x') (both y y') f ↔ Strict x y f ∧ Strict x' y' f :=
  ⟨fun h => ⟨fun i => @h (.inl i), fun j => @h (.inr j)⟩,
    by rintro ⟨h,h'⟩ (i|j); exact @h i; exact @h' j⟩

section delay

variable [FDel C]

/-- Color of an object with potential `a`. -/
def delay (X : C) (a : ℝ) : Color (Prod.fst : C × ℝ → C) X := fun i =>
  { carrier := {h | Del (a - i.2) h}
    zero_mem' := Del.zero
    neg_mem' := Del.neg
    add_mem' := Del.add }

@[simp] theorem good_delay {a b : ℝ} {f : X ⟶ Y} :
    Good (delay X a) (delay Y b) f ↔ Del (b - a) f := by
  constructor
  · intro h
    have h0 : Del (a - a) (𝟙 X) := by simp
    simpa using (show Del (b - a) (𝟙 X ≫ f) from @h (X, a) _ h0)
  · intro h i g hg
    change Del (b - i.2) _
    exact Del.comp_of_le (a := a - i.2) hg h (le_of_eq (by abel))

end delay

end Color

end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
