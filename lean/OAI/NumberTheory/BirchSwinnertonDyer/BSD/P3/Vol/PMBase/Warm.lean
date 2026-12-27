module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Scalar
public import Mathlib.CategoryTheory.Quotient.Preadditive

/-!
# Strict positive delay in PM via a central scalar

The rapid arrows used for evaluation, coevaluation and the negative
differential will be divisible (in positive one-sided soft PM)
by a detected exponential of strictly positive time.
Here is the ideal for a specified time, and reduction modulo this
scalar. (For the quotient construction cf. `OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Near`.)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.PMBase

open CategoryTheory Log

variable {I : Type*} {C : Type*} [Category* C] [Preadditive C] [Linear ℝ C]
  [CostCat C] [CostLinear ℝ C] {W : C}
  (A : PMBase W I) {X Y Z : A.Cat} {a : ℝ}

/-- Divisibility by the indicated time scalar. -/
def Heated (ha : A.Allows a) (f : X ⟶ Y) : Prop :=
  ∃ g : X ⟶ Y, g ≫ A.time Y ha = f

def Warm (f : X ⟶ Y) : Prop :=
  ∃ (a : ℝ) (_ : 0 < a) (ha : A.Allows a), A.Heated ha f

variable {A} {ha : A.Allows a} {f g : X ⟶ Y}

namespace Heated

lemma warm (h : A.Heated ha f) (pos : 0 < a) : A.Warm f := ⟨_,pos,ha,h⟩

lemma zero : A.Heated ha (0 : X ⟶ Y) := ⟨0,Limits.zero_comp ..⟩

lemma add (h : A.Heated ha f) (k : A.Heated ha g) : A.Heated ha (f + g) := by
  obtain ⟨x,rfl⟩ := h
  obtain ⟨y,rfl⟩ := k
  exact ⟨x+y,Preadditive.add_comp ..⟩

lemma neg (h : A.Heated ha f) : A.Heated ha (-f) := by
  obtain ⟨x,rfl⟩ := h
  exact ⟨-x,Preadditive.neg_comp ..⟩

lemma pre (x : Z ⟶ X) (h : A.Heated ha f) : A.Heated ha (x ≫ f) := by
  obtain ⟨y,rfl⟩ := h
  exact ⟨x ≫ y,Category.assoc ..⟩

lemma post (h : A.Heated ha f) (x : Y ⟶ Z) : A.Heated ha (f ≫ x) := by
  obtain ⟨y,rfl⟩ := h
  exact ⟨y ≫ x, by rw [Category.assoc, ← time_natural, Category.assoc]⟩

lemma reindex {J : Type*} {B : PMBase W J} {r : J → I}
    (h : A.Heated ha f) (p : Reindex A.ctrl r B.ctrl)
    (ha' : B.Allows a) : B.Heated ha' (p.functor.map f) := by
  obtain ⟨x,rfl⟩ := h
  exact ⟨_, (p.functor.map_comp x (A.time Y ha)).symm⟩

end Heated

lemma Warm.pre (x : Z ⟶ X) (h : A.Warm f) : A.Warm (x ≫ f) :=
  let ⟨_,pos,_,k⟩ := h; (k.pre x).warm pos

lemma Warm.post (h : A.Warm f) (x : Y ⟶ Z) : A.Warm (f ≫ x) :=
  let ⟨_,pos,_,k⟩ := h; (k.post x).warm pos

variable (A ha)

/-- Congruence modulo the scalar. -/
def chill : HomRel A.Cat := fun _ _ x y => A.Heated ha (x-y)

instance : Congruence (A.chill ha) where
  equivalence := by
    intro _ _
    unfold chill
    exact ⟨fun _ => by rw [sub_self]; exact .zero,
      fun h => by rw [← neg_sub]; exact h.neg,
      fun h k => by simpa using h.add k⟩
  comp_left := by
    unfold chill
    intros _ _ _ _ _ _ h
    rw [← Preadditive.comp_sub]
    exact h.pre _
  comp_right := by
    unfold chill
    intros _ _ _ _ _ _ h
    rw [← Preadditive.sub_comp]
    exact h.post _

lemma chill_add (x y z w : X ⟶ Y) (h : A.chill ha x y) (k : A.chill ha z w) :
    A.chill ha (x+z) (y+w) := by
  unfold chill
  rw [add_sub_add_comm]
  exact Heated.add h k

instance : Preadditive (CategoryTheory.Quotient (A.chill ha)) :=
  Quotient.preadditive _ (fun _ _ => A.chill_add ha)

abbrev cool := Quotient.functor (A.chill ha)
instance : (A.cool ha).Additive := Quotient.functor_additive _ (fun _ _ => A.chill_add ha)

lemma heated_iff (x : X ⟶ Y) : A.Heated ha x ↔ (A.cool ha).map x = 0 := by
  rw [← (A.cool ha).map_zero, Quotient.functor_map_eq_iff]
  unfold chill
  rw [sub_zero]

lemma cool_time (X) : (A.cool ha).map (A.time X ha) = 0 :=
  (A.heated_iff ha _).mp ⟨𝟙 _, Category.id_comp _⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.PMBase
