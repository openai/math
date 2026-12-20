module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# Palette of wire keys

Internal to `string_diagram`. A `Palette` assigns an object `P S` to
each set (bitmask) of live wires and an associative/commutative,
unital merger to each disjoint union. Once given such a palette and
assigned colors (wire keys), each occurrence of tensor structure
can be dealt with independently. In particular this gets us
compact proofs for structural maps permuting wires.

The `Tree` combinators let the tactic set up a palette by iterating
the strong symmetric monoidal tensor functor (so we don't need a
separate coherence theorem).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.Cat.Wire

open CategoryTheory Category MonoidalCategory

structure Part (a b c : ℕ) : Prop where
  disj : a &&& b = 0
  union : a ||| b = c

variable {a b c : ℕ}

theorem Part.zero (a : ℕ) : Part 0 a a := ⟨by simp, by simp⟩

theorem Part.symm (h : Part a b c) : Part b a c :=
  ⟨(Nat.and_comm ..).trans h.disj, (Nat.or_comm ..).trans h.union⟩

universe v u

structure Palette (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] where
  obj : ℕ → C
  merge {a b c : ℕ} (h : Part a b c) : obj a ⊗ obj b ≅ obj c
  emp : 𝟙_ C ≅ obj 0
  assoc {a b c ab bc t : ℕ} (i : Part a b ab) (j : Part ab c t)
      (k : Part b c bc) (l : Part a bc t) :
      (merge i).hom ▷ obj c ≫ (merge j).hom =
      (α_ _ _ _).hom ≫ obj a ◁ (merge k).hom ≫ (merge l).hom
  braid {a b c : ℕ} (i : Part a b c) :
      (β_ _ _).hom ≫ (merge i.symm).hom = (merge i).hom
  left (a : ℕ) :
      emp.hom ▷ obj a ≫ (merge (.zero a)).hom = (λ_ _).hom

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

theorem Palette.right (P : Palette C) (a : ℕ) :
    P.obj a ◁ P.emp.hom ≫ (P.merge (Part.zero a).symm).hom = (ρ_ _).hom := by
  rw [← P.braid (Part.zero a).symm,
    BraidedCategory.braiding_naturality_right_assoc, P.left, braiding_leftUnitor]

namespace Leaf

def obj (X : C) : Bool → C
  | false => 𝟙_ C
  | true => X

inductive Add : Bool → Bool → Bool → Prop
  | ff : Add false false false
  | ft : Add false true true
  | tf : Add true false true

def merge (X : C) (a b c : Bool) (h : Add a b c) :
    obj X a ⊗ obj X b ≅ obj X c := by
  cases a <;> cases b <;> cases c
  all_goals first | exact λ_ (𝟙_ C) | exact λ_ X | exact ρ_ X | exact False.elim (by cases h)

omit [SymmetricCategory C] in
theorem merge_left (X : C) (a : Bool) (i : Add false a a) :
    merge X false a a i = λ_ (obj X a) := by cases a <;> rfl

omit [SymmetricCategory C] in
theorem merge_tf (X : C) :
    (merge X true false true .tf).hom = (ρ_ X).hom := rfl

omit [SymmetricCategory C] in
theorem assoc (X : C) {a b c ab bc t : Bool} (i : Add a b ab) (j : Add ab c t)
    (k : Add b c bc) (l : Add a bc t) :
    (merge X _ _ _ i).hom ▷ obj X c ≫ (merge X _ _ _ j).hom =
    (α_ _ _ _).hom ≫ obj X a ◁ (merge X _ _ _ k).hom ≫ (merge X _ _ _ l).hom := by
  cases i <;> cases j <;> cases k <;>
    simp only [merge_left, merge_tf, obj]
  all_goals monoidal

theorem braid (X : C) {a b c : Bool} (i : Add a b c) (j : Add b a c) :
    (β_ _ _).hom ≫ (merge X _ _ _ j).hom = (merge X _ _ _ i).hom := by
  cases i
  · simp only [merge_left, obj, braiding_leftUnitor]
    exact unitors_equal.symm
  · exact braiding_rightUnitor X
  · exact braiding_leftUnitor X

def bit (k a : ℕ) : Bool := if a = 0 then false else a.testBit k

theorem bit_eq (k a : ℕ) : bit k a = a.testBit k := by
  unfold bit; split
  · subst a; simp
  · rfl

theorem bitPart (k : ℕ) (h : Part a b c) :
    Add (bit k a) (bit k b) (bit k c) := by
  have d := congrArg (fun n => n.testBit k) h.disj
  simp only [Nat.testBit_and, Nat.zero_testBit] at d
  rw [bit_eq, bit_eq, bit_eq, ← h.union, Nat.testBit_or]
  revert d
  cases a.testBit k <;> cases b.testBit k <;> intro d <;> first | constructor | contradiction

def palette (X : C) (k : ℕ) : Palette C where
  obj a := obj X (bit k a)
  merge i := merge X _ _ _ (bitPart k i)
  emp := Iso.refl _
  assoc i j l m := assoc X (bitPart k i) (bitPart k j) (bitPart k l) (bitPart k m)
  braid i := braid X (bitPart k i) (bitPart k i.symm)
  left a := by
    exact (id_whiskerRight_assoc _ _ _).trans
      (congrArg Iso.hom (merge_left X (bit k a) (bitPart k (.zero a))))

end Leaf

namespace Prod

@[reassoc]
theorem braid_zip (A B X Y : C) :
    (β_ _ _).hom ≫ tensorμ X Y A B =
    tensorμ A B X Y ≫ ((β_ A X).hom ⊗ₘ (β_ B Y).hom) := by
  -- As for mathlib's tensorμ_braid_swap, expand and simplify
  simp [tensorμ, SymmetricCategory.braiding_swap_eq_inv_braiding Y A, tensorHom_def]

def zipIso (A B X Y : C) : (A ⊗ B) ⊗ X ⊗ Y ≅ (A ⊗ X) ⊗ B ⊗ Y where
  hom := tensorμ A B X Y
  inv := tensorδ A B X Y

variable (P Q : Palette C)

def merge (i : Part a b c) :
    (P.obj a ⊗ Q.obj a) ⊗ P.obj b ⊗ Q.obj b ≅ P.obj c ⊗ Q.obj c :=
  zipIso _ _ _ _ ≪≫ (P.merge i ⊗ᵢ Q.merge i)

theorem merge_hom (i : Part a b c) :
    (merge P Q i).hom = tensorμ _ _ _ _ ≫ ((P.merge i).hom ⊗ₘ (Q.merge i).hom) := rfl

theorem assoc {ab bc t : ℕ} (i : Part a b ab) (j : Part ab c t)
    (k : Part b c bc) (l : Part a bc t) :
    (merge P Q i).hom ▷ _ ≫ (merge P Q j).hom =
    (α_ _ _ _).hom ≫ _ ◁ (merge P Q k).hom ≫ (merge P Q l).hom := by
  simp only [merge_hom]
  rw [comp_whiskerRight_assoc, tensorμ_natural_left_assoc, tensorHom_comp_tensorHom,
    P.assoc i j k l, Q.assoc i j k l,
    ← tensorHom_comp_tensorHom, tensor_associativity_assoc,
    whiskerLeft_comp_assoc, tensorμ_natural_right_assoc, tensorHom_comp_tensorHom]

def palette : Palette C where
  obj a := P.obj a ⊗ Q.obj a
  merge i := merge P Q i
  emp := (λ_ _).symm ≪≫ (P.emp ⊗ᵢ Q.emp)
  assoc i j k l := assoc P Q i j k l
  braid i := by
    rw [merge_hom, braid_zip_assoc, tensorHom_comp_tensorHom, P.braid i, Q.braid i, merge_hom]
  left a := by
    rw [merge_hom]
    change ((λ_ _).inv ≫ (P.emp.hom ⊗ₘ Q.emp.hom)) ▷ _ ≫ _ = _
    rw [comp_whiskerRight_assoc, tensorμ_natural_left_assoc, tensorHom_comp_tensorHom, P.left, Q.left]
    exact (tensor_left_unitality ..).symm

end Prod

structure Tree (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] (s : ℕ) where
  palette : Palette C
  miss (a : ℕ) (h : a &&& s = 0) : 𝟙_ C ≅ palette.obj a

def leaf (X : C) (k s : ℕ) (hk : s.testBit k = true) : Tree C s where
  palette := Leaf.palette X k
  miss a h := by
    have e := congrArg (fun n => n.testBit k) h
    simp only [Nat.testBit_and, hk, Bool.and_true, Nat.zero_testBit] at e
    exact eqToIso (by change 𝟙_ C = Leaf.obj X (Leaf.bit k a); rw [Leaf.bit_eq, e]; rfl)

def pickLeaf (X : C) (k s : ℕ) (hk : s.testBit k = true) :
    X ≅ (leaf X k s hk).palette.obj s :=
  eqToIso (by change X = Leaf.obj X (Leaf.bit k s); rw [Leaf.bit_eq, hk]; rfl)

theorem or_zero {a b : ℕ} (h : a ||| b = 0) : a = 0 ∧ b = 0 := by
  constructor <;> apply Nat.eq_of_testBit_eq <;> intro k <;>
    have e := congrArg (fun n => n.testBit k) h <;>
    simp only [Nat.testBit_or, Nat.zero_testBit, Bool.or_eq_false_iff] at *
  exact e.1
  exact e.2

def branch (s t m : ℕ) (h : s ||| t = m) (l : Tree C s) (r : Tree C t) :
    Tree C m where
  palette := Prod.palette l.palette r.palette
  miss a ha := by
    rw [← h, Nat.and_or_distrib_left] at ha
    exact (λ_ _).symm ≪≫ (l.miss a (or_zero ha).1 ⊗ᵢ r.miss a (or_zero ha).2)

def pickLeft (s t m : ℕ) (h : s ||| t = m) (l : Tree C s) (r : Tree C t)
    (a : ℕ) (X : C) (miss : a &&& t = 0) (e : X ≅ l.palette.obj a) :
    X ≅ (branch s t m h l r).palette.obj a :=
  (ρ_ X).symm ≪≫ (e ⊗ᵢ r.miss a miss)

def pickRight (s t m : ℕ) (h : s ||| t = m) (l : Tree C s) (r : Tree C t)
    (a : ℕ) (X : C) (miss : a &&& s = 0) (e : X ≅ r.palette.obj a) :
    X ≅ (branch s t m h l r).palette.obj a :=
  (λ_ X).symm ≪≫ (l.miss a miss ⊗ᵢ e)

end OAI.NumberTheory.BSD.Cat.Wire
