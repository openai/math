module

public import OAI.CategoryTheory.Langlands.Form.LensCap

/-!
# Formal calculations on summands of sums

A sleeve looks like a formal sum equipped with maps to and from X.
A whole sleeve exhibits X as a retract; a sleeve may also be assembled
from partially covering pieces.

We say an arrow X → Y between such sleeved objects is legible if the
conjugated arrow between formal sums reads as a formal fraction.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Lodge

open DG _root_.CategoryTheory Limits CategoryTheory.Langlands.Form

variable {C : TriCat.{0}} {G H : Graph} {X Y Z : C}

set_option backward.isDefEq.lazyProjDelta false


structure Sleeve (M : H.Rep C) (X : C) where
  term : Term (Stage H)
  put : term.eval (model M) ⟶ X
  get : X ⟶ term.eval (model M)

namespace Sleeve
open scoped ZeroObject

variable {M : H.Rep C} (a : Sleeve M X) (b : Sleeve M Y)

abbrev item := a.term.eval (model M)

abbrev extent := a.get ≫ a.put

def Whole : Prop := a.extent = 𝟙 X

abbrev Legible (f : X ⟶ Y) :=
  Fraction (fun _ : Unit => model M) a.term b.term
    (fun _ => a.put ≫ f ≫ b.get)

def empty (M : H.Rep C) (X) : Sleeve M X := ⟨.zero,0,0⟩

def join (a' : Sleeve M X) : Sleeve M X :=
  ⟨.sum a.term a'.term,biprod.desc a.put a'.put,biprod.lift a.get a'.get⟩

def pair : Sleeve M (X ⊞ Y) :=
  ⟨.sum a.term b.term,biprod.map a.put b.put,biprod.map a.get b.get⟩

lemma extent_join (a' : Sleeve M X) :
    (a.join a').extent = a.extent + a'.extent :=
  biprod.lift_desc ..

lemma whole_empty : (empty M (0:C)).Whole := (isZero_zero _).eq_of_src _ _

lemma empty_src (f : X ⟶ Y) : (empty M X).Legible b f :=
  (Fraction.zero ..).congr fun _ => (zero_comp ..).symm

lemma empty_tgt (f : X ⟶ Y) : a.Legible (empty M Y) f :=
  (Fraction.zero ..).congr fun _ => by simp [empty]; rfl

lemma blank : a.Legible b 0 :=
  (Fraction.zero ..).congr fun _ => by simp

variable {a b} {c : Sleeve M Z} {f : X ⟶ Y}

lemma Whole.pair (h : a.Whole) (g : b.Whole) : (a.pair b).Whole := by
  unfold Whole extent at *
  change biprod.map _ _ ≫ biprod.map _ _ = _
  apply biprod.hom_ext' <;> simp <;> simp [← Category.assoc,h,g]

lemma join_src {a' : Sleeve M X} (h : a.Legible b f) (g : a'.Legible b f) :
    (a.join a').Legible b f := by
  refine (Fraction.desc h g).congr fun _ => ?_
  apply biprod.hom_ext' <;> simp [join,Term.eval]

lemma join_tgt {b'} (h : a.Legible b f) (g : a.Legible b' f) :
    a.Legible (b.join b') f := by
  refine (Fraction.lift h g).congr fun _ => ?_
  apply biprod.hom_ext <;> simp [join,Term.eval]

lemma pair_src {f : X ⊞ Y ⟶ Z}
    (h : a.Legible c (biprod.inl ≫ f)) (g : b.Legible c (biprod.inr ≫ f)) :
    (a.pair b).Legible c f := by
  refine (Fraction.desc h g).congr fun _ => ?_
  apply biprod.hom_ext' <;> simp [pair,Term.eval]

lemma pair_tgt {f : X ⟶ Y ⊞ Z}
    (h : a.Legible b (f ≫ biprod.fst)) (g : a.Legible c (f ≫ biprod.snd)) :
    a.Legible (b.pair c) f := by
  refine (Fraction.lift h g).congr fun _ => ?_
  apply biprod.hom_ext <;> simp [pair,Term.eval]

lemma plus {g} (h : a.Legible b f) (k : a.Legible b g) :
    a.Legible b (f + g) :=
  (Fraction.add h k).congr fun _ => by simp

lemma minus (h : a.Legible b f) : a.Legible b (-f) :=
  (Fraction.neg h).congr fun _ => by simp

lemma through {g} (h : a.Legible b f) (k : b.Legible c g) (e : b.Whole) :
    a.Legible c (f ≫ g) := by
  refine (Fraction.comp h k).congr fun _ => ?_
  simp only [Category.assoc]
  rw [← Category.assoc b.get,show b.get ≫ b.put = _ from e, Category.id_comp]

lemma patches {ι : Type} [Fintype ι] (u : ι → Sleeve M X)
    (e : ∑ i, (u i).extent = 𝟙 _) :
    ∃ a : Sleeve M X, a.Whole ∧
      (∀ {Y} (b : Sleeve M Y) f, (∀ i, (u i).Legible b f) → a.Legible b f) ∧
      (∀ {Y} (b : Sleeve M Y) f, (∀ i, b.Legible (u i) f) → b.Legible a f) := by
  unfold Whole
  rw [← e]
  classical
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨empty M X, by simp [extent,empty],
      fun _ _ _ => empty_src .., fun _ _ _ => empty_tgt ..⟩
  | @insert i s hi ih =>
    obtain ⟨d,g,r,t⟩ := ih
    exact ⟨(u i).join d, by rw [extent_join,g,Finset.sum_insert hi],
      fun _ _ h => join_src (h i) (r _ _ h),
      fun _ _ h => join_tgt (h i) (t _ _ h)⟩

end Sleeve

structure Suit (N : G.Rep C) (M : H.Rep C) where
  arm (i) : Sleeve M (N.obj i)
  whole (i) : (arm i).Whole
  unit (i) : (arm i).Legible (arm i) (𝟙 _)
  letter {i j} (e : G.edge i j) : (arm i).Legible (arm j) (N.map e)

namespace Suit

variable {N : G.Rep C} {M : H.Rep C} (s : Suit N M)
open Sleeve

def on : (x : Term (Stage G)) → Sleeve M (x.eval (model N))
  | .zero => empty ..
  | .var i => s.arm i
  | .sum x y => (on x).pair (on y)

lemma cover (x) : (s.on x).Whole := by
  induction x with
  | zero => exact whole_empty
  | var i => exact s.whole i
  | sum _ _ h g => exact h.pair g

lemma identity (x) : (s.on x).Legible (s.on x) (𝟙 _) := by
  induction x with
  | zero => exact empty_src ..
  | var i => exact s.unit i
  | sum x y h g =>
    rw [on]
    apply pair_src <;> apply pair_tgt <;>
      simp only [Term.eval,Category.comp_id,biprod.inl_fst,biprod.inr_snd,biprod.inl_snd,biprod.inr_fst]
    · exact h
    · exact blank ..
    · exact blank ..
    · exact g

lemma read {x y} (e : Expr x y) : (s.on x).Legible (s.on y) (e.eval (model N)) := by
  induction e with
  | edge e => exact s.letter e
  | zero => exact blank ..
  | add _ _ h g => exact plus h g
  | neg _ h => exact minus h
  | id x => exact s.identity x
  | comp _ _ h g => exact through h g (s.cover _)
  | lift _ _ h g =>
    rw [Expr.eval,on]
    apply pair_tgt
    · rwa [biprod.lift_fst]
    · rwa [biprod.lift_snd]
  | desc _ _ h g =>
    rw [Expr.eval,on]
    apply pair_src
    · rwa [biprod.inl_desc]
    · rwa [biprod.inr_desc]

end Suit
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.Lodge
