module

public import OAI.CategoryTheory.Langlands.FreeAc.FreeNat
public import OAI.NumberTheory.Langlands.BiAF
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# The tensor product of additive categories, over ℤ

We construct it as a presented category with the evident generators and relations.
Objects are formal sums of boxes. The universal property gives extension of biadditive
functors and a bijection on natural transformations. We also give tools to work
concretely with this category:

* Induction on arrows between boxes, as sums of pure arrows.
* Every object is a retract of a box.

No idempotent completion.
-/

@[expose] public section

noncomputable section

namespace OAI.CategoryTheory.Langlands.BoxAc

open NumberTheory.Langlands

open scoped Ac
open FreeAc

universe u

variable {C D : Ac.{u}} {E : Ac}

inductive Gen (C D : Ac.{u}) : Signature (C × D)
  | pair {X X' : C} {Y Y' : D} (f : Mor X X') (g : Mor Y Y') :
    Gen C D (.leaf (X, Y)) (.leaf (X', Y'))

def pair {X X' : C} {Y Y' : D} (f : Mor X X') (g : Mor Y Y') :
    Term (Gen C D) (.leaf (X, Y)) (.leaf (X', Y')) := .gen (.pair f g)

inductive Laws (C D : Ac.{u}) : Equations (Gen C D)
  | id (X : C) (Y : D) : Laws C D _ _ (pair (aid X) (aid Y)) (.id _)
  | seq {X X' X'' : C} {Y Y' Y'' : D}
      (f : Mor X X') (f' : Mor X' X'') (g : Mor Y Y') (g' : Mor Y' Y'') :
    Laws C D _ _ (pair (f ≫ₐ f') (g ≫ₐ g')) (.seq (pair f g) (pair f' g'))
  | add_left {X X' : C} {Y Y' : D} (f f' : Mor X X') (g : Mor Y Y') :
    Laws C D _ _ (pair (f + f') g) (pair f g + pair f' g)
  | add_right {X X' : C} {Y Y' : D} (f : Mor X X') (g g' : Mor Y Y') :
    Laws C D _ _ (pair f (g + g')) (pair f g + pair f g')

/-- Tensor product of additive categories. -/
abbrev cat (C D : Ac.{u}) : Ac := FreeAc.cat (Laws C D)

/-- Universal biadditive functor. -/
@[instance_reducible]
def box (C D : Ac.{u}) : BiAF C D (cat C D) where
  obj X Y := leaf (Laws C D) (X, Y)
  map f g := gen (Laws C D) (.pair f g)
  map_aid X Y := realize_eq (Laws C D) (.id X Y)
  map_seq f f' g g' := realize_eq (Laws C D) (.seq f f' g g')
  add_map f f' g := realize_eq (Laws C D) (.add_left f f' g)
  map_add f g g' := realize_eq (Laws C D) (.add_right f g g')

def rep (B : BiAF C D E) : Rep (Gen C D) E where
  obj p := B p.1 p.2
  map
    | .pair f g => B.map f g

theorem valid (B : BiAF C D E) : (rep B).Valid (Laws C D) := by
  intro _ _ _ _ h
  cases h with
  | id X Y => exact B.map_aid X Y
  | seq f f' g g' => exact B.map_seq f f' g g'
  | add_left f f' g => exact B.add_map f f' g
  | add_right f g g' => exact B.map_add f g g'

/-- Lift a biadditive functor. -/
@[instance_reducible]
def lift (B : BiAF C D E) : AF (cat C D) E :=
  (rep B).lift (valid B)

theorem post_lift (B : BiAF C D E) : (box C D).post (lift B) = B := rfl

variable {F H : AF (cat C D) E}

theorem at_ext {a b : AT F H}
    (h : ∀ X Y, a.app (box C D X Y) = b.app (box C D X Y)) :
    a = b :=
  FreeAc.at_ext (fun p => h p.1 p.2)

/-- Extend a natural transformation. -/
def extend (a : BiAT ((box C D).post F) ((box C D).post H)) : AT F H :=
  FreeAc.extend F H (fun p => a.app p.1 p.2) (by
    rintro _ _ ⟨f, g⟩
    exact a.natural f g)

theorem extend_app (a : BiAT ((box C D).post F) ((box C D).post H)) (X Y) :
    (extend a).app (box C D X Y) = a.app X Y := rfl

/-- Extend a natural isomorphism. -/
def extendIso (a : BiAI ((box C D).post F) ((box C D).post H)) : AI F H :=
  FreeAc.extendIso F H (fun p => a.app p.1 p.2) (by
    rintro _ _ ⟨f, g⟩
    exact a.natural f g)

theorem extendIso_app (a : BiAI ((box C D).post F) ((box C D).post H)) (X Y) :
    (extendIso a).app (box C D X Y) = a.app X Y := IsoA.ext rfl

section

variable {X X' X'' : C} {Y Y' Y'' : D}

theorem box_zero_left (g : Mor Y Y') : (box C D).map (0 : Mor X X') g = 0 :=
  add_left_cancel (((box C D).add_map (0 : Mor X X') 0 g).symm.trans (by simp))

theorem box_neg_left (f : Mor X X') (g : Mor Y Y') :
    (box C D).map (-f) g = -(box C D).map f g := by
  apply eq_neg_of_add_eq_zero_left
  rw [← (box C D).add_map, neg_add_cancel, box_zero_left]

private inductive SumBox : Mor (box C D X Y) (box C D X' Y') → Prop
  | pure (f : Mor X X') (g : Mor Y Y') : SumBox ((box C D).map f g)
  | add {a b : Mor (box C D X Y) (box C D X' Y')} :
    SumBox a → SumBox b → SumBox (a + b)

private theorem SumBox.zero : SumBox (0 : Mor (box C D X Y) (box C D X' Y')) := by
  rw [← box_zero_left 0]
  exact .pure _ _

private theorem SumBox.neg {a : Mor (box C D X Y) (box C D X' Y')} (h : SumBox a) :
    SumBox (-a) := by
  induction h with
  | pure f g => rw [← box_neg_left]; exact .pure _ _
  | add _ _ p q => rw [neg_add]; exact .add p q

private theorem SumBox.post {a : Mor (box C D X Y) (box C D X' Y')} (h : SumBox a)
    (f : Mor X' X'') (g : Mor Y' Y'') :
    SumBox (a ≫ₐ (box C D).map f g) := by
  induction h with
  | pure => rw [← (box C D).map_seq]; exact .pure _ _
  | add _ _ p q => rw [Mor.add_seq]; exact .add p q

private theorem all_sum (a : Mor (box C D X Y) (box C D X' Y')) : SumBox a := by
  refine leaf_induction (E := Laws C D) ?_ (v := (X, Y)) (w := (X', Y'))
    (fun {p} => SumBox (X := X) (Y := Y) (X' := p.1) (Y' := p.2)) ?_
    (fun _ => SumBox.zero) (fun _ _ => SumBox.add) (fun _ => SumBox.neg) ?_ a
  · rintro _ _ ⟨f, g⟩
    exact ⟨_, _, rfl, rfl⟩
  · change SumBox (aid (box C D X Y))
    rw [← (box C D).map_aid]
    exact .pure _ _
  · rintro _ _ b ⟨f, g⟩ h
    exact h.post f g

/-- Between two boxes, arrows are sums of pure tensors. -/
@[elab_as_elim]
theorem induction {motive : Mor (box C D X Y) (box C D X' Y') → Prop}
    (a : Mor (box C D X Y) (box C D X' Y'))
    (pure : ∀ f g, motive ((box C D).map f g))
    (add : ∀ b c, motive b → motive c → motive (b + c)) :
    motive a := by
  induction all_sum a with
  | pure f g => exact pure f g
  | add _ _ p q => exact add _ _ p q

end

/-- Every object is a retract of a box. -/
theorem retract (A : cat C D) :
    ∃ X Y, ∃ i : Mor A (box C D X Y), ∃ r : Mor (box C D X Y) A, i ≫ₐ r = aid A := by
  induction A using obj_induction with
  | zero =>
    exact ⟨0, 0, 0, 0, by rw [Mor.zero_seq, Mor.aid_zero]⟩
  | leaf p => exact ⟨p.1, p.2, aid _, aid _, Mor.aid_seq _⟩
  | pair A B p q =>
    obtain ⟨X, Y, i, r, h⟩ := p
    obtain ⟨X', Y', j, s, h'⟩ := q
    refine ⟨bip X X', bip Y Y',
      bip.desc (i ≫ₐ (box C D).map bip.inl bip.inl) (j ≫ₐ (box C D).map bip.inr bip.inr),
      bip.lift ((box C D).map bip.fst bip.fst ≫ₐ r) ((box C D).map bip.snd bip.snd ≫ₐ s), ?_⟩
    apply bip.ext_out <;> apply bip.ext_in <;>
      simp [← raₐ% (box C D).map_seq, box_zero_left, h, h']

end OAI.CategoryTheory.Langlands.BoxAc
