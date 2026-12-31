module

public import OAI.NumberTheory.Langlands.ALab.Hom
public import OAI.NumberTheory.Langlands.ALab.Approx
public import OAI.NumberTheory.Langlands.Ac
public import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Rows of additive labels

Use formal expressions made up of a small set of generating labels,
the unit, and products. On them we use approximately additive maps modulo
small maps, **in reverse**: this is the category of "rows". For example
in P7 wave-entropy we assign to each row the dual emitter object in
a window, additively as a functor into an abelian category.

The syntax ensures this category is small and label products correspond
definitionally to biproducts. No smallness assumption on the overall
kit is necessary.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ALab

open scoped Ac

variable {K : LabelKit} {N : Nulls K} {A B C D : ALab K}

/-- The subgroup of small maps. -/
def Approx.smallSubgroup (N : Nulls K) (A B : ALab K) : AddSubgroup (Approx N A B) where
  carrier := {f | Small N A.lab B.lab f}
  zero_mem' := Small.const _ _ _ _
  add_mem' := Small.add B
  neg_mem' := Small.neg B

/-- Maps up to small changes. -/
def Almost (N : Nulls K) (A B : ALab K) := Approx N A B ⧸ Approx.smallSubgroup N A B

namespace Almost

instance : AddCommGroup (Almost N A B) := by unfold Almost; infer_instance

/-- Quotient map. -/
def mk : Approx N A B →+ Almost N A B :=
  QuotientAddGroup.mk' (Approx.smallSubgroup N A B)

theorem surj : Function.Surjective (mk (N := N) (A := A) (B := B)) :=
  QuotientAddGroup.mk'_surjective _

theorem eq_iff {f g : Approx N A B} :
    mk f = mk g ↔ Small N A.lab B.lab (fun x => f x - g x) :=
  QuotientAddGroup.eq_iff_sub_mem

/-- Arbitrary representative. -/
def rep (f : Almost N A B) : Approx N A B := (surj f).choose

theorem mk_rep (f : Almost N A B) : mk (rep f) = f := (surj f).choose_spec

/-- Composition of classes. -/
def comp (g : Almost N B C) (f : Almost N A B) : Almost N A C :=
  mk ((rep g).comp (rep f))

theorem comp_mk (g : Approx N B C) (f : Approx N A B) :
    (mk g).comp (mk f) = mk (g.comp f) :=
  calc
    _ = mk ((rep (mk g)).comp f) :=
      eq_iff.mpr ((rep (mk g)).small_sub (eq_iff.mp (mk_rep _)) f.isMap)
    _ = _ := eq_iff.mpr ((eq_iff.mp (mk_rep _)).pre f.isMap)

theorem id_comp (f : Almost N A B) : (mk (.id N B)).comp f = f := by
  obtain ⟨f, rfl⟩ := surj f
  rw [comp_mk]; rfl

theorem comp_id (f : Almost N A B) : f.comp (mk (.id N A)) = f := by
  obtain ⟨f, rfl⟩ := surj f
  rw [comp_mk]; rfl

theorem assoc (f : Almost N C D) (g : Almost N B C) (h : Almost N A B) :
    (f.comp g).comp h = f.comp (g.comp h) := by
  obtain ⟨f, rfl⟩ := surj f
  obtain ⟨g, rfl⟩ := surj g
  obtain ⟨h, rfl⟩ := surj h
  simp only [comp_mk]
  rfl

theorem add_comp (f g : Almost N B C) (h : Almost N A B) :
    (f + g).comp h = f.comp h + g.comp h := by
  obtain ⟨f, rfl⟩ := surj f
  obtain ⟨g, rfl⟩ := surj g
  obtain ⟨h, rfl⟩ := surj h
  rw [← map_add, comp_mk, comp_mk, comp_mk, ← map_add]
  rfl

theorem comp_add (f : Almost N B C) (g h : Almost N A B) :
    f.comp (g + h) = f.comp g + f.comp h := by
  obtain ⟨f, rfl⟩ := surj f
  obtain ⟨g, rfl⟩ := surj g
  obtain ⟨h, rfl⟩ := surj h
  rw [← map_add, comp_mk, comp_mk, comp_mk, ← map_add]
  exact eq_iff.mpr (f.err_add g.isMap h.isMap)

end Almost

/-- Syntax for sums. -/
inductive RowTree (I : Type) where
| nil
| atom (i : I)
| node (l r : RowTree I)

/-- Choice of generators and negligible labels. -/
structure Plan (K : LabelKit) where
  Base : Type
  atomLabel : Base → ALab K
  N : Nulls K

namespace Plan

variable (P : Plan K)

/-- Recursive evaluation. -/
@[instance_reducible] def eval : RowTree P.Base → ALab K :=
  RowTree.rec (motive := fun _ => ALab K) K.aunit P.atomLabel (fun _ _ => ALab.prod)

open Almost

theorem total_aux (N : Nulls K) (A B : ALab K) :
    (Almost.mk (.exact N (.inl A B))).comp (Almost.mk (.exact N (.fst A B))) +
    (Almost.mk (.exact N (.inr A B))).comp (Almost.mk (.exact N (.snd A B))) =
      Almost.mk (.id N (A.prod B)) := by
  rw [comp_mk, comp_mk, ← map_add]
  apply congrArg Almost.mk
  exact Approx.ext fun x => Prod.ext (add_zero x.1) (zero_add x.2)

/-- Rows, arrows reversed. -/
@[instance_reducible] def rows : Ac where
  Carrier := RowTree P.Base
  Hom X Y := Almost P.N (P.eval Y) (P.eval X)
  group _ _ := inferInstance
  id X := Almost.mk (.id P.N (P.eval X))
  seq f g := f.comp g
  id_seq := id_comp
  seq_id := comp_id
  seq_assoc := assoc
  add_seq := add_comp
  seq_add := comp_add
  zero := .nil
  id_zero := map_zero Almost.mk
  plus := .node
  fst {X Y} := Almost.mk (.exact P.N (.inl (P.eval X) (P.eval Y)))
  snd {X Y} := Almost.mk (.exact P.N (.inr (P.eval X) (P.eval Y)))
  inl {X Y} := Almost.mk (.exact P.N (.fst (P.eval X) (P.eval Y)))
  inr {X Y} := Almost.mk (.exact P.N (.snd (P.eval X) (P.eval Y)))
  inl_fst _ _ := comp_mk ..
  inr_snd _ _ := comp_mk ..
  inl_snd _ _ := (comp_mk ..).trans (map_zero Almost.mk)
  inr_fst _ _ := (comp_mk ..).trans (map_zero Almost.mk)
  total _ _ := total_aux ..

/-- Label evaluated on a row. -/
@[instance_reducible] def label (X : P.rows) : ALab K := P.eval X

/-- Single generating row. -/
@[instance_reducible] def atom (i : P.Base) : P.rows := RowTree.atom i

theorem label_zero : P.label 0 = K.aunit := rfl
theorem label_atom (i : P.Base) : P.label (P.atom i) = P.atomLabel i := rfl
theorem label_bip (X Y : P.rows) : P.label (bip X Y) = (P.label X).prod (P.label Y) := rfl

variable {X Y Z : P.rows}

/-- Arrow from an approximately additive map of labels, reversing direction. -/
def dual (X Y : P.rows) : Approx P.N (P.label X) (P.label Y) →+ Mor Y X :=
  Almost.mk

theorem dual_surjective (X Y : P.rows) : Function.Surjective (P.dual X Y) :=
  surj

/-- A representative. -/
def repr (f : Mor Y X) : Approx P.N (P.label X) (P.label Y) :=
  Almost.rep f

@[simp] theorem dual_repr (f : Mor Y X) : P.dual X Y (P.repr f) = f := Almost.mk_rep f

theorem dual_eq {f g : Approx P.N (P.label X) (P.label Y)} :
    P.dual X Y f = P.dual X Y g ↔
      Small P.N (P.label X).lab (P.label Y).lab (fun x => f x - g x) := Almost.eq_iff

theorem dual_id (X : P.rows) : P.dual X X (.id P.N (P.label X)) = aid X := rfl

theorem dual_comp (g : Approx P.N (P.label Y) (P.label Z))
    (f : Approx P.N (P.label X) (P.label Y)) :
    P.dual X Z (g.comp f) = P.dual Y Z g ≫ₐ P.dual X Y f := (comp_mk g f).symm

/-- Arrow from an additive map. -/
def exact (X Y : P.rows) (f : Hom (P.label X) (P.label Y)) : Mor Y X :=
  P.dual X Y (.exact P.N f)

theorem exact_id (X : P.rows) : P.exact X X (.id (P.label X)) = aid X := rfl

theorem exact_comp (g : Hom (P.label Y) (P.label Z)) (f : Hom (P.label X) (P.label Y)) :
    P.exact X Z (g.comp f) = P.exact Y Z g ≫ₐ P.exact X Y f :=
  P.dual_comp (.exact P.N g) (.exact P.N f)

theorem exact_fst (X Y : P.rows) :
    P.exact (bip X Y) X (.fst (P.label X) (P.label Y)) = bip.inl := rfl

theorem exact_snd (X Y : P.rows) :
    P.exact (bip X Y) Y (.snd (P.label X) (P.label Y)) = bip.inr := rfl

theorem exact_inl (X Y : P.rows) :
    P.exact X (bip X Y) (.inl (P.label X) (P.label Y)) = bip.fst := rfl

theorem exact_inr (X Y : P.rows) :
    P.exact Y (bip X Y) (.inr (P.label X) (P.label Y)) = bip.snd := rfl

theorem dual_pair (f : Approx P.N (P.label X) (P.label Y))
    (g : Approx P.N (P.label X) (P.label Z)) :
    P.dual X (bip Y Z) (f.pair g) = bip.desc (P.dual X Y f) (P.dual X Z g) := by
  have e : f.pair g =
      (.comp (.exact P.N (.inl (P.label Y) (P.label Z))) f : Approx _ _ _) +
        (.comp (.exact P.N (.inr (P.label Y) (P.label Z))) g : Approx _ _ _) :=
    Approx.ext fun x => (Prod.ext (add_zero (f x)) (zero_add (g x))).symm
  exact (congrArg (P.dual X (bip Y Z)) e).trans ((map_add _ _ _).trans
    (congrArg₂ (· + ·)
      (P.dual_comp (Z := bip Y Z) (.exact P.N (.inl (P.label Y) (P.label Z))) f)
      (P.dual_comp (Z := bip Y Z) (.exact P.N (.inr (P.label Y) (P.label Z))) g)))

end Plan

end OAI.NumberTheory.Langlands.ALab
