module

public import OAI.NumberTheory.Langlands.Arrows.Scene
public import OAI.NumberTheory.Langlands.ArrowSys.Pair
public import Mathlib.Algebra.Group.Subgroup.Defs

/-!
# The additive category of spans of predicates

For unbounded systems we will realize all bounded fractions simultaneously,
by first switching to a new label category.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Arrows.Scene

open scoped Ac

variable {C : Ac.{0}} (A : Scene C) {X Y : C}

/-- Span with its underlying label. -/
structure Span where
  obj : C
  lo : A.P obj
  hi : A.P obj
  le : lo ≤ hi
  bound : ∃ a b, A.anchor obj a ≤ lo ∧ hi ≤ A.anchor obj b

theorem pair_anchor (X Y) (a : ℝ) :
    A.arrow.pair (A.anchor X a) (A.anchor Y a) = A.anchor (bip X Y) a := by
  apply le_antisymm
  · rw [← A.arrow.arr_id, A.arrow.pair_arr]
    exact ⟨A.arr_anchor .., A.arr_anchor ..⟩
  · rw [← A.arrow.arr_id, A.arrow.arr_pair]
    exact ⟨A.arr_anchor .., A.arr_anchor ..⟩

theorem pair_bound (S T : A.Span) :
    ∃ a b, A.anchor _ a ≤ A.arrow.pair S.lo T.lo ∧
      A.arrow.pair S.hi T.hi ≤ A.anchor _ b := by
  obtain ⟨a, b, ha, hb⟩ := S.bound
  obtain ⟨c, d, hc, hd⟩ := T.bound
  refine ⟨min a c, max b d, ?_, ?_⟩
  · rw [← A.pair_anchor]
    exact A.arrow.pair_mono ((A.anchor_mono _ (min_le_left ..)).trans ha)
      ((A.anchor_mono _ (min_le_right ..)).trans hc)
  · rw [← A.pair_anchor]
    exact A.arrow.pair_mono (hb.trans (A.anchor_mono _ (le_max_left ..)))
      (hd.trans (A.anchor_mono _ (le_max_right ..)))

def spanHom (S T : Span A) : AddSubgroup (Mor S.obj T.obj) where
  carrier := {f | A.arrow.arr S.lo f T.lo ∧ A.arrow.arr S.hi f T.hi}
  zero_mem' := ⟨A.arrow.arr_zero .., A.arrow.arr_zero ..⟩
  add_mem' h k := ⟨A.arrow.arr_add h.1 k.1, A.arrow.arr_add h.2 k.2⟩
  neg_mem' h := ⟨A.arrow.arr_neg h.1, A.arrow.arr_neg h.2⟩

/-- Label category formed from spans; maps must preserve both ends. -/
@[instance_reducible] def spans : Ac where
  Carrier := Span A
  Hom S T := A.spanHom S T
  id S := ⟨aid S.obj, A.arrow.refl _, A.arrow.refl _⟩
  seq f g := ⟨f.val ≫ₐ g.val, A.arrow.arr_seq f.2.1 g.2.1, A.arrow.arr_seq f.2.2 g.2.2⟩
  id_seq f := Subtype.ext (Mor.aid_seq f.val)
  seq_id f := Subtype.ext (Mor.seq_aid f.val)
  seq_assoc f g h := Subtype.ext (Mor.seq_assoc f.val g.val h.val)
  add_seq f g h := Subtype.ext (Mor.add_seq f.val g.val h.val)
  seq_add f g h := Subtype.ext (Mor.seq_add f.val g.val h.val)
  zero := ⟨0, A.anchor _ 0, A.anchor _ 0, le_rfl, 0, 0, le_rfl, le_rfl⟩
  id_zero := Subtype.ext (Mor.aid_zero C)
  plus S T := ⟨bip S.obj T.obj, A.arrow.pair S.lo T.lo, A.arrow.pair S.hi T.hi,
    A.arrow.pair_mono S.le T.le, A.pair_bound S T⟩
  fst := ⟨bip.fst, A.arrow.pair_fst .., A.arrow.pair_fst ..⟩
  snd := ⟨bip.snd, A.arrow.pair_snd .., A.arrow.pair_snd ..⟩
  inl := ⟨bip.inl, A.arrow.pair_inl .., A.arrow.pair_inl ..⟩
  inr := ⟨bip.inr, A.arrow.pair_inr .., A.arrow.pair_inr ..⟩
  inl_fst S T := Subtype.ext (bip.inl_fst S.obj T.obj)
  inl_snd S T := Subtype.ext (bip.inl_snd S.obj T.obj)
  inr_fst S T := Subtype.ext (bip.inr_fst S.obj T.obj)
  inr_snd S T := Subtype.ext (bip.inr_snd S.obj T.obj)
  total S T := Subtype.ext (bip.total S.obj T.obj)

/-- Create a span. -/
@[instance_reducible] def span (lo hi : A.P X) (le : lo ≤ hi)
    (bound : ∃ a b, A.anchor X a ≤ lo ∧ hi ≤ A.anchor X b) : A.spans :=
  ⟨X, lo, hi, le, bound⟩

/-- Forgetful functor. -/
@[instance_reducible] def base : AF A.spans C where
  obj := Span.obj
  map f := Subtype.val f
  map_aid _ := rfl
  map_seq _ _ := rfl
  map_add _ _ := rfl

@[instance_reducible] def lo (S : A.spans) : A.P (A.base S) := Span.lo S
@[instance_reducible] def hi (S : A.spans) : A.P (A.base S) := Span.hi S

theorem lo_le_hi (S : A.spans) : A.lo S ≤ A.hi S := Span.le S

variable {S T : A.spans}

def spanMor (f : Mor (A.base S) (A.base T))
    (h : A.arrow.arr (A.lo S) f (A.lo T)) (k : A.arrow.arr (A.hi S) f (A.hi T)) :
    Mor S T := ⟨f, h, k⟩

theorem base_spanMor (f : Mor (A.base S) (A.base T)) (h k) :
    A.base.map (A.spanMor f h k) = f := rfl

theorem base_injective : Function.Injective (A.base.map : Mor S T → _) :=
  fun _ _ => Subtype.ext

theorem arr_lo (f : Mor S T) : A.arrow.arr (A.lo S) (A.base.map f) (A.lo T) := f.2.1

theorem arr_hi (f : Mor S T) : A.arrow.arr (A.hi S) (A.base.map f) (A.hi T) := f.2.2

end OAI.NumberTheory.Langlands.Arrows.Scene
