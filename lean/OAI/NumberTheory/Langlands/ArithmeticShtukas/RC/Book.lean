module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Club
public import OAI.NumberTheory.Langlands.AcBasic
public import Mathlib.Algebra.Group.Subgroup.Defs

/-! # Books

Countable additive subcategories and their club filter.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open scoped Ac
open Filter

abbrev Folio (C : Ac.{0}) := Σ X Y : C, Mor X Y

namespace Book

variable {C : Ac.{0}}

abbrev node {X Y : C} (f : Mor X Y) : Folio C := ⟨X,Y,f⟩

structure Good (s : Set (Folio C)) : Prop where
  count : s.Countable
  dom {X Y : C} {f : Mor X Y} : node f ∈ s → node (aid X) ∈ s
  cod {X Y : C} {f : Mor X Y} : node f ∈ s → node (aid Y) ∈ s
  add {X Y : C} {f g : Mor X Y} : node f ∈ s → node g ∈ s → node (f + g) ∈ s
  seq {X Y Z : C} {f : Mor X Y} {g : Mor Y Z} : node f ∈ s → node g ∈ s → node (f ≫ₐ g) ∈ s
  neg {X Y : C} {f : Mor X Y} : node f ∈ s → node (-f) ∈ s
  zero {X Y : C} : node (aid X) ∈ s → node (aid Y) ∈ s → node (0 : Mor X Y) ∈ s
  bot : node (aid (0 : C)) ∈ s
  fst {X Y : C} : node (aid X) ∈ s → node (aid Y) ∈ s → node (bip.fst (X := X) (Y := Y)) ∈ s
  snd {X Y : C} : node (aid X) ∈ s → node (aid Y) ∈ s → node (bip.snd (X := X) (Y := Y)) ∈ s
  inl {X Y : C} : node (aid X) ∈ s → node (aid Y) ∈ s → node (bip.inl (X := X) (Y := Y)) ∈ s
  inr {X Y : C} : node (aid X) ∈ s → node (aid Y) ∈ s → node (bip.inr (X := X) (Y := Y)) ∈ s

theorem good : ∀ᶠ s in Club.filter (Folio C), Good s := by
  have two (r : C → C → Folio C) := Club.binary (fun a b : Folio C => r a.1 b.1)
  have add := Club.binary_inj (fun a : Σ X Y : C, Mor X Y × Mor X Y => node a.2.2.1)
    (fun a => node a.2.2.2) (fun a => node (a.2.2.1 + a.2.2.2))
    (by rintro ⟨_,_,_,_⟩ ⟨_,_,_,_⟩ h k; cases h; cases k; rfl)
  have seq := Club.binary_inj (fun a : Σ X Y Z : C, Mor X Y × Mor Y Z => node a.2.2.2.1)
    (fun a => node a.2.2.2.2) (fun a => node (a.2.2.2.1 ≫ₐ a.2.2.2.2))
    (by rintro ⟨_,_,_,_,_⟩ ⟨_,_,_,_,_⟩ h k; cases h; cases k; rfl)
  filter_upwards [Club.countable,
    Club.binary (fun a _ : Folio C => node (aid a.1)),
    Club.binary (fun a _ : Folio C => node (aid a.2.1)),
    add, seq, Club.binary (fun a _ : Folio C => node (-a.2.2)),
    two (fun X Y => node (0 : Mor X Y)), Club.mem (node (aid (0 : C))),
    two (fun X Y => node (bip.fst (X := X) (Y := Y))),
    two (fun X Y => node (bip.snd (X := X) (Y := Y))),
    two (fun X Y => node (bip.inl (X := X) (Y := Y))),
    two (fun X Y => node (bip.inr (X := X) (Y := Y)))]
    with s c d k a p n z b f t l r
  exact ⟨c, fun h => d _ h _ h, fun h => k _ h _ h,
    fun {_ _ x y} => a ⟨_,_,x,y⟩, fun {_ _ _ x y} => p ⟨_,_,_,x,y⟩,
    fun h => n _ h _ h, fun h g => z _ h _ g, b,
    fun h g => f _ h _ g, fun h g => t _ h _ g,
    fun h g => l _ h _ g, fun h g => r _ h _ g⟩

end Book

/-- A countable additive subcategory. -/
def Book (C : Ac.{0}) := {s : Set (Folio C) // Book.Good s}

namespace Book

variable {C : Ac.{0}}

/-- The filter of large-enough books. -/
def filter (C : Ac.{0}) : Filter (Book C) := comap (·.1) (Club.filter _)

instance : CountableInterFilter (filter C) := by unfold filter; infer_instance

instance : (filter C).NeBot :=
  comap_neBot fun _ h => by
    obtain ⟨s,g,hs⟩ := (good.and (eventually_mem_set.mpr h)).exists
    exact ⟨⟨s,g⟩,hs⟩

variable (b : Book C) {X Y : C}

def Has (f : Mor X Y) : Prop := node f ∈ b.1

abbrev Here (X : C) : Prop := b.Has (aid X)

theorem has (f : Mor X Y) : ∀ᶠ b in filter C, b.Has f :=
  ⟨_,Club.mem (node f),fun _ h => h⟩

theorem here (X : C) : ∀ᶠ b in filter C, b.Here X := has _

theorem dom {f : Mor X Y} (h : b.Has f) : b.Here X := b.2.dom h

theorem cod {f : Mor X Y} (h : b.Has f) : b.Here Y := b.2.cod h

theorem sum (hx : b.Here X) (hy : b.Here Y) : b.Here (bip X Y) := b.2.dom (b.2.fst hx hy)

def hom (hx : b.Here X) (hy : b.Here Y) : AddSubgroup (Mor X Y) where
  carrier := b.Has
  zero_mem' := b.2.zero hx hy
  add_mem' := b.2.add
  neg_mem' := b.2.neg

def ac : Ac where
  Carrier := {X // b.Here X}
  Hom X Y := b.hom X.2 Y.2
  id X := ⟨_, X.2⟩
  seq f g := ⟨_, b.2.seq f.2 g.2⟩
  id_seq _ := Subtype.ext (Mor.aid_seq _)
  seq_id _ := Subtype.ext (Mor.seq_aid _)
  seq_assoc _ _ _ := Subtype.ext (Mor.seq_assoc _ _ _)
  add_seq _ _ _ := Subtype.ext (Mor.add_seq _ _ _)
  seq_add _ _ _ := Subtype.ext (Mor.seq_add _ _ _)
  zero := ⟨_, b.2.bot⟩
  id_zero := Subtype.ext C.id_zero
  plus X Y := ⟨_, b.sum X.2 Y.2⟩
  fst {X Y} := ⟨_, b.2.fst X.2 Y.2⟩
  snd {X Y} := ⟨_, b.2.snd X.2 Y.2⟩
  inl {X Y} := ⟨_, b.2.inl X.2 Y.2⟩
  inr {X Y} := ⟨_, b.2.inr X.2 Y.2⟩
  inl_fst X Y := Subtype.ext (C.inl_fst X.1 Y.1)
  inl_snd X Y := Subtype.ext (C.inl_snd X.1 Y.1)
  inr_fst X Y := Subtype.ext (C.inr_fst X.1 Y.1)
  inr_snd X Y := Subtype.ext (C.inr_snd X.1 Y.1)
  total X Y := Subtype.ext (C.total X.1 Y.1)

def incl : AF b.ac C where
  obj X := X.1
  map f := f.1
  map_aid _ := rfl
  map_seq _ _ := rfl
  map_add _ _ := rfl

instance : Countable b.ac := by
  let := b.2.count.to_subtype
  let f (x : b.ac) : b.1 := ⟨_, x.2⟩
  exact Function.Injective.countable (f := f) fun x y h =>
    Subtype.ext (congrArg (·.1.1) h)

instance (x y : b.ac) : Countable (Mor x y) := by
  let := b.2.count.to_subtype
  let i (f : Mor x y) : b.1 := ⟨_, f.2⟩
  refine Function.Injective.countable (f := i) ?_
  rintro ⟨f,_⟩ ⟨g,_⟩ h
  cases h
  rfl


variable {I : Ac.{0}}

/-- The functor factors strictly. -/
def Records (F : AF I C) : Prop :=
  ∀ ⦃x y : I⦄ (f : Mor x y), b.Has (F.map f)

def record (F : AF I C) (h : b.Records F) : AF I b.ac where
  obj x := ⟨F x,b.dom (h (aid x))⟩
  map f := ⟨F.map f,h f⟩
  map_aid x := Subtype.ext (F.map_aid x)
  map_seq f g := Subtype.ext (F.map_seq f g)
  map_add f g := Subtype.ext (F.map_add f g)

theorem records [Countable I] [∀ (x y : I), Countable (Mor x y)] (F : AF I C) :
    ∀ᶠ b in filter C, b.Records F :=
  eventually_countable_forall.mpr fun _ => eventually_countable_forall.mpr fun _ =>
    eventually_countable_forall.mpr fun _ => has _

end Book
end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
