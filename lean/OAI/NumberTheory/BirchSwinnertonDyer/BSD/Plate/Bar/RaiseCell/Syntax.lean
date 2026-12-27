module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.Reader
public import Mathlib.CategoryTheory.Functor.Const

/-!
Augmenting the bar syntax.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.RaiseCell
open CategoryTheory
open Ar

universe u v

/-- Contexts for two-marked paths, with an additional initial
context where the two points must agree. -/
inductive Hat where
  | root
  | inc (n : Ar)

open Hat

@[instance_reducible] def Hat.Arrow : Hat → Hat → Type :=
  Hat.rec (fun _ => Unit) (fun n => Hat.rec Empty (fun m => n ⟶ m))

instance : SmallCategory Hat where
  Hom := Hat.Arrow
  id := Hat.rec () (fun n => 𝟙 n)
  comp := by
    intro p q r
    cases p with
    | root => exact fun _ _ => ()
    | inc n =>
      cases q with
      | root => exact fun f => Empty.elim f
      | inc m =>
        cases r with
        | root => exact fun _ g => Empty.elim g
        | inc k => exact CategoryStruct.comp (obj := Ar)
  id_comp := by
    rintro (_|p) (_|q) f <;> try rfl
    · exact Empty.elim f
    · exact Category.id_comp (obj := Ar) f
  comp_id := by
    rintro (_|p) (_|q) f <;> try rfl
    exact Empty.elim f
  assoc := by
    rintro (_|p) (_|q) (_|r) (_|s) f g h <;> try rfl
    all_goals first
      | exact Empty.elim f
      | exact Empty.elim g
      | exact Empty.elim h
      | exact Category.assoc (obj := Ar) f g h

@[instance_reducible] def emb : Ar ⥤ Hat where
  obj := inc
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

@[instance_reducible] def extend {C : Type u} [Category.{v} C]
    (F : Ar ⥤ C) (B : C) (s : ∀ n, B ⟶ F.obj n)
    (hs : ∀ {n m} (f : n ⟶ m), s n ≫ F.map f = s m) :
    Hat ⥤ C where
  obj := Hat.rec B F.obj
  map := by
    rintro (_|p) (_|q) f
    · exact 𝟙 B
    · exact s q
    · exact Empty.elim f
    · exact F.map f
  map_id := by
    rintro (_|p)
    · rfl
    · exact F.map_id p
  map_comp := by
    rintro (_|p) (_|q) (_|r) f g
    · exact (Category.id_comp (𝟙 B)).symm
    · exact (Category.id_comp (s _)).symm
    · exact Empty.elim g
    · exact (hs g).symm
    · exact Empty.elim f
    · exact Empty.elim f
    · exact Empty.elim g
    · exact F.map_comp _ _

@[instance_reducible] def constEmpty : Ar ⥤ Ar :=
  (Functor.const _).obj Ar.empty

def seed : constEmpty ⟶ reset where
  app _ := ⟨fun _ => .old none⟩
  naturality n m f := Subst.ext (funext fun i => by
    change Addr.old none = Subst.sub _ ((reset.map f).at_ i)
    dsimp [reset]
    rcases f.at_ i with (_|j)|_ <;> rfl)

def seeded : constEmpty ⟶ fresh :=
  seed ≫ (show reset ⟶ fresh from Functor.whiskerRight η reset)

lemma seeded_app (n : Ar) (i) : (seeded.app n).at_ i = .old none := by
  cases i using Fin.cases <;> rfl

@[instance_reducible] def raised : Hat ⥤ Ar :=
  extend fresh Ar.empty seeded.app (fun f =>
    (seeded.naturality f).symm.trans (Category.id_comp _))

/-- Insert a fresh variable. -/
@[instance_reducible] def freshen : Hat ⥤ Hat := raised ⋙ emb

/-- Feed the end point into the fresh slot. -/
def feed : 𝟭 Hat ⟶ freshen where
  app := Hat.rec () η.app
  naturality := by
    rintro (_|p) (_|q) f
    · rfl
    · rfl
    · exact Empty.elim f
    · exact η.naturality f

/-! ### Addresses -/

namespace Hat

variable {p q : Hat}

/-- An address of a coordinate. -/
@[instance_reducible] def A : Hat → Type := Hat.rec Unit Addr

@[instance_reducible] def first (p) : A p :=
  Hat.rec (motive := A) () (fun _ => .old none) p
@[instance_reducible] def tip (p) : A p :=
  Hat.rec (motive := A) () (fun _ => .last) p

@[instance_reducible] def sub (f : p ⟶ q) : A q → A p := by
  cases p with
  | root => exact fun _ => ()
  | inc n =>
    cases q with
    | root => exact Empty.elim f
    | inc m => exact Subst.sub f

@[simp] lemma sub_first (f : p ⟶ q) : sub f (first q) = first p := by
  cases p <;> cases q <;> try rfl
  exact Empty.elim f

@[simp] lemma sub_tip (f : p ⟶ q) : sub f (tip q) = tip p := by
  cases p <;> cases q <;> try rfl
  exact Empty.elim f

/-- Carry over into the extended context (one additional address: its tip). -/
@[instance_reducible] def carry : A p → A (freshen.obj p) := by
  cases p with
  | root => exact fun _ => .old none
  | inc n => exact fun i => .old (Addr.fresh i)

@[simp] lemma carry_first : carry (first p) = first _ := by cases p <;> rfl

@[simp] lemma sub_feed (i : A p) : sub (p := p) (feed.app p) (carry i) = i := by
  cases p with
  | root => rfl
  | inc n => rcases i with (_|j)|_ <;> rfl
@[simp] lemma sub_carry (f : p ⟶ q) (i : A q) :
    sub (freshen.map f) (carry i) = carry (sub f i) := by
  cases p <;> cases q
  · rfl
  · rcases i with (_|j)|_
    · rfl
    · exact seeded_app _ _
    · exact seeded_app _ _
  · exact Empty.elim f
  · rcases i with (_|j)|_ <;> rfl

lemma carry_cases (i : A (freshen.obj p)) :
    i = tip _ ∨ ∃ j, i = carry j := by
  cases p with
  | root =>
    rcases i with (_|j)|_
    · exact .inr ⟨(), rfl⟩
    · exact Fin.elim0 j
    · exact .inl rfl
  | inc n =>
    rcases i with (_|j)|_
    · exact .inr ⟨.old none, rfl⟩
    · cases j using Fin.cases with
      | zero => exact .inr ⟨.last, rfl⟩
      | succ j => exact .inr ⟨.old (some j), rfl⟩
    · exact .inl rfl

lemma carry_ne (j : A p) : carry j ≠ tip _ := by
  intro h; cases p <;> cases h

variable {M : Type u}

open Classical in
def stitch (v : A p → M) (t : M) (i : A (freshen.obj p)) : M :=
  if i = tip _ then t else v (sub (p := p) (feed.app p) i)

@[simp] lemma stitch_tip (v : A p → M) (t : M) : stitch v t (tip _) = t := by
  simp [stitch]

@[simp] lemma stitch_carry (v : A p → M) (t : M) (j) : stitch v t (carry j) = v j := by
  simp [stitch, carry_ne]

@[simp] lemma stitch_first (v : A p → M) (t : M) : stitch v t (first _) = v (first _) :=
  carry_first (p := p) ▸ stitch_carry v t (first _)

abbrev nil := inc Ar.empty

lemma nil_cases (i : A nil) : i = first _ ∨ i = tip _ := by
  rcases i with (_|j)|_
  · exact .inl rfl
  · exact Fin.elim0 j
  · exact .inr rfl

instance : Unique (p ⟶ nil) := by
  cases p with
  | root => exact inferInstanceAs (Unique Unit)
  | inc n => exact inferInstanceAs (Unique (n ⟶ Ar.empty))

end Hat

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Bar.RaiseCell
