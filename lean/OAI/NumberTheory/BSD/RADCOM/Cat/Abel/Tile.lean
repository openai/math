module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Box

/-!
# Abelization internals: tiles

A tile is an interval of cuts on one object. Think of it as denoting
a subquotient, with numerator `hi` and denominator `lo`. In a test
we sometimes use just the numerator of a tile.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Abel
open Ob Arr

@[ext] structure Tile (C : Sheet) where
  X : C.Ob
  hi : C.Cut
  lo : C.Cut
  led : lo ≤ hi
  bound : hi ≤ X.full

namespace Tile

variable {C : Sheet} (I J : Tile C)

lemma low : I.lo ≤ I.X.full := I.led.trans I.bound

def sub (X : C.Ob) (U : C.Cut) (h : U ≤ X.full) : Tile C :=
  ⟨X, U, ⊥, bot_le, h⟩

def all (X : C.Ob) : Tile C := sub X X.full le_rfl

@[simp] lemma all_X (X : C.Ob) : (all X).X = X := rfl
@[simp] lemma all_hi (X : C.Ob) : (all X).hi = X.full := rfl
@[simp] lemma all_lo (X : C.Ob) : (all X).lo = ⊥ := rfl

instance : HasPlus (Tile C) := ⟨fun i j =>
  ⟨_, i.X.box j.X i.hi j.hi, i.X.box j.X i.lo j.lo,
    box_mono _ _ i.led j.led, box_le_full ..⟩⟩

@[simp] lemma plus_X : (I ⊞ J).X = I.X ⊞ J.X := rfl
lemma plus_hi : (I ⊞ J).hi = I.X.box J.X I.hi J.hi := rfl
lemma plus_lo : (I ⊞ J).lo = I.X.box J.X I.lo J.lo := rfl

lemma all_plus (X Y : C.Ob) : all (X ⊞ Y) = all X ⊞ all Y := by
  apply Tile.ext <;> simp [plus_hi, plus_lo]

lemma all_injective : Function.Injective (all (C := C)) :=
  fun _ _ h => congrArg Tile.X h

end Tile

variable {C : Sheet}

/-- A host arrow carrying numerator to numerator. -/
structure Leg (I J : Tile C) (a : C.Arr) : Prop where
  on : a :ₒ I.X ⟶ J.X
  hi : a.map I.hi ≤ J.hi

/-- A leg carrying denominator to denominator also. -/
structure Carries (I J : Tile C) (a : C.Arr) : Prop extends Leg I J a where
  lo : a.map I.lo ≤ J.lo

variable {I J K : Tile C} {a b : C.Arr} {x : C.El}

lemma Leg.num (h : Leg I J a) (hx : x ∈ I.hi) : a x ∈ J.hi :=
  map_le_iff.mp h.hi _ hx

lemma Carries.den (h : Carries I J a) (hx : x ∈ I.lo) : a x ∈ J.lo :=
  map_le_iff.mp h.lo _ hx

lemma Leg.comp (k : Leg J K b) (h : Leg I J a) : Leg I K (b ⊚ a) :=
  ⟨k.on.comp h.on, map_le_iff.mpr fun _ hx => k.num (h.num hx)⟩

lemma Carries.comp (k : Carries J K b) (h : Carries I J a) :
    Carries I K (b ⊚ a) :=
  ⟨k.toLeg.comp h.toLeg, map_le_iff.mpr fun _ hx => k.den (h.den hx)⟩

lemma Leg.add (h : Leg I J a) (k : Leg I J b) : Leg I J (a + b) :=
  ⟨⟨h.on.src, h.on.tgt⟩, map_le_iff.mpr fun _ hx => by
    rw [add_apply (h.on.par k.on)]
    exact J.hi.add_mem (h.num hx) (k.num hx)⟩

lemma Carries.add (h : Carries I J a) (k : Carries I J b) :
    Carries I J (a + b) :=
  ⟨h.toLeg.add k.toLeg, map_le_iff.mpr fun _ hx => by
    rw [add_apply (h.on.par k.on)]
    exact J.lo.add_mem (h.den hx) (k.den hx)⟩

lemma Carries.neg (h : Carries I J a) : Carries I J (-a) :=
  ⟨⟨h.on.neg, map_le_iff.mpr fun _ hx => J.hi.neg_mem (h.num hx)⟩,
    map_le_iff.mpr fun _ hx => J.lo.neg_mem (h.den hx)⟩

lemma Carries.zero (I J : Tile C) : Carries I J (I.X.zero J.X) :=
  ⟨⟨on_self _, map_le_iff.mpr fun _ _ => J.hi.zero_mem⟩,
    map_le_iff.mpr fun _ _ => J.lo.zero_mem⟩

lemma Carries.byId (e : I.X = J.X) (hn : I.hi ≤ J.hi) (hd : I.lo ≤ J.lo) :
    Carries I J I.X.id :=
  ⟨⟨⟨rfl, e⟩, map_le_iff.mpr fun _ hx => hn (id_mem_of_mem _ hx)⟩,
    map_le_iff.mpr fun _ hx => hd (id_mem_of_mem _ hx)⟩

lemma Carries.id (I : Tile C) : Carries I I I.X.id :=
  .byId rfl le_rfl le_rfl

lemma Leg.id (I : Tile C) : Leg I I I.X.id := (Carries.id I).toLeg

lemma Carries.all {X Y : C.Ob} (h : a :ₒ X ⟶ Y) :
    Carries (.all X) (.all Y) a :=
  ⟨⟨h, map_le_iff.mpr fun x _ => h.apply_mem x⟩,
    by simp⟩

lemma Carries.fst (I J : Tile C) : Carries (I ⊞ J) I (I.X.fst J.X) :=
  ⟨⟨on_self _, map_le_iff.mpr fun _ hx => (mem_box.mp hx).2.1⟩,
   map_le_iff.mpr fun _ hx => (mem_box.mp hx).2.1⟩

lemma Carries.snd (I J : Tile C) : Carries (I ⊞ J) J (I.X.snd J.X) :=
  ⟨⟨on_self _, map_le_iff.mpr fun _ hx => (mem_box.mp hx).2.2⟩,
   map_le_iff.mpr fun _ hx => (mem_box.mp hx).2.2⟩

lemma Carries.inl (I J : Tile C) : Carries I (I ⊞ J) (I.X.inl J.X) :=
  ⟨⟨on_self _, le_sup_left⟩, le_sup_left⟩

lemma Carries.inr (I J : Tile C) : Carries J (I ⊞ J) (I.X.inr J.X) :=
  ⟨⟨on_self _, le_sup_right⟩, le_sup_right⟩

end OAI.NumberTheory.BSD.RADCOM.Sheet.Abel

namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Abel

/-- A sheet realizing tiles on the nose. The elements are classified by
representatives. Cuts pull back to cuts; the other direction (pushforward
of cuts) is implicit in the existence of arrows from changes of interval. -/
structure Realization (C D : Sheet) where
  obj : Tile C → D.Ob
  bij : Function.Bijective obj
  zero : obj (.all 0) = 0
  plus (I J) : obj (I ⊞ J) = obj I ⊞ obj J
  cls : Tile C → C.El → D.El
  mem {I : Tile C} {x} : x ∈ I.hi → cls I x ∈ (obj I).full
  surj (I : Tile C) {y} : y ∈ (obj I).full → ∃ x ∈ I.hi, cls I x = y
  add {I : Tile C} {x y} : x ∈ I.hi → y ∈ I.hi → cls I (x + y) = cls I x + cls I y
  ker {I : Tile C} {x} : x ∈ I.hi → (cls I x = 0 ↔ x ∈ I.lo)
  zip {I J : Tile C} {x y} : x ∈ I.hi → y ∈ J.hi →
    cls (I ⊞ J) (I.X.zip J.X x y) = (obj I).zip (obj J) (cls I x) (cls J y)
  pull (I : Tile C) (V : D.Cut) :
    ∃ U : C.Cut, ∀ x, x ∈ U ↔ x ∈ I.hi ∧ cls I x ∈ V
  induces {I J a} (h : Carries I J a) :
    ∃ f, (f :ₒ obj I ⟶ obj J) ∧ ∀ x ∈ I.hi, f (cls I x) = cls J (a x)

end OAI.NumberTheory.BSD.RADCOM.Sheet.Abel
