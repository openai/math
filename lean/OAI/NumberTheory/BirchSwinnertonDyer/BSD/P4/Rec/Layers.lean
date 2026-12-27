module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Slots
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SumFrame

/-! # More on slot layouts -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits
open Category Preadditive

namespace BSD.P4.Rec

variable {C : Type*} [Category C] [Preadditive C]


variable {D : Type*} [Category D] [Preadditive D]

/-- Choose the old lane (echo) or new lane in a term. -/
inductive Rest
| echo
| new
deriving DecidableEq, Repr, Inhabited

@[instance_reducible] def Rest.idx (b : Rest) (i : ℤ) : ℤ :=
  match b with
  | .echo => i - 1
  | .new => i
@[simp] lemma Rest.idx_echo (i) : Rest.echo.idx i = i - 1 := rfl
@[simp] lemma Rest.idx_new (i) : Rest.new.idx i = i := rfl

instance : Fintype Rest where
  elems := {.echo,.new}
  complete := by rintro (_|_) <;> simp

namespace Slots

variable (X Y Z : Slots C)

def feed (b : Rest) (i : ℤ) :
    X.lane (b.idx i) ⟶ X.term i :=
  match b with
  | .echo => (X.sum i).inl
  | .new => (X.sum i).inr

def tap (b : Rest) (i : ℤ) :
    X.term i ⟶ X.lane (b.idx i) :=
  match b with
  | .echo => (X.sum i).fst
  | .new => (X.sum i).snd

variable (f : ∀ n, X.lane n ⟶ Y.lane n) (b : Rest) (i : ℤ)

@[reassoc (attr := simp)] lemma feed_tap : X.feed b i ≫ X.tap b i = 𝟙 _ := by
  cases b <;> simp [feed,tap]

@[reassoc] lemma feed_dia : X.feed b i ≫ X.dia Y f i = f _ ≫ Y.feed b i := by
  cases b <;> simp [feed]

@[reassoc] lemma dia_tap : X.dia Y f i ≫ Y.tap b i = X.tap b i ≫ f _ := by
  cases b <;> simp [tap]

variable {T : C}

lemma feed_ext {u v : X.term i ⟶ T}
    (h : ∀ b, X.feed b i ≫ u = X.feed b i ≫ v) : u = v :=
  (X.sum i).hom_ext' (h .echo) (h .new)

lemma tap_ext {u v : T ⟶ X.term i}
    (h : ∀ b, u ≫ X.tap b i = v ≫ X.tap b i) : u = v :=
  (X.sum i).hom_ext (h .echo) (h .new)

variable (w : ∀ c : Rest, X.lane (c.idx i) ⟶ T)

def input : X.term i ⟶ T :=
  (X.sum i).desc (w .echo) (w .new)

@[reassoc (attr := simp)] lemma feed_input :
    X.feed b i ≫ X.input i w = w b := by
  cases b <;> simp [input,feed]

lemma input_feed (v : X.term i ⟶ T) :
    X.input i (fun c => X.feed c i ≫ v) = v :=
  X.feed_ext i (by intro c; simp)

section

variable (F : C ⥤ D) [F.Additive]

lemma map_feed : F.map (X.feed b i) = (X.image F).feed b i := by
  cases b <;> rfl

lemma map_tap : F.map (X.tap b i) = (X.image F).tap b i := by
  cases b <;> rfl

lemma map_input :
    F.map (X.input i w) = (X.image F).input i (fun c => F.map (w c)) :=
  BinSum.image_desc ..

end
end Slots

/-- Lane-wise binary sum layout. -/
structure Layers (X Y Z : Slots C) where
  lane (n : ℤ) : SumFrame (X.lane n) (Y.lane n) (Z.lane n)

namespace Layers

variable {X Y Z : Slots C} (L : Layers X Y Z)

abbrev fst n := (L.lane n).fst
abbrev snd n := (L.lane n).snd
abbrev inl n := (L.lane n).inl
abbrev inr n := (L.lane n).inr

/-- Slot-wise binary sum layout from the lane layout. -/
def seat (i : ℤ) : SumFrame (X.term i) (Y.term i) (Z.term i) :=
  { (Z.sum i).fixed.interchange (L.lane _) (L.lane _)
      (X.sum i).fixed (Y.sum i).fixed with
    fst := Z.dia X L.fst i
    snd := Z.dia Y L.snd i
    inl := X.dia Z L.inl i
    inr := Y.dia Z L.inr i }

variable (i : ℤ)

lemma seat_fst : (L.seat i).fst = Z.dia X L.fst i := rfl
lemma seat_snd : (L.seat i).snd = Z.dia Y L.snd i := rfl
lemma seat_inl : (L.seat i).inl = X.dia Z L.inl i := rfl
lemma seat_inr : (L.seat i).inr = Y.dia Z L.inr i := rfl

section

variable (F : C ⥤ D) [F.Additive]

def image : Layers (X.image F) (Y.image F) (Z.image F) where
  lane n := (L.lane n).image F

@[simp] lemma image_lane : (L.image F).lane i = (L.lane i).image F := rfl


lemma frame_ext {A B T : D} {s t : SumFrame A B T}
    (p : s.fst = t.fst) (q : s.snd = t.snd)
    (l : s.inl = t.inl) (r : s.inr = t.inr) : s = t := by
  cases s
  cases t
  congr

lemma image_seat : (L.seat i).image F = (L.image F).seat i :=
  frame_ext (Z.map_dia X L.fst i F) (Z.map_dia Y L.snd i F)
    (X.map_dia Z L.inl i F) (Y.map_dia Z L.inr i F)

end
variable (b : Rest)

@[reassoc] lemma feed_fst :
    Z.feed b i ≫ (L.seat i).fst =
      (L.lane _).fst ≫ X.feed b i :=
  Z.feed_dia X L.fst b i

@[reassoc] lemma fst_tap :
    (L.seat i).fst ≫ X.tap b i =
      Z.tap b i ≫ (L.lane _).fst :=
  Z.dia_tap X L.fst b i

@[reassoc] lemma d0_fst :
    (L.seat i).fst ≫ X.d0 i = Z.d0 i ≫ (L.seat (i+1)).fst :=
  Z.d0_dia X L.fst i

@[reassoc] lemma feed_snd :
    Z.feed b i ≫ (L.seat i).snd =
      (L.lane _).snd ≫ Y.feed b i :=
  Z.feed_dia Y L.snd b i

@[reassoc] lemma snd_tap :
    (L.seat i).snd ≫ Y.tap b i =
      Z.tap b i ≫ (L.lane _).snd :=
  Z.dia_tap Y L.snd b i

@[reassoc] lemma d0_snd :
    (L.seat i).snd ≫ Y.d0 i = Z.d0 i ≫ (L.seat (i+1)).snd :=
  Z.d0_dia Y L.snd i

@[reassoc] lemma feed_inl :
    X.feed b i ≫ (L.seat i).inl =
      (L.lane _).inl ≫ Z.feed b i :=
  X.feed_dia Z L.inl b i

@[reassoc] lemma inl_tap :
    (L.seat i).inl ≫ Z.tap b i =
      X.tap b i ≫ (L.lane _).inl :=
  X.dia_tap Z L.inl b i

@[reassoc] lemma d0_inl :
    (L.seat i).inl ≫ Z.d0 i = X.d0 i ≫ (L.seat (i+1)).inl :=
  X.d0_dia Z L.inl i

@[reassoc] lemma feed_inr :
    Y.feed b i ≫ (L.seat i).inr =
      (L.lane _).inr ≫ Z.feed b i :=
  Y.feed_dia Z L.inr b i

@[reassoc] lemma inr_tap :
    (L.seat i).inr ≫ Z.tap b i =
      Y.tap b i ≫ (L.lane _).inr :=
  Y.dia_tap Z L.inr b i

@[reassoc] lemma d0_inr :
    (L.seat i).inr ≫ Z.d0 i = Y.d0 i ≫ (L.seat (i+1)).inr :=
  Y.d0_dia Z L.inr i

end Layers

end BSD.P4.Rec

end OAI.NumberTheory.BirchSwinnertonDyer
