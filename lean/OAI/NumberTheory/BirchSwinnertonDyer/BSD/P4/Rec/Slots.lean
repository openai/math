module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Echo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Sandwich

/-! # Lanes and terms -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits
open BSD.P3.Paired

namespace BSD.P4.Rec

variable {C : Type*} [Category C] [Preadditive C]
  {D : Type*} [Category D] [Preadditive D]

/-- A sequence of lanes and a chosen decomposition of its terms. -/
structure Slots (C : Type*) [Category C] [Preadditive C] where
  lane : ℤ → C
  sum : Sums lane

namespace Slots

variable (X Y Z : Slots C)

abbrev term (i : ℤ) : C := (X.sum i).pt

/-- Duplicated lane arrows. -/
def dia (f : ∀ n, X.lane n ⟶ Y.lane n) (i : ℤ) : X.term i ⟶ Y.term i :=
  (X.sum i).map (Y.sum i) (f _) (f _)

@[instance_reducible, simps -isSimp]
def image (F : C ⥤ D) [F.Additive] : Slots D where
  lane i := F.obj (X.lane i)
  sum i := (X.sum i).image F

section

variable (f : ∀ n, X.lane n ⟶ Y.lane n) (i : ℤ)

@[reassoc (attr := simp)]
lemma inl_dia : (X.sum i).inl ≫ X.dia Y f i = f _ ≫ (Y.sum i).inl :=
  BinSum.inl_map ..

@[reassoc (attr := simp)]
lemma inr_dia : (X.sum i).inr ≫ X.dia Y f i = f _ ≫ (Y.sum i).inr :=
  BinSum.inr_map ..

@[reassoc (attr := simp)]
lemma dia_fst : X.dia Y f i ≫ (Y.sum i).fst = (X.sum i).fst ≫ f _ :=
  BinSum.map_fst ..

@[reassoc (attr := simp)]
lemma dia_snd : X.dia Y f i ≫ (Y.sum i).snd = (X.sum i).snd ≫ f _ :=
  BinSum.map_snd ..

@[reassoc]
lemma dia_dia (g : ∀ n, Y.lane n ⟶ Z.lane n) :
    X.dia Y f i ≫ Y.dia Z g i = X.dia Z (fun n ↦ f n ≫ g n) i :=
  BinSum.map_map ..

@[simp]
lemma dia_id : X.dia X (fun _ ↦ 𝟙 _) i = 𝟙 _ := BinSum.map_id ..

@[simp]
lemma dia_zero : X.dia Y (fun _ ↦ 0) i = 0 := BinSum.map_zero ..

lemma dia_add (g : ∀ n, X.lane n ⟶ Y.lane n) :
    X.dia Y (fun n ↦ f n + g n) i = X.dia Y f i + X.dia Y g i :=
  BinSum.map_add ..

lemma dia_sub (g : ∀ n, X.lane n ⟶ Y.lane n) :
    X.dia Y (fun n ↦ f n - g n) i = X.dia Y f i - X.dia Y g i :=
  BinSum.map_sub ..

@[reassoc (attr := simp)]
lemma echo_dia :
    echo X.sum i ≫ X.dia Y f _ = f i ≫ echo Y.sum i :=
  echo_map X.sum Y.sum f i

@[reassoc (attr := simp)]
lemma dia_πecho :
    X.dia Y f _ ≫ πecho Y.sum i = πecho X.sum i ≫ f i :=
  map_πecho X.sum Y.sum f i

lemma map_dia (F : C ⥤ D) [F.Additive] :
    F.map (X.dia Y f i) =
    (X.image F).dia (Y.image F) (fun n ↦ F.map (f n)) i :=
  BinSum.image_map ..

end

lemma term_zero (i : ℤ) (l : IsZero (X.lane (i - 1))) (r : IsZero (X.lane i)) :
    IsZero (X.term i) := by
  rw [IsZero.iff_id_eq_zero, ← (X.sum i).total]
  rw [l.eq_of_tgt (X.sum i).fst 0, r.eq_of_tgt (X.sum i).snd 0]; simp

/-- The reference differential. -/
def d0 (i : ℤ) : X.term i ⟶ X.term (i + 1) :=
  (Blocks.basic X.lane).d X.sum i

@[reassoc]
lemma d0_dia (f : ∀ n, X.lane n ⟶ Y.lane n) (i : ℤ) :
    X.dia Y f i ≫ Y.d0 i = X.d0 i ≫ X.dia Y f (i + 1) :=
  (Blocks.basic_inter f).d ..

lemma d0_eq (i : ℤ) : X.d0 i = (X.sum i).snd ≫ echo X.sum i := by
  simp [d0, Blocks.d, Blocks.block', BinSum.mat, echo]

lemma map_d0 (F : C ⥤ D) [F.Additive] (i : ℤ) :
    F.map (X.d0 i) = (X.image F).d0 i := by
  simp [d0, Blocks.map_d, image]

@[instance_reducible]
def pair (d : ∀ i, X.term i ⟶ X.term (i + 1))
    (sq : ∀ i, d i ≫ d (i + 1) = 0) : Pair C ℤ where
  R := X.lane
  blocks := Blocks.ofD X.sum d
  isDiff := Blocks.isDiff_ofD _ _ sq

lemma pair_d (d : ∀ i, X.term i ⟶ X.term (i + 1)) (sq) (i : ℤ) :
    (X.pair d sq).blocks.d X.sum i = d i :=
  Blocks.d_ofD ..

end Slots

end BSD.P4.Rec

end OAI.NumberTheory.BirchSwinnertonDyer
