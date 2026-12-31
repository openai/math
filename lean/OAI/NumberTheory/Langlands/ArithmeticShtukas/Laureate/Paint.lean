module

public import OAI.NumberTheory.Langlands.DG.Brand.BrandAcross
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.Tint

/-!
# Paint a row via a word
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open CategoryTheory DG
open Camera DG.Brand
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {S : Store} {W : Stock K S}
variable {C : Type} [SmallCategory C] [Preadditive C]
variable {X Y : K} {U V : C} {M : Type}

def Paint (T : Tint W C) (p : Brand C)
    (f : M → W.arr X Y) (g : M → (U ⟶ V)) : Prop :=
  Fits p (T.obj X) U ∧ ∃ q, Fits q (T.obj Y) V ∧ ∀ i, Across p q (T.send (f i)) (g i)

abbrev Dot (T : Tint W C) (p : Brand C) (f : W.arr X Y) (g : U ⟶ V) : Prop :=
  Paint T p (fun _ : Unit => f) (fun _ => g)

variable {T : Tint W C} {p : Brand C} {f : M → W.arr X Y} {g : M → (U ⟶ V)}

lemma paint (i : T.obj X ≅ U) : Paint T (sig i) f g ↔ T.Shows i f g := by
  constructor
  · rintro ⟨-,q,⟨j,rfl⟩,h⟩; exact ⟨j,fun m => (across i j).mp (h m)⟩
  · rintro ⟨j,h⟩; exact ⟨fits i,sig j,fits j, fun m => (across i j).mpr (h m)⟩

lemma dot (i : T.obj X ≅ U) {f : W.arr X Y} {g : U ⟶ V} :
    Dot T (sig i) f g ↔ T.Reads i f g := by
  rw [Dot, paint]
  exact exists_congr fun j => ⟨fun h => h (), fun h _ => h⟩


lemma Paint.change (h : Paint T p f g) {a b U' V'} (t : Fits a U U') (s : Fits b V V')
    {k : M → (U' ⟶ V')} (l : ∀ m, Across a b (g m) (k m)) :
    Paint T (p*a) f k :=
  let ⟨x,_,y,e⟩ := h
  ⟨x.trans t, _, y.trans s, fun m => (e m).trans (l m)⟩

lemma Dot.change {f : W.arr X Y} {g : U ⟶ V} (h : Dot T p f g)
    {a b U' V'} {k : U' ⟶ V'} (l : Across a b g k) :
    Dot T (p*a) f k :=
  Paint.change h l.1 l.2 (fun _ => l)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
