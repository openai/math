module

public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import OAI.NumberTheory.Langlands.PriceCuts

/-!
# Functoriality of truncations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Cuts

open CategoryTheory Limits

variable {C : TriCat.{0}} (P : Cuts C) (p : ℝ) {X Y Z : C}

def inc (X : C) : P.upper p X ⟶ X :=
  (P.cut p X).ext.choose

def proj (X : C) : X ⟶ P.lower p X :=
  (P.cut p X).ext.choose_spec.choose

lemma cut_tri (X : C) : C.tri (P.inc p X) (P.proj p X) :=
  (P.cut p X).ext.choose_spec.choose_spec

def liftInc (h : P.High p Y) (f : Y ⟶ X) : Y ⟶ P.upper p X :=
  (P.lift (P.cut_tri p X) (P.lower_low p X) h f).choose

@[reassoc]
lemma liftInc_inc (h : P.High p Y) (f : Y ⟶ X) :
    P.liftInc p h f ≫ P.inc p X = f :=
  (P.lift (P.cut_tri p X) (P.lower_low p X) h f).choose_spec

lemma inc_ext (h : P.High p Y) {f g : Y ⟶ P.upper p X}
    (eq : f ≫ P.inc p X = g ≫ P.inc p X) : f = g :=
  P.lift_ext (P.cut_tri p X) (P.low_mono (P.lower_low p X) (by linarith)) h eq

lemma inc_iso (h : P.High p X) : IsIso (P.inc p X) :=
  (P.cut_tri p X).iso₁ (P.lower_zero h)

def upperMap (f : X ⟶ Y) : P.upper p X ⟶ P.upper p Y :=
  P.liftInc p (P.upper_high ..) (P.inc p X ≫ f)

@[reassoc]
lemma upperMap_inc (f : X ⟶ Y) :
    P.upperMap p f ≫ P.inc p Y = P.inc p X ≫ f :=
  P.liftInc_inc ..

lemma upperMap_id (X : C) : P.upperMap p (𝟙 X) = 𝟙 _ := by
  apply P.inc_ext p (P.upper_high p X)
  simp only [upperMap_inc, Category.id_comp, Category.comp_id]

lemma upperMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    P.upperMap p (f ≫ g) = P.upperMap p f ≫ P.upperMap p g := by
  apply P.inc_ext p (P.upper_high p X)
  rw [upperMap_inc, Category.assoc, upperMap_inc, upperMap_inc_assoc]

lemma upperMap_add (f g : X ⟶ Y) :
    P.upperMap p (f+g) = P.upperMap p f + P.upperMap p g := by
  apply P.inc_ext p (P.upper_high p X)
  rw [upperMap_inc, Preadditive.add_comp, upperMap_inc, upperMap_inc, Preadditive.comp_add]

def upperF : C ⥤ C :=
  ⟨P.upper p, P.upperMap p, P.upperMap_id p, P.upperMap_comp p⟩

instance : (P.upperF p).Additive := ⟨fun {_ _ f g} => P.upperMap_add p f g⟩

def descProj (h : P.Low p Y) (f : X ⟶ Y) : P.lower p X ⟶ Y :=
  (P.desc (P.cut_tri p X) (P.upper_high p X) h f).choose

@[reassoc]
lemma proj_descProj (h : P.Low p Y) (f : X ⟶ Y) :
    P.proj p X ≫ P.descProj p h f = f :=
  (P.desc (P.cut_tri p X) (P.upper_high p X) h f).choose_spec

lemma proj_ext (h : P.Low p Y) {f g : P.lower p X ⟶ Y}
    (eq : P.proj p X ≫ f = P.proj p X ≫ g) : f = g :=
  P.desc_ext (P.cut_tri p X) (P.upper_high p X) (P.low_mono h (by linarith)) eq

lemma proj_iso (h : P.Low p X) : IsIso (P.proj p X) :=
  (P.cut_tri p X).iso₂ (P.upper_zero h)

def lowerMap (f : X ⟶ Y) : P.lower p X ⟶ P.lower p Y :=
  P.descProj p (P.lower_low ..) (f ≫ P.proj p Y)

@[reassoc]
lemma proj_lowerMap (f : X ⟶ Y) :
    P.proj p X ≫ P.lowerMap p f = f ≫ P.proj p Y :=
  P.proj_descProj ..

lemma lowerMap_id (X : C) : P.lowerMap p (𝟙 X) = 𝟙 _ := by
  apply P.proj_ext p (P.lower_low p X)
  simp only [proj_lowerMap, Category.id_comp, Category.comp_id]

lemma lowerMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    P.lowerMap p (f ≫ g) = P.lowerMap p f ≫ P.lowerMap p g := by
  apply P.proj_ext p (P.lower_low p Z)
  rw [proj_lowerMap, proj_lowerMap_assoc, proj_lowerMap, Category.assoc]

lemma lowerMap_add (f g : X ⟶ Y) :
    P.lowerMap p (f+g) = P.lowerMap p f + P.lowerMap p g := by
  apply P.proj_ext p (P.lower_low p Y)
  rw [proj_lowerMap, Preadditive.comp_add, proj_lowerMap, proj_lowerMap, Preadditive.add_comp]

def lowerF : C ⥤ C :=
  ⟨P.lower p, P.lowerMap p, P.lowerMap_id p, P.lowerMap_comp p⟩

instance : (P.lowerF p).Additive := ⟨fun {_ _ f g} => P.lowerMap_add p f g⟩

def pieceMap (a b : ℝ) (f : X ⟶ Y) : P.piece a b X ⟶ P.piece a b Y :=
  P.lowerMap b (P.upperMap a f)

lemma pieceMap_id (a b : ℝ) (X : C) : P.pieceMap a b (𝟙 X) = 𝟙 _ := by
  unfold pieceMap piece
  rw [upperMap_id, lowerMap_id]

lemma pieceMap_comp (a b : ℝ) (f : X ⟶ Y) (g : Y ⟶ Z) :
    P.pieceMap a b (f ≫ g) = P.pieceMap a b f ≫ P.pieceMap a b g := by
  unfold pieceMap piece
  rw [upperMap_comp, lowerMap_comp]

lemma pieceMap_add (a b : ℝ) (f g : X ⟶ Y) :
    P.pieceMap a b (f+g) = P.pieceMap a b f + P.pieceMap a b g := by
  unfold pieceMap piece
  rw [upperMap_add, lowerMap_add]

end OAI.NumberTheory.Langlands.Cuts
