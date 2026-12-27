module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Exact
public import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.DownLimits

/-!
# Towers of paired complexes and ordinary complexes

First evaluate a tower at one level (or its limit), then form the ordinary complex,
using standard binary sums of the lanes in that category. Thus
`Sweep.diagram` and `Sweep.final` on a Pair of towers.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Splice

open _root_.CategoryTheory CategoryTheory Limits Category
open P3.Paired

variable {C : Type*} [Category* C] [Abelian C]

variable (C) in
/-- A paired complex as an ordinary complex, downshifted. -/
abbrev air : Pair C ℤ ⥤ CochainComplex C ℤ :=
  Pair.complexFunctor C ℤ ⋙ CochainComplex.down

scoped instance addLim [HasLimitsOfShape ℕᵒᵖ C] :
    (lim (J := ℕᵒᵖ) (C := C)).Additive :=
  Functor.additive_of_preserves_binary_products _


variable (X : Pair C ℤ)

/-- The two coordinates of a term of `air`. -/
abbrev airFrame (i : ℤ) : BinSum (X.R (i+1-1)) (X.R (i+1)) :=
  std X.R (i+1)

lemma air_term (i : ℤ) : ((air C).obj X).X i = (airFrame X i).pt := rfl

variable {X} in
lemma air_map {Y : Pair C ℤ} (f : X ⟶ Y) (i : ℤ) :
    ((air C).map f).f i = (airFrame X i).map (airFrame Y i) (f.f _) (f.f _) := rfl

namespace Sweep

/-- Evaluate the tower at a level on a paired complex. -/
abbrev one (n : ℕᵒᵖ) : Pair (ℕᵒᵖ ⥤ C) ℤ ⥤ Pair C ℤ :=
  Pair.mapFunctor ℤ ((evaluation ℕᵒᵖ C).obj n)

/-- Transition on paired complexes. -/
def oneMap {n m : ℕᵒᵖ} (f : n ⟶ m) : one (C := C) n ⟶ one m :=
  Pair.mapNatTrans ℤ ((evaluation ℕᵒᵖ C).map f)

variable (C) in
def oneFunctor : ℕᵒᵖ ⥤ (Pair (ℕᵒᵖ ⥤ C) ℤ ⥤ Pair C ℤ) where
  obj := one
  map := oneMap
  map_id _ := by ext X i; exact (X.R i).map_id _
  map_comp _ _ := by ext X i; exact (X.R i).map_comp _ _

variable (C) in
/-- The tower of ordinary complexes. -/
@[instance_reducible]
def diagram : Pair (ℕᵒᵖ ⥤ C) ℤ ⥤ ℕᵒᵖ ⥤ CochainComplex C ℤ :=
  (oneFunctor C).flip ⋙ (Functor.whiskeringRight _ _ _).obj (air C)

variable [HasLimitsOfShape ℕᵒᵖ C]

variable (C) in
/-- Evaluate by taking limit of a tower. -/
abbrev all : Pair (ℕᵒᵖ ⥤ C) ℤ ⥤ Pair C ℤ := Pair.mapFunctor ℤ lim

def leg (n : ℕᵒᵖ) : all C ⟶ one n :=
  Pair.mapNatTrans ℤ (lim.π n)

variable (C) in
abbrev final : Pair (ℕᵒᵖ ⥤ C) ℤ ⥤ CochainComplex C ℤ := all C ⋙ air C

/-- Limit projection on the ordinary complexes. -/
def π (n : ℕᵒᵖ) (X : Pair (ℕᵒᵖ ⥤ C) ℤ) :
    (final C).obj X ⟶ ((diagram C).obj X).obj n :=
  (air C).map ((leg n).app X)

@[reassoc]
lemma naturality (n : ℕᵒᵖ) {X Y : Pair (ℕᵒᵖ ⥤ C) ℤ} (f : X ⟶ Y) :
    (final C).map f ≫ π n Y = π n X ≫ ((diagram C).map f).app n := by
  simpa only [Functor.map_comp] using! (air C).congr_map ((leg n).naturality f)

variable (X : Pair (ℕᵒᵖ ⥤ C) ℤ)

def pairCone : Cone ((oneFunctor C).flip.obj X) :=
  Cone.mk ((all C).obj X) {
    app n := (leg n).app X
    naturality := by
      intro n m u
      erw [Functor.const_obj_map, id_comp]
      ext i
      exact (limit.w (X.R i) u).symm }

def pairIsLimit : IsLimit (pairCone X) :=
  Pair.isLimitOfEval _ (fun i => limit.isLimit (X.R i))

def cone : Cone ((diagram C).obj X) :=
  (air C).mapCone (pairCone X)

def isLimit : IsLimit (cone X) :=
  isLimitOfPreserves (air C) (pairIsLimit X)

@[reassoc]
lemma w {n m : ℕᵒᵖ} (f : n ⟶ m) :
    π n X ≫ ((diagram C).obj X).map f = π m X :=
  (cone X).w f

lemma π_f (n : ℕᵒᵖ) (i : ℤ) :
    (π n X).f i = (airFrame ((all C).obj X) i).map (airFrame ((one n).obj X) i)
      (limit.π (X.R (i+1-1)) n) (limit.π (X.R (i+1)) n) :=
  air_map _ _

omit [HasLimitsOfShape ℕᵒᵖ C] in
lemma epi_map {n m : ℕᵒᵖ} (u : n ⟶ m) (h : ∀ i, Epi ((X.R i).map u)) :
    Epi (((diagram C).obj X).map u) := by
  change Epi ((air C).map ((oneMap u).app X))
  have : Epi ((oneMap u).app X) := Pair.epi_of_lanes _ h
  infer_instance

lemma epi_π (n : ℕᵒᵖ) (h : ∀ i, Epi (limit.π (X.R i) n)) :
    Epi (π n X) := by
  change Epi ((air C).map ((leg n).app X))
  have : Epi ((leg n).app X) := Pair.epi_of_lanes _ h
  infer_instance

end Sweep

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Splice
