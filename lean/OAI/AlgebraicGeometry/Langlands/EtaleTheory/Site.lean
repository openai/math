module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.SheafPsh
public import OAI.NumberTheory.Langlands.AG.Limits
public import Mathlib.CategoryTheory.Filtered.Basic

/-! # Sites of charts with a family of probes -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG.Space

/--
A site structure on spaces:

* Chart morphisms, stable under pullback and composition and satisfying
  cancellation.
* A family of probes. Covers are chart families jointly surjective on
  morphisms from every probe.
-/
structure Site where
  Chart {X Y : Spc} : (X ⟶ Y) → Prop
  id (X) : Chart (𝟙 X)
  comp {X Y Z} {f : X ⟶ Y} {g : Y ⟶ Z} : Chart f → Chart g → Chart (f ≫ g)
  cancel {X Y Z} {f : X ⟶ Y} {g : Y ⟶ Z} : Chart g → Chart (f ≫ g) → Chart f
  base_change {P X Y Z} {f : X ⟶ Z} {g : Y ⟶ Z} {p : P ⟶ X} {q : P ⟶ Y} :
    IsPullback p q f g → Chart g → Chart p
  Probe : Type 1
  space : Probe → Spc

namespace Site

variable (S : Site) {W X Y Z P : Spc}

lemma fst (f : X ⟶ Z) {g : Y ⟶ Z} : S.Chart g → S.Chart (pb.fst f g) :=
  S.base_change (pb.isPullback ..)

lemma snd (g : Y ⟶ Z) {f : X ⟶ Z} : S.Chart f → S.Chart (pb.snd f g) :=
  S.base_change (pb.isPullback ..).flip

/-- Neighborhood of the morphism x. -/
structure Nhd (x : P ⟶ X) where
  U : Spc
  u : U ⟶ X
  chart : S.Chart u
  t : P ⟶ U
  w : t ≫ u = x

lemma exists_equalizer {u : Y ⟶ X} (hu : S.Chart u)
    (f g : Z ⟶ Y) (h : f ≫ u = g ≫ u)
    (z : P ⟶ Z) (hz : z ≫ f = z ≫ g) :
    ∃ M : S.Nhd z, M.u ≫ f = M.u ≫ g := by
  let j : Y ⟶ pb u u := pb.lift (𝟙 _) (𝟙 _) rfl
  have hj : S.Chart j := S.cancel (S.fst _ hu) (S.id Y)
  let a := pb.lift f g h
  let t : P ⟶ pb a j := pb.lift z (z ≫ f) (pb.hom_ext rfl hz.symm)
  refine ⟨⟨_, _, S.fst a hj, t, rfl⟩, ?_⟩
  have h₁ := congrArg (· ≫ pb.fst _ _) (pb.condition a j)
  have h₂ := congrArg (· ≫ pb.snd _ _) (pb.condition a j)
  exact h₁.trans h₂.symm

namespace Nhd

def self (x : P ⟶ X) : S.Nhd x :=
  ⟨_, _, S.id _, x, rfl⟩

variable {S} {x : P ⟶ X}

/-- Refinement arrow. -/
@[ext]
structure Hom (M N : S.Nhd x) where
  map : N.U ⟶ M.U
  over : map ≫ M.u = N.u
  under : N.t ≫ map = M.t

instance : SmallCategory (S.Nhd x) where
  Hom := Hom
  id _ := ⟨𝟙 _, rfl, rfl⟩
  comp f g :=
    ⟨g.map ≫ f.map, by rw [Category.assoc, f.over, g.over],
      by rw [← Category.assoc, g.under, f.under]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

def fromSelf (M : S.Nhd x) : self S x ⟶ M :=
  ⟨M.u, rfl, M.w⟩

/-- Postcompose with a chart. -/
@[simps]
def post (M : S.Nhd x) {f : X ⟶ Y} (hf : S.Chart f) : S.Nhd (x ≫ f) :=
  ⟨_, _, S.comp M.chart hf, M.t, by rw [← Category.assoc, M.w]⟩

/-- Refine by a neighborhood. -/
@[simps]
def refine (M : S.Nhd x) (N : S.Nhd M.t) : S.Nhd x :=
  ⟨_, _, S.comp N.chart M.chart, N.t, by rw [← Category.assoc, N.w, M.w]⟩

def refineHom (M : S.Nhd x) (N : S.Nhd M.t) : M ⟶ M.refine N :=
  ⟨N.u, rfl, N.w⟩

lemma Hom.chart {M N : S.Nhd x} (f : M ⟶ N) : S.Chart f.map :=
  S.cancel M.chart (by rw [f.over]; exact N.chart)

/-- Pull back a neighborhood. -/
@[simps]
def pull (M : S.Nhd x) (f : Y ⟶ X) (y : P ⟶ Y) (e : y ≫ f = x) : S.Nhd y :=
  ⟨_, _, S.fst f M.chart, pb.lift y M.t (e.trans M.w.symm), rfl⟩

instance : IsFiltered (S.Nhd x) where
  nonempty := ⟨self S x⟩
  cocone_objs M N :=
    ⟨M.refine (N.pull _ _ M.w), M.refineHom _, ⟨pb.snd .., (pb.condition ..).symm, rfl⟩, trivial⟩
  cocone_maps {M N} f g := by
    obtain ⟨K,h⟩ := S.exists_equalizer M.chart f.map g.map (f.over.trans g.over.symm)
      N.t (f.under.trans g.under.symm)
    exact ⟨_, N.refineHom K, Hom.ext h⟩

def fromPull (M : S.Nhd x) {f : Y ⟶ X} {y : P ⟶ Y} (e : y ≫ f = x)
    (N : S.Nhd y) (g : N.U ⟶ M.U) (w : g ≫ M.u = N.u ≫ f) (h : N.t ≫ g = M.t) :
    M.pull f y e ⟶ N :=
  ⟨pb.lift N.u g w.symm, rfl, pb.hom_ext N.w h⟩

end Nhd

end Site
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
