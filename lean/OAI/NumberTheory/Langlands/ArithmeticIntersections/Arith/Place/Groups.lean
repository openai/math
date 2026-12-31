module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Grouping places

This file defines `Groups`, the relation between a place and its components, and
natural arrows associated to the grouping, by their universal properties.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} {ι : Type}

/-- Domination, tested on the positive ray. -/
def Under (v u : R.Place) : Prop :=
  ∀ t, 0 ≤ t → v.path t ≤ u.path t

/-- Grouping of finitely many coprime places. Equivalently, for finitely many coprime
places, `u.path` is the tensor product. We use the universal property. -/
structure Groups (u : R.Place) (v : ι → R.Place) : Prop where
  finite : Finite ι
  under : ∀ i, (v i).Under u
  coprime : Pairwise fun i j => (v i).Coprime (v j)
  sum_weight : ∀ [Fintype ι], ∑ i, (v i).weight = u.weight

/-- A projector to the `v`-local part, if it exists. -/
structure IsPartProj (v : R.Place) {X : R.C} (p : Mor X X) : Prop where
  isLocal : v.IsLocal p.range.obj
  in_proj {Y} : v.IsLocal Y → ∀ f : Mor Y X, f ≫ₐ p = f
  proj_out {Y} : v.IsLocal Y → ∀ f : Mor X Y, p ≫ₐ f = f

def partProj (v : R.Place) (X : R.C) : Mor X X :=
  open Classical in if h : ∃ p, v.IsPartProj p then h.choose else 0

def part (v : R.Place) (X : R.C) : Sb X := (v.partProj X).range

variable (u v : R.Place) (a b : ℝ)

/-- Projection to the sector. Test on common lifts into `line b`. -/
def IsSectorProj (p : Mor (u.window a b) (v.window a b)) : Prop :=
  ∀ (A : R.Bundle) (f : Mor A.obj (u.line b)) (g : Mor A.obj (v.line b)),
    A.map (u.lineBundle b) f = A.map (v.lineBundle b) g →
    f ≫ₐ u.windowProj a b ≫ₐ p = g ≫ₐ v.windowProj a b

def sectorProj : Mor (u.window a b) (v.window a b) :=
  open Classical in if h : ∃ p, u.IsSectorProj v a b p then h.choose else 0

def sectorIn : Mor (v.window a b) (u.window a b) :=
  open Classical in if h : ∃ i, i ≫ₐ u.sectorProj v a b = aid _ then h.choose else 0

/-- Project and inject between reductions. -/
def partOut (X : R.C) : Mor (u.reduce a b X) (v.reduce a b X) := X ◁ₐ u.sectorProj v a b

def partIn (X : R.C) : Mor (v.reduce a b X) (u.reduce a b X) := X ◁ₐ u.sectorIn v a b

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
