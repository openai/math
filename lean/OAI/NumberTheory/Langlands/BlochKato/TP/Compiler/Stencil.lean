module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Word
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.Order.Pi
public import Mathlib.Algebra.Order.Monoid.Prod

/-!
# Stencils for direct formulas in the spectral script

Actors in a ring R are split in pieces. Index these pieces by
approximate anchors (exponent vectors), typically positions after rounding
to the mesh, obtaining a stencil.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Compiler

/-- Upper endpoint, then negative lower. -/
abbrev Box (ι : Type*) := ι → ℝ × ℝ

variable {ι R : Type*}

def point (x : ι → ℝ) : Box ι := fun i => (x i, -x i)

/-- A point at mesh coordinates z. -/
def post (N : ℕ) (z : ι → ℤ) : Box ι := point fun i => z i / (N : ℝ)

def pad (d : ℝ) : Box ι := fun _ => (d,d)

/-- Actors with bounded shifts. -/
structure Laws [Ring R] (shift : R → Box ι → Prop) : Prop where
  zero (b) : shift 0 b
  one : shift 1 0
  add {x y b} : shift x b → shift y b → shift (x+y) b
  neg {x b} : shift x b → shift (-x) b
  mul {x y b c} : shift x b → shift y c → shift (x*y) (b+c)
  mono {x b c} : shift x b → b ≤ c → shift x c

abbrev Stencil (ι R : Type*) [Zero R] := (ι → ℤ) →₀ R

namespace Stencil

variable [Ring R] (s : Stencil ι R)

def total : R := s.sum fun _ x => x

def slice (i : ι) (k : ℤ) : R :=
  s.sum fun z x => if z i = k then x else 0

/-- Each piece is near its anchor; anchors are near the assigned box.
D is a fixed constant measured in mesh units. -/
structure Fits (shift : R → Box ι → Prop) (N : ℕ) (D : ℝ) (b : Box ι) : Prop where
  price : ∀ z, s z ≠ 0 → post N z ≤ b + pad (D/N)
  piece : ∀ z, shift (s z) (post N z + pad (D/N))

/-- Anchors supported on one axis. -/
def On (i : ι) : Prop :=
  ∀ z, s z ≠ 0 → ∀ j ≠ i, z j = 0

/-- Anchors supported on a pair. -/
def OnPair (i j : ι) : Prop :=
  ∀ z, s z ≠ 0 → ∀ k, k ≠ i → k ≠ j → z k = 0

/-- Cheap to store: anchors vary on at most one axis.
For letters using only drivers. Allows anchors not thru the origin. -/
def Thin : Prop :=
  ∃ i : ι, ∃ a : ι → ℤ, ∀ z, s z ≠ 0 → ∀ j ≠ i, z j = a j

/-- Anchors vary on at most two axes.
For letters allowed to use passengers. -/
def Narrow : Prop :=
  ∃ i j : ι, ∃ a : ι → ℤ, ∀ z, s z ≠ 0 → ∀ k, k ≠ i → k ≠ j → z k = a k

end Stencil

open Spec

/-- Check that a direct equation can be certified by stencils. Independent
of boxes. Requires either:
* Thin letters only and exact evaluation, or
* A bilinear list, folding along one axis. There is then a telescope
  certificate (small local relations).
-/
inductive Checked [Ring R] {T : Type*} (s : T → Stencil ι R) : Word T → Prop
  | exact (q : Word T) (ht : ∀ t ∈ q.vars, (s t).Thin)
      (eq : q.eval (fun t => (s t).total) = 0) :
      Checked s q
  | fold (l : List (T × T)) (i j : ι) (hne : i ≠ j)
      (hd : ∀ p ∈ l, (s p.1).On i)
      (hx : ∀ p ∈ l, (s p.2).OnPair i j)
      (eq : ∀ k : ℤ,
        (l.map (fun p => (s p.1).total * (s p.2).slice j k)).sum = 0) :
      Checked s (.bilinear l)

namespace Stencil

variable [Ring R] {s : Stencil ι R}

lemma On.thin {i : ι} (hs : s.On i) : s.Thin := ⟨i,0,hs⟩

lemma On.onPair {i : ι} (hs : s.On i) (j : ι) : s.OnPair i j :=
  fun z hz k h _ => hs z hz k h

lemma Thin.narrow (hs : s.Thin) : s.Narrow := by
  obtain ⟨i,a,h⟩ := hs
  exact ⟨i,i,a, fun z hz k he _ => h z hz k he⟩

lemma OnPair.narrow {i j : ι} (hs : s.OnPair i j) : s.Narrow := ⟨i,j,0,hs⟩

lemma OnPair.symm {i j : ι} (hs : s.OnPair i j) : s.OnPair j i := by
  exact fun z hz k hj hi => hs z hz k hi hj

end Stencil

end OAI.NumberTheory.Langlands.BlochKato.TP.Compiler
