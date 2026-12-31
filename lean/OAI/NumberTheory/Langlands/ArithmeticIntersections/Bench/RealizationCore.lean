module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Pave.RealizationDefs
public import OAI.NumberTheory.Langlands.Search.Window

/-!
# Band geometry for Gaussian search

The configurations used by the band and jet searches of P1, "A cut
common to all the tests" and "One restriction for all the coordinates".
We use `Pave.RealizationDefs` coordinates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Pave Search

/-- The first-color geometry and marker sites. -/
structure Bench (g n : ℕ) (S L : Type) where
  P : Pavement (Fin g) S L
  site (j : Fin g) : Search.Lab g n j.succ → S
  opp : Fin g → S

namespace Bench

variable {g n : ℕ} {S L : Type} (b : Bench g n S L)

def sites (l : Labels g n) : Fin g → S :=
  fun i => b.site i (l i.succ)

/-- All the sites in a list come from the grid. -/
def Marked (s : Fin g → S) : Prop := ∀ i, s i ∈ Set.range (b.site i)

structure Valid [CompleteLattice L] [Ranked L] (w : ℝ) : Prop
    extends b.P.Valid w where
  inj (i) : Function.Injective (b.site i)
  spare (i) : b.opp i ∉ Set.range (b.site i)

/-- Initial base positions. Left of zero by so much that the level
costs are negligible. -/
def base (g n : ℕ) (a : Search.Lab g n 0) : ℝ :=
  - (T g n : ℝ) ^ 4 - 4 * ((Fintype.equivFin _ a).val : ℝ)

variable (p : Cfg g n) (w : ℝ)

def footprint (x : ℝ) : Block :=
  ⟨x, p.δ, w * p.y0⟩

def left (X : ℝ) (k : Search.Win g n) : ℝ :=
  X + p.δ * (offset g n k - 1)

def window (X : ℝ) (k : Search.Win g n) : Block :=
  footprint p w (left p X k)

/-- Band for an onward test. -/
def inner (X : ℝ) : Block :=
  ⟨X - p.δ, 2 * p.δ, 1 / N n⟩

def slope (V : Ax g → ℝ) (i : Fin g) : ℝ := (V i.succ)⁻¹

variable [CompleteLattice L]

/-- The spike, with arbitrary center/site list. -/
def spike (X : ℝ) (s : Fin g → S) (k : Search.Win g n) : Score L :=
  b.P.simplex (window p w X k) s (slope p.v)

/-- Spike family at the initial locations. -/
def root (l : Labels g n) (k : Search.Win g n) : Score L :=
  b.spike p w (base g n (l 0)) (b.sites l) k

/-- Spike family after band replacement to the location `X`. -/
def moved (X : ℝ) (l : Labels g n) (k : Search.Win g n) : Score L :=
  b.spike p w X (b.sites l) k

/-- Onward test on the smaller box, still with fixed apertures and
with arbitrary (not necessarily marked) sites. -/
def onward (V : Ax g → ℝ) (X : ℝ) (s : Fin g → S) : Score L :=
  b.P.simplex (inner p X) s (slope V)

/-- Auxiliary test window for pitch. -/
def blanket (n : ℕ) (w x : ℝ) : Block :=
  ⟨x, 1 / N n, w * (N n - 1 : ℝ)⟩

end Bench
end OAI.NumberTheory.Langlands.ArithmeticIntersections
