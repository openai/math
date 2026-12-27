module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Control
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Geometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relay.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Tag


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope

open P3.Stars P3.Paired

/-- Centers on [n]. -/
abbrev Center (n : ℤ) : Type := ↥(Relay.initial n)

/-- Distinguished center in lane 1. -/
def first : Center 1 := ⟨0,by simp⟩

instance : Unique (Center 1) where
  default := first
  uniq i := Subtype.ext (by
    change i.val = 0
    have := Relay.mem_initial.mp i.2
    omega)

instance : IsEmpty (Center 0) :=
  ⟨fun i => by have := Relay.mem_initial.mp i.2; omega⟩


lemma Center.isEmpty (n : ℤ) (h : n ≤ 0) : IsEmpty (Center n) :=
  ⟨fun i => by have := Relay.mem_initial.mp i.2; omega⟩

lemma Center.card (n : ℤ) : Fintype.card (Center n) = n.toNat := by
  simp [Center]

/-- Endpoint test at this center of the standard face. -/
abbrev Config.cell (P : Config) (k : ℕ) (n : ℤ) : Center n → Test P :=
  P.endpoint k (Relay.initial n)

/-- Endpoint-expression matrix. -/
abbrev Grid (P : Config) (k : ℕ) (n : ℤ) (l : ℕ) (m : ℤ) :=
  ∀ i j, Expr (Step P) (P.cell k n i) (P.cell l m j)

/-- Programmatic output of the fixed-window recurrence. -/
structure Script (P : Config) where
  /-- Blocks of perturbation at source lane n. -/
  delta (t : Tag) (n : ℤ) : Grid P 0 n 0 (t.dst n)
  /-- Projection to old in degree n. -/
  readOld (n : ℤ) : Grid P 1 n 0 (n-1)
  /-- Projection to new in degree n. -/
  readNew (n : ℤ) : Grid P 1 n 0 n
  /-- Delayed evaluation at tier k from old in degree n. -/
  spotOld (k : ℕ) (n : ℤ) : Grid P 0 (n-1) k n
  /-- Delayed evaluation at tier k from new in degree n. -/
  spotNew (k : ℕ) (n : ℤ) : Grid P 0 n k n

variable {P : Config}


def Grid.Fine (S : Set Window) (c : ℕ) (n : ℤ) (b : ℕ) (lo hi : ℝ)
    {k d l m} (f : Grid P k d l m) : Prop :=
  ∀ i j, GoodExpr S ((n.toNat+2)^c) (n.toNat+2) b lo hi (f i j)

namespace Script
variable (s : Script P)

/-- Quantitative quality at fixed tier. -/
structure FineAt (k : ℕ) (S : Set Window) (c : ℕ) : Prop where
  delta (t) (n : ℤ) :
    Grid.Fine S c n 1 (P.lo-0.1) (6*P.T+0.1) (s.delta t n)
  readOld (n : ℤ) :
    Grid.Fine S c n 1 (-0.1) (3*P.T+0.1) (s.readOld n)
  readNew (n : ℤ) :
    Grid.Fine S c n 1 (-0.1) (3*P.T+0.1) (s.readNew n)
  spotOld (n : ℤ) :
    Grid.Fine S c n (k+2) 9 (((k:ℝ)+2)*(6*P.T+0.1)) (s.spotOld k n)
  spotNew (n : ℤ) :
    Grid.Fine S c n (k+2) 9 (((k:ℝ)+2)*(6*P.T+0.1)) (s.spotNew k n)

/-- For each tier, only a fixed finite list of windows, polynomial
bounds on word lengths and log-counts, rectangular cuts,
uniform delay bounds. -/
def Quality : Prop :=
  ∀ k, ∃ S c, Set.Finite S ∧ s.FineAt k S c

end Script


/-! ## The active projector

It is the whole residual projector followed by the chamber/horizon cut.
-/

def Config.zone (P : Config) (I : Finset ℕ) (i : ℕ) : Set (ℕ → ℝ) :=
  Relay.chamber I i ∩ Relay.spanCut I P.T

lemma Config.sector_zone (P : Config) (I : Finset ℕ) (i : ℕ) :
    IsSector I (P.zone I i) :=
  (Relay.sector_chamber I i).inter (Relay.sector_spanCut _ _)

open CategoryTheory

variable {C : Type*} [Category* C]

namespace Sys
variable (X : Sys P C)

/-- Extended leaf removal (shrink to F then remove). -/
def rm {a b : Test P} {j} (h : a.Rem b j) : X.obj b ⟶ X.obj a :=
  X.arr h.shrink.le ≫ X.direct h.direct

/-- Lane coordinates at a given tier. -/
abbrev cell (k : ℕ) (n : ℤ) (i : Center n) : C :=
  X.obj (P.cell k n i)

/-- Projection to chamber and horizon. -/
def zone (k : ℕ) (n : ℤ) (i : Center n) :
    X.cell k n i ⟶ X.cell k n i :=
  X.cut (P.cell k n i) (P.zone (Relay.initial n) i)

variable [Preadditive C]

open Classical in
/-- One factor of whole residual. -/
def factor (k : ℕ) (n : ℤ) (i : Center n) (j : ℕ) :
    X.cell k n i ⟶ X.cell k n i :=
  if hj : (P.cell k n i).Leaf j then
    let h := Test.erase_rem hj (P.F_window k)
    𝟙 _ - X.rm h ≫ X.arr h.le
  else 𝟙 _


@[simp] def factors (k : ℕ) (n : ℤ) (i : Center n) :
    ℕ → (X.cell k n i ⟶ X.cell k n i)
  | 0 => 𝟙 _
  | j+1 => factors k n i j ≫ X.factor k n i j

/-- Whole (smooth-window) residual projector. -/
def residual (k : ℕ) (n : ℤ) (i : Center n) : X.cell k n i ⟶ X.cell k n i :=
  X.factors k n i n.toNat

/-- Active projector. -/
def active (k : ℕ) (n : ℤ) (i : Center n) : X.cell k n i ⟶ X.cell k n i :=
  X.residual k n i ≫ X.zone k n i

end Sys

/-! ## Support of a script -/

def Sys.run {k l n m} (X : Sys P C) [Preadditive C]
    (f : Grid P k n l m) (i j) : X.cell k n i ⟶ X.cell l m j :=
  X.eval (f i j)

structure Script.Supports [Preadditive C] (s : Script P) (X : Sys P C) : Prop where
  pre_delta (t) (n) (i) (j) :
    X.active 0 _ i ≫ X.run (s.delta t n) i j = X.run (s.delta t n) i j
  delta_post (t) (n) (i) (j) :
    X.run (s.delta t n) i j ≫ X.active 0 _ j = X.run (s.delta t n) i j
  pre_readOld (n) (i) (j) :
    X.zone 1 _ i ≫ X.run (s.readOld n) i j = X.run (s.readOld n) i j
  readOld_post (n) (i) (j) :
    X.run (s.readOld n) i j ≫ X.active 0 _ j = X.run (s.readOld n) i j
  pre_readNew (n) (i) (j) :
    X.zone 1 _ i ≫ X.run (s.readNew n) i j = X.run (s.readNew n) i j
  readNew_post (n) (i) (j) :
    X.run (s.readNew n) i j ≫ X.active 0 _ j = X.run (s.readNew n) i j
  pre_spotOld (k) (n) (i) (j) :
    X.active 0 _ i ≫ X.run (s.spotOld k n) i j = X.run (s.spotOld k n) i j
  spotOld_post (k) (n) (i) (j) :
    X.run (s.spotOld k n) i j ≫ X.zone k _ j = X.run (s.spotOld k n) i j
  pre_spotNew (k) (n) (i) (j) :
    X.active 0 _ i ≫ X.run (s.spotNew k n) i j = X.run (s.spotNew k n) i j
  spotNew_post (k) (n) (i) (j) :
    X.run (s.spotNew k n) i j ≫ X.zone k _ j = X.run (s.spotNew k n) i j
namespace Script.Supports
attribute [reassoc] pre_delta delta_post pre_readOld readOld_post pre_readNew readNew_post
  pre_spotOld spotOld_post pre_spotNew spotNew_post
end Script.Supports

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope
