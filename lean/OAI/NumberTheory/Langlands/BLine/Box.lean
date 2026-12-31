module

public import OAI.NumberTheory.Langlands.BLine.Line

/-! # Boxes: strict closed disks minus finitely many strict open disks -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BLine

/-- Data specifying a strict disk. -/
structure Disk (K : Type*) [NontriviallyNormedField K] where
  c : K
  r : ℝ
  pos : 0 < r
  strict : ∃ z : K, ‖z‖ = r

variable {K : Type*} [NontriviallyNormedField K]

/-- Vertex of the disk. -/
def Disk.g [IsUltrametricDist K] (d : Disk K) : BLine K :=
  gauss d.c d.r

def Disk.closed (d : Disk K) : Set (BLine K) := {x | x d.c ≤ d.r}
def Disk.opened (d : Disk K) : Set (BLine K) := {x | x d.c < d.r}

structure Box (K : Type*) [NontriviallyNormedField K] where
  outer : Disk K
  holes : Finset (Disk K)
  inside : ∀ d ∈ holes, dist d.c outer.c ≤ outer.r ∧ d.r ≤ outer.r
  sep : ∀ d ∈ holes, ∀ e ∈ holes, d ≠ e → d.r ≤ dist d.c e.c

def Disk.box (d : Disk K) : Box K :=
  ⟨d, ∅, by simp, by simp⟩

def Box.set (b : Box K) : Set (BLine K) :=
  {x | x b.outer.c ≤ b.outer.r ∧ ∀ d ∈ b.holes, d.r ≤ x d.c}

open Classical in
def Box.bd [IsUltrametricDist K] (b : Box K) : Finset (BLine K) :=
  insert b.outer.g (b.holes.image Disk.g)

end OAI.NumberTheory.Langlands.BLine
