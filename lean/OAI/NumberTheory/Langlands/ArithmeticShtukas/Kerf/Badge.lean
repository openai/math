module

public import OAI.NumberTheory.Langlands.Reservoir.River
public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Thread.Renderer
public import OAI.NumberTheory.Langlands.Wires.Lattice

/-!
# Image-test badge

Numerical form of exactly the JP conclusion needed for the
positive-lease variant of the Last narrowing step. No closure
or station definitions needed here. `read` is the image
reading at floor b of the arrow Sk(n) ≫ Sk(f) ≫ β.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf

open LatticeModifications Reservoir Filter Topology

abbrev Win := {v : ℝ // 0 < v}

def small : Filter Win := comap Subtype.val (𝓝 0)

def floors : Set ℝ := Set.Icc (-0.29) (-0.27)

open Bench Thread

variable {I : Type} (R : River I) (U : UFrame I)

abbrev Lot := ∀ i, (R.bench i).S.Region

structure Badge (r : Lot R) (P B : R.thread U) where
  target : ℝ
  read (n : Arr P P) (hn : Supported r n)
    (f : Arr P B) (hf : Supported r f) (b : ℝ) : ℝ

def Stamp {P : R.thread U} (n : Arr P P) (d : ℝ) : Prop :=
  ∀ᶠ i in U.f, (R.P i).W.Period (n i) d

variable {R U} {r : Lot R} {P B : R.thread U}

def Badge.Clean (z : Badge R U r P B) (w α δ : ℝ) : Prop :=
  ∀ n hn f hf, Stamp R U n ((1 - α) * w) →
    ∃ b ∈ floors, -(α * δ) ≤ z.read n hn f hf b

structure Washed (z : Win → Badge R U r P B) : Prop where
  quiet : Tendsto (fun w => (z w).target) small (𝓝 0)
  clean (δ : ℝ) : 0 < δ → ∃ α ∈ Set.Ioc 0 1, ∀ᶠ w in small, (z w).Clean w α δ

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf
