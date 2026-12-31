module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Engine
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly.Basic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.WorldReading
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Poly

/-!
# Compact reading arithmetic
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace World

open Assembly Filter Topology

variable {p : ℕ} [Fact p.Prime] {N L : Type} [Finite L] {D : Stage p N (.fixed L)}
variable {w : World D} {x : Book N} {Y Z : FixedRaw p L} {b d : ℝ}

/-- A compact reading. -/
structure Mark (w : World D) (x : Book N) (Y : FixedRaw p L) (b : ℝ) : Prop where
  compact : w.Compact Y
  read : w.Read x Y b

lemma Mark.mono (h : w.Mark x Y b) (hle : d ≤ b) : w.Mark x Y d :=
  ⟨h.compact,h.read.mono hle⟩

variable [Engine] [Nontrivial N]

lemma Mark.zero : w.Mark x 0 b := ⟨Data.compact_zero,read_zero⟩

lemma Mark.one : w.Mark x 1 0 := ⟨Data.compact_one,read_one⟩

lemma Mark.scalar (c : QpBar p) (hc : Grade c b) :
    w.Mark x (algebraMap _ _ c) b := by
  rw [Raw.algebraMap_eq D.rank]
  refine ⟨Data.compact_sc _, BaseLaw.read_sc (d := D.rawData) ?_⟩
  simpa [Grade]

lemma Mark.add (h : w.Mark x Y b) (k : w.Mark x Z b) : w.Mark x (Y+Z) b :=
  ⟨h.compact.add k.compact, Law.read_add h.compact k.compact h.read k.read⟩

lemma Mark.neg (h : w.Mark x Y b) : w.Mark x (-Y) b :=
  ⟨h.compact.neg,h.read.neg⟩

lemma Mark.mul (h : w.Mark x Y b) (k : w.Mark x Z d) : w.Mark x (Y*Z) (b+d) :=
  ⟨h.compact.mul k.compact,h.read.mul k.read⟩

lemma Mark.pow (h : w.Mark x Y b) (n : ℕ) : w.Mark x (Y^n) (n*b) :=
  ⟨h.compact.pow _,h.read.pow n⟩

omit [Nontrivial N] in
lemma Mark.root {n : ℕ} (h : w.Mark x (Y^n) (n*b)) (hy : w.Compact Y) (hn : 0 < n) :
    w.Mark x Y b :=
  ⟨hy,Read.of_pow (Live.isOpen (hy.live 0)) hn h.read⟩

lemma mark_prod {ι : Type*} {f : ι → FixedRaw p L} {b : ι → ℝ} (s : Finset ι)
    (h : ∀ i, w.Mark x (f i) (b i)) :
    w.Mark x (∏ i ∈ s, f i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using Mark.one
  | insert _ _ hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    exact (h _).mul ih

end World

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
