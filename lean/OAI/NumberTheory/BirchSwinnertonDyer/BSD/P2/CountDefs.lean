module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology
open scoped ENNReal

namespace BSD.P2

/-- A choice of ultrafilter for the factorial scale. -/
structure Factorial where
  u : Ultrafilter ℕ
  toFilter_le : u.toFilter ≤ atTop

namespace Count

structure Scale where
  u : Ultrafilter ℕ
  /-- Arithmetic scale. -/
  k : ℕ → ℕ
  /-- Normalization divisor for logarithmic counts. -/
  s : ℕ → ℝ
  k_pos (n : ℕ) : 0 < k n
  s_pos (n : ℕ) : 0 < s n
  k_top : Tendsto k u atTop
  s_top : Tendsto s u atTop
  slow : Tendsto (fun n => Real.log (s n) / k n) u (𝓝 0)

abbrev Scale.f (σ : Scale) : Filter ℕ := σ.u.toFilter

/-- Internal finite index set (allowing empty components). Used both for indexing
lists and as coordinate count. -/
structure Index where
  val : ℕ → Type
  [fintype (n : ℕ) : Fintype (val n)]

attribute [instance] Index.fintype

instance : CoeFun Index (fun _ => ℕ → Type) := ⟨Index.val⟩

def Index.card (I : Index) (n : ℕ) : ℕ := Fintype.card (I n)

section

variable (σ : Scale)

/-- Extended rate of a sequence of cardinalities. (Zero for the empty set.) -/
def rate (c : ℕ → ℕ) : ℝ≥0∞ :=
  limUnder σ.f fun n => ENNReal.ofReal (Real.log (c n) / σ.s n)


/-- Rate of the range of a family of lists. Only used when the range is finite. -/
def cost {A B : ℕ → Type} (x : ∀ n, A n → B n) : ℝ≥0∞ :=
  rate σ (fun n => (Set.range (x n)).ncard)

def Index.volume (I : Index) : ℝ :=
  limUnder σ.f (fun n => (σ.k n : ℝ) * I.card n / σ.s n)

/-- `I` is an admissible index of coordinates at this scale. -/
def Index.Fits (I : Index) : Prop :=
  Tendsto (fun n => (σ.k n : ℝ) * I.card n / σ.s n) σ.f (𝓝 (I.volume σ))

end

end BSD.P2.Count

end OAI.NumberTheory.BirchSwinnertonDyer
