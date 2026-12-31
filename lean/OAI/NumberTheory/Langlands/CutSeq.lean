module

public import OAI.NumberTheory.Langlands.GradingDefs
public import OAI.NumberTheory.Langlands.Shares
public import OAI.Combinatorics.Langlands.RankUltra

/-!
# Arrays in limiting windows

Wrappers to streamline use of the ultralimit lattice, including weighted repetitions.
`CutSeq` will often be the lattice at one (varying) width.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Filter

universe u

variable {I : Type*}

/-- A finite weighted list at each index, of asymptotic mass one. -/
structure Batch (U : UFrame I) where
  shares : I → Shares.{u}
  tendsto_total : Tendsto (fun i => (shares i).total) U.f (nhds 1)

/-- A complete lattice at each index, of bounded total rank. -/
structure CutSeq (U : UFrame I) where
  box : I → CutBox.{u}
  bound : ∃ C, ∀ᶠ i in U.f, rk (⊤ : box i) ≤ C

variable {U : UFrame I}

/-- A selection from the list at each index. -/
abbrev Batch.Path (B : Batch U) := ∀ i, B.shares i

/-- Equally weighted batches. -/
@[reducible]
def Batch.uniform (U : UFrame I) (n : I → ℕ+) : Batch U where
  shares i := Shares.uniform (n i)
  tendsto_total := by simp

namespace CutSeq

open Combinatorics.Langlands

variable (X : CutSeq U)

/-- Lattice at an index. -/
abbrev L (i : I) := (X.box i).carrier

theorem rankBound : RankUltraBound U X.L 1 :=
  RankUltraBound.of_top (by simp) <| by simpa using X.bound

/-- Limiting lattice. -/
def lat :=
  letI := X.rankBound
  RankUltra U X.L 1

instance : CompleteLattice X.lat :=
  letI := X.rankBound
  inferInstanceAs (CompleteLattice (RankUltra U X.L 1))

instance : Ranked X.lat :=
  letI := X.rankBound
  inferInstanceAs (Ranked (RankUltra U X.L 1))

instance : CutOK X.lat :=
  letI := X.rankBound
  inferInstanceAs (CutOK (RankUltra U X.L 1))

/-- Sequence limit map. -/
def lim : RankLimit U X.L 1 X.lat :=
  letI := X.rankBound
  RankUltra.lim U X.L 1

theorem lim_surjective : Function.Surjective X.lim :=
  letI := X.rankBound
  RankUltra.lim_surjective U X.L 1

/-- At each index take one weighted copy per slot. -/
@[reducible]
def power (B : Batch U) : CutSeq U where
  box i := ⟨(B.shares i).Power (X.L i)⟩
  bound := by
    obtain ⟨C, hC⟩ := X.bound
    refine ⟨2 * C, ?_⟩
    filter_upwards [hC, B.tendsto_total.eventually (ge_mem_nhds one_lt_two)] with i hi ht
    change rk (⊤ : (B.shares i).Power (X.L i)) ≤ _
    rw [Shares.rk_power]
    change (B.shares i).avg (fun _ => rk (⊤ : X.L i)) ≤ _
    rw [Shares.avg_const]
    exact mul_le_mul ht hi (rk_nonneg _) zero_le_two

end CutSeq

end OAI.NumberTheory.Langlands
