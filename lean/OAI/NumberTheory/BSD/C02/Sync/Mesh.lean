module
public import OAI.NumberTheory.RankCircuits.Mean
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C02.Sync

open RankCircuits Filter
open scoped Topology

/-- Levels with rapidly decreasing scales, a sample set at each level
and place, and a finitely additive mean for samples.

We use `Mesh` with finitely many places and `ν` the place weights. -/
structure Mesh {P : Type} (ν : P → ℝ) where
  pos (v : P) : 0 < ν v
  scale : ℕ → ℝ
  spos (n : ℕ) : 0 < scale n
  ratio : Tendsto (fun n => scale (n+1) / scale n) atTop (𝓝 0)
  sample : ℕ → P → Type 1
  mean : ∀ n v, Mean (sample n v)

namespace Mesh

variable {P : Type} {ν : P → ℝ} (M : Mesh ν)

instance (n v) : Nonempty (M.sample n v) := (M.mean n v).nonempty

/-- Indices `(level, place, sample)`. -/
abbrev Ω : Type 1 := Σ n v, M.sample n v

lemma tendsto_scale : Tendsto M.scale atTop (𝓝 0) := by
  have h : Summable M.scale :=
    summable_of_ratio_test_tendsto_lt_one zero_lt_one (.of_forall fun n => (M.spos n).ne')
      (M.ratio.congr fun _ => by simp only [fun k => Real.norm_of_nonneg (M.spos k).le])
  exact h.tendsto_atTop_zero

variable [Fintype P]

/-- Normalized expectation at level `n`. -/
def expect (n : ℕ) (B : M.Ω → ℝ) : ℝ :=
  (∑ v, ν v * (M.mean n v).avg (fun s => B ⟨n,v,s⟩)) / ∑ v, ν v

def Compare (B : M.Ω → ℝ) (c : ℝ) : Prop :=
  ∀ n v, (M.mean (n+1) v).avg (fun s =>
    max (B ⟨n+1,v,s⟩ - (M.expect n B + M.scale n * c / ∑ v, ν v)) 0) = 0

lemma expect_add (n : ℕ) (B C : M.Ω → ℝ) :
    M.expect n (fun i => B i + C i) = M.expect n B + M.expect n C := by
  simp only [expect, Mean.add, mul_add, Finset.sum_add_distrib, add_div]

variable [Nonempty P]

include M in
lemma mass_pos : 0 < ∑ v, ν v :=
  Finset.sum_pos (fun v _ => M.pos v) Finset.univ_nonempty

lemma expect_const (n : ℕ) (a : ℝ) : M.expect n (fun _ => a) = a := by
  simp only [expect, Mean.const, ← Finset.sum_mul]
  exact mul_div_cancel_left₀ a M.mass_pos.ne'

lemma compare_add_const_iff (B : M.Ω → ℝ) (a c : ℝ) :
    M.Compare (fun i => B i + a) c ↔ M.Compare B c := by
  have aux (x y z : ℝ) : x + a - (y + a + z) = x - (y+z) := by ring
  simp only [Compare, M.expect_add, M.expect_const, aux]

end Mesh

end OAI.NumberTheory.BSD.C02.Sync
