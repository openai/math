module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Gauge
public import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Leak
import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Diagonal
import Mathlib.Basic.ENNReal.BigOperators

/-!
# Leaks vanish in transfer if weighted error goes to zero
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Grid

open Function Filter Studio
open Topology
open scoped ENNReal


section

variable {E : Point} {V : Type} [AddCommGroup V] [Module E.R V] {I : Type}

theorem leak_pi [Fintype I] (a b : I → Submodule E.R V) :
    leak (Submodule.pi Set.univ a) (Submodule.pi Set.univ b) ≤
      ∑ i, leak (a i) (b i) := by
  let f := LinearMap.piMap fun i ↦ (b i).mkQ
  have hf : f.ker ≤ Submodule.pi Set.univ b := by
    intro x hx i _
    exact (Submodule.Quotient.mk_eq_zero _).mp (congrFun (LinearMap.mem_ker.mp hx) i)
  have h : (Submodule.pi Set.univ a).map f ≤
      Submodule.pi Set.univ (fun i ↦ (a i).map (b i).mkQ) := by
    rintro _ ⟨x, hx, rfl⟩ i _
    exact ⟨_, hx i trivial, rfl⟩
  refine (leak_mono le_rfl hf).trans ?_
  simpa only [leak, E.length_piSubmodule, E.length_map_mkQ, E.length_map]
    using E.length_mono h

theorem Near.pi [Finite I] {a b : I → Submodule E.R V} {v : I → ℝ}
    (h : ∀ i, Near (a i) (b i) (v i)) :
    Near (Submodule.pi Set.univ a) (Submodule.pi Set.univ b) (∑ᶠ i, v i) := by
  let := Fintype.ofFinite I
  rw [finsum_eq_sum_of_fintype]
  have h0 : ∀ i ∈ Finset.univ, 0 ≤ v i := fun i _ ↦ (h i).nonneg
  refine ⟨Finset.sum_nonneg h0, (leak_pi ..).trans ?_, (leak_pi ..).trans ?_⟩
  · rw [ENNReal.ofReal_sum_of_nonneg h0]
    exact Finset.sum_le_sum fun i _ ↦ (h i).lr
  · rw [ENNReal.ofReal_sum_of_nonneg h0]
    exact Finset.sum_le_sum fun i _ ↦ (h i).rl

end

namespace World

variable {P S : Type} [AddCommGroup P] [AddCommGroup S]

def Tiny (X : World P S) (n : ℕ) (v : ℝ) : Prop :=
  X.weight n * ENNReal.ofReal v ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1))

theorem tiny_throttle (X : World P S) {n} (h : X.weight n ≠ ⊤) (w : ℝ) :
    ∃ δ > (0 : ℝ), ∀ ε, 0 ≤ ε → ε ≤ δ → X.Tiny n (w * ε) := by
  let c := (X.weight n).toReal * w
  have hp : 0 < max c 1 := zero_lt_one.trans_le (le_max_right ..)
  refine ⟨1 / ((n : ℝ) + 1) / max c 1, div_pos (by positivity) hp,
    fun ε h0 hε ↦ ?_⟩
  rw [Tiny]
  rw [← ENNReal.ofReal_toReal h, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← mul_assoc]
  exact ENNReal.ofReal_le_ofReal <| (mul_le_mul_of_nonneg_right (le_max_left c 1) h0).trans
    ((le_div_iff₀' hp).mp hε)

variable {X : World P S}
variable {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module (X.E n).R (V n)]
variable {a b : ∀ n, Submodule (X.E n).R (V n)}

private theorem tiny_le
    (h : ∀ᶠ n in Scale.uf.f, ∃ v, Near (a n) (b n) v ∧ X.Tiny n v) :
    X.T.submodule a ≤ X.T.submodule b := by
  apply X.T.submodule_le_iff.mpr
  have ht : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) Scale.uf.f (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Scale.uf_le
  have ht' := ENNReal.tendsto_ofReal ht
  rw [ENNReal.ofReal_zero] at ht'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht'
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  refine h.mono ?_
  rintro n ⟨v, hv, h⟩
  exact (mul_le_mul_of_nonneg_left hv.lr zero_le).trans h

theorem tiny_eq
    (h : ∀ᶠ n in Scale.uf.f, ∃ v, Near (a n) (b n) v ∧ X.Tiny n v) :
    X.T.submodule a = X.T.submodule b := by
  refine le_antisymm (tiny_le h) (tiny_le (h.mono ?_))
  rintro n ⟨v, hv, h⟩
  exact ⟨v, hv.symm, h⟩

end World

end OAI.NumberTheory.Langlands.BlochKato.TP.Grid
