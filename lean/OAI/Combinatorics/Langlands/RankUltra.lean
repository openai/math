module

public import OAI.NumberTheory.Langlands.RankLimit
import OAI.NumberTheory.Langlands.RankLimit.RankLimitComplete
public import OAI.Combinatorics.Langlands.RankFn
public import OAI.NumberTheory.Langlands.RankedLimit
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Canonical ultralimit of bounded ranked lattices

Use `RankUltra.lim`, a surjective `RankLimit`. Completeness in either
of two situations: completeness at all indices; or countably incomplete
ultrafilter.
-/

@[expose] public section

noncomputable section

namespace OAI.Combinatorics.Langlands

open NumberTheory.Langlands

open Filter

/-- Boundedness assumption for a ranked ultralimit. -/
class RankUltraBound {I : Type*} (U : UFrame I) (L : I → Type*) (c : I → ℝ)
    [∀ i, Lattice (L i)] [∀ i, BoundedOrder (L i)] [∀ i, Ranked (L i)] : Prop where
  nonneg : ∀ᶠ i in U.f, 0 ≤ c i
  below : ∃ a : ℝ, ∀ᶠ i in U.f, a ≤ c i * rk (⊥ : L i)
  above : ∃ b : ℝ, ∀ᶠ i in U.f, c i * rk (⊤ : L i) ≤ b

/-- In normalized complete lattices only upper boundedness is needed. -/
theorem RankUltraBound.of_top {I : Type*} {U : UFrame I} {L : I → Type*} {c : I → ℝ}
    [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)] [∀ i, CutOK (L i)]
    (nonneg : ∀ᶠ i in U.f, 0 ≤ c i)
    (above : ∃ b : ℝ, ∀ᶠ i in U.f, c i * rk (⊤ : L i) ≤ b) : RankUltraBound U L c :=
  ⟨nonneg, ⟨0, Eventually.of_forall fun _ => by simp⟩, above⟩

section
variable {I : Type*} (U : UFrame I) (L : I → Type*) (c : I → ℝ)
  [∀ i, Lattice (L i)] [∀ i, BoundedOrder (L i)] [∀ i, Ranked (L i)]
  [hb : RankUltraBound U L c]

theorem ultraFn_lim (x : ∀ i, L i) :
    Tendsto (fun i => c i * rk (x i)) U.f
      (nhds (limUnder U.f fun i => c i * rk (x i))) := by
  apply tendsto_nhds_limUnder
  obtain ⟨a, ha⟩ := hb.below
  obtain ⟨b, hb'⟩ := hb.above
  let V := U.ultra.map fun i => c i * rk (x i)
  have h : (V : Filter ℝ) ≤ 𝓟 (Set.Icc a b) := by
    refine le_principal_iff.mpr (show ∀ᶠ i in U.f, c i * rk (x i) ∈ Set.Icc a b from ?_)
    filter_upwards [ha, hb', hb.nonneg] with i hi hi' hc
    exact ⟨hi.trans (mul_le_mul_of_nonneg_left (rk_mono bot_le) hc),
      (mul_le_mul_of_nonneg_left (rk_mono le_top) hc).trans hi'⟩
  obtain ⟨l, -, hl⟩ := isCompact_Icc.ultrafilter_le_nhds V h
  exact ⟨l, hl⟩

/-- Valuation on all sequences by taking the ultralimit. -/
def ultraFn : RankFn (∀ i, L i) where
  toFun x := limUnder U.f fun i => c i * rk (x i)
  monotone' := by
    intro x y h
    refine le_of_tendsto_of_tendsto (ultraFn_lim U L c x) (ultraFn_lim U L c y) ?_
    filter_upwards [hb.nonneg] with i hi
    exact mul_le_mul_of_nonneg_left (rk_mono (h i)) hi
  modular' x y := by
    refine tendsto_nhds_unique
      ((ultraFn_lim U L c (x ⊔ y)).add (ultraFn_lim U L c (x ⊓ y))) ?_
    apply ((ultraFn_lim U L c x).add (ultraFn_lim U L c y)).congr
    intro i
    dsimp
    rw [← mul_add, ← mul_add, rk_sup_add_rk_inf]

/-- The bounded ranked ultralimit. -/
def RankUltra := (ultraFn U L c).Quot

namespace RankUltra

instance : Lattice (RankUltra U L c) := inferInstanceAs (Lattice (ultraFn U L c).Quot)
instance : BoundedOrder (RankUltra U L c) := inferInstanceAs (BoundedOrder (ultraFn U L c).Quot)
instance : Ranked (RankUltra U L c) := inferInstanceAs (Ranked (ultraFn U L c).Quot)

/-- Class of a sequence in the ultralimit. -/
def lim : RankLimit U L c (RankUltra U L c) where
  toFun := (ultraFn U L c).mk
  map_sup' := (ultraFn U L c).mk_sup
  map_inf' := (ultraFn U L c).mk_inf
  map_top' := (ultraFn U L c).mk_top
  map_bot' := (ultraFn U L c).mk_bot
  nonneg := hb.nonneg
  tendsto_rk' := ultraFn_lim U L c

theorem lim_surjective : Function.Surjective (lim U L c) := (ultraFn U L c).mk_surjective

instance [∀ i, RankCC (L i)] : RankCC (RankUltra U L c) :=
  (lim U L c).rankCC (lim_surjective U L c)

instance [U.CI] : RankCC (RankUltra U L c) :=
  (lim U L c).rankCC_of_ci (lim_surjective U L c)

instance [RankCC (RankUltra U L c)] : CompleteLattice (RankUltra U L c) :=
  Ranked.completeLattice _

end RankUltra

end

instance {I : Type*} (U : UFrame I) (L : I → Type*) (c : I → ℝ)
    [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)] [∀ i, CutOK (L i)]
    [RankUltraBound U L c] : CutOK (RankUltra U L c) where
  rk_bot := by
    have h := (RankUltra.lim U L c).tendsto_rk ⊥
    exact tendsto_nhds_unique h (tendsto_const_nhds.congr fun i => by
      change 0 = c i * rk (⊥ : L i)
      simp)

end OAI.Combinatorics.Langlands
