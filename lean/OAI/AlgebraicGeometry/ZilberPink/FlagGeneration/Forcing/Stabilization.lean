module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Forcing.Euler
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.InheritingTransversality

/-!
# Stabilization of iterated Euler operators
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration

open Matrix
open scoped PowerSeries LaurentSeries Kronecker
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems.FormalFlags

universe u

namespace FlagCategory

variable {K : Type} [Field K] [CharZero K] (C : FlagCategory K)
  {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]

variable {C} (rich : C.Rich) (B : Coords K) [Fintype B.ι] {m : ℤ}

include rich in
private def step (q : ℚ) (T : C.FilteredOperator m) : C.FilteredOperator m where
  op X := T.op X - q • euler B X.conn (T.op X)
  natural := by
    intro I J _ _ _ _ X Y f hf v
    simp only [euler_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply,
      LinearMap.comp_apply, mulVec_sub, mulVec_smul, mulVec_sum]
    rw [T.natural hf]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Coords.dirA, hf.2.covA_mulVec]
    exact (T.drop rich (key B i)).natural hf _
  loss := by
    intro I _ _ X F h i v hv
    rw [LinearMap.sub_apply, LinearMap.smul_apply, euler_apply, LinearMap.sum_apply]
    apply Submodule.sub_mem _ (T.loss h i v hv)
    apply (F.integral (i-m) |>.restrictScalars ℚ).smul_mem q
    change _ ∈ F.integral (i-m)
    apply Submodule.sum_mem
    intro j _
    rw [LinearMap.comp_apply, show i-m = i-1 - (m-1) by omega]
    exact (T.drop rich (key B j)).loss h _ _ ((h.2 _).integral i v hv)

include rich in
lemma exists_pruned (T : C.FilteredOperator m) (n : ℕ) : ∃ U : C.FilteredOperator m,
    ∀ {I : Type} [DecidableEq I] [Fintype I] (X : C.FlagObject I),
    U.op X = prune B X.conn (T.op X) n := by
  induction n with
  | zero => exact ⟨T, fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨U, hu⟩ := ih
    refine ⟨step rich B (n+1 : ℚ)⁻¹ U, fun X => ?_⟩
    rw [prune_succ, ← hu]
    rfl

include rich in
private lemma pruned_clears (T : C.FilteredOperator m) (X : C.FlagObject I) {b : ℤ} (hb : X.Frozen b)
    (n : ℕ) (hn : m ≤ b+n) :
    ∀ j, coordCommutator (key B j) (prune B X.conn (T.op X) n) = 0 := by
  induction n generalizing m with
  | zero =>
    intro j
    rw [prune_zero, hb m (by omega) T, map_zero]
  | succ n ih =>
    intro j
    rw [notch_prune, sub_eq_zero]
    exact prune_succ_of_cleared _ _ _ _ (ih (T.drop rich (key B j)) (by omega))

include rich in
lemma exists_linear_pruned (T : C.FilteredOperator m) : ∃ U : C.FilteredOperator m,
    (∀ {I : Type} [DecidableEq I] [Fintype I] (X : C.FlagObject I) (a : K⟦X⟧) v,
      U.op X (a • v) = a • U.op X v) ∧
    ∀ {I : Type} [DecidableEq I] [Fintype I] (X : C.FlagObject I),
      ∃ n, U.op X = prune B X.conn (T.op X) n := by
  let t {I : Type} [DecidableEq I] [Fintype I] (X : C.FlagObject I) := (m - X.exists_frozen.choose).toNat
  have ends {I : Type} [DecidableEq I] [Fintype I] (X : C.FlagObject I) (n : ℕ)
      (hn : t X ≤ n) :=
    pruned_clears rich B T X X.exists_frozen.choose_spec n (by unfold t at hn; omega)
  have eq {I : Type} [DecidableEq I] [Fintype I] (X : C.FlagObject I) (n : ℕ)
      (hn : t X ≤ n) :
      prune B X.conn (T.op X) (t X) = prune B X.conn (T.op X) n := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact ih.trans (prune_succ_of_cleared _ _ _ _ (ends X n hn)).symm
  let U : C.FilteredOperator m := {
    op := fun X => prune B X.conn (T.op X) (t X)
    natural := by
      intro _ _ _ _ _ _ X Y _ hf v
      obtain ⟨V, hV⟩ := exists_pruned rich B T (max (t X) (t Y))
      rw [eq Y _ (le_max_right (t X) _), eq X _ (le_max_left _ (t Y)), ← hV, ← hV]
      exact V.natural hf v
    loss := by
      intro _ _ _ X _ h
      obtain ⟨V, hV⟩ := exists_pruned rich B T (t X)
      rw [← hV]
      exact V.loss h }
  exact ⟨U, fun X a => notch_zero.mp
    (clears rich B X m U (ends X _ le_rfl) a), fun _ => ⟨_, rfl⟩⟩

end FlagCategory
end OAI.AlgebraicGeometry.ZilberPink.FlagGeneration
