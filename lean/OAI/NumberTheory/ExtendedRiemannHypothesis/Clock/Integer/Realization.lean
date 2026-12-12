module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.API
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Integer.Run
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Fan.Splitting
import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Integer.Estimates
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Width
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Birth.Can

/-!
# Realizing a clock job

See the ERH manuscript, “Integral realization and estimates”. We construct only the
Correction output, as an integral signal `r`. See `Clock.realization`. The construction is
given in terms of the `Expr` syntax and independent of the specific formula synthesis method.

Initially we split the anchor into its cells, producing an integral vector. We run the
formula on that vector, using one split for each letter occurrence: each `block` operation
reads one whole vector component, multiplies by the letter, splits, and extracts one
component of the resulting vector. This agrees with the manuscript's prescription for
applying a letter after single-cell selection. Finally we sum over end cells.

Apart from controlling widths with a charge invariant, we must budget birth errors. We
use `Birth.Can`, so that composition adds errors; all postconditions persist at later
stages. The total error allowance for the formula depends just on the number of leaves.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

open Birth NumberField Real

namespace Realization

variable {C R : Type} [Fintype C] [CommRing R]

/-- Core operation: split an integral signal of controlled log-width. -/
def CanSplit (p : Params) (hold : (S : State) → C → (S.E → R) → Prop) : Prop :=
  ∀ (S : State) (x : S.E → R) {h : ℝ}, 0 ≤ h → h ≤ Q p → (∀ i, WidthLE (x i) h) →
    Can S (1 / Q p) fun T f (xs : T.E → C → R) =>
      (∀ i c, WidthLE (xs i c) (h + overhead p)) ∧
      IsSplit (hold T) (x ∘ f) (Function.swap xs)

variable [DecidableEq C] {p : Params} {η : ℝ} {hold : (S : State) → C → (S.E → R) → Prop}

/-- Run an expression. The log-width invariant: we are granted enough allowance for
the input and the entire charge; this sum bounds the log-width of the output. -/
theorem canRun (hsplit : CanSplit p hold) (hη : 0 ≤ η)
    (e : Expr C (Letter p.B))
    {h : ℝ} (hh : 0 ≤ h) (hbudget : h + charge p η e ≤ Q p)
    (S : State) (letters : Letter p.B → S.E → R) (x : S.E → C → R)
    (hl : ∀ l i, WidthLE (letters l i) ((p.B : ℝ) ^ 3 + l.cost * η))
    (hx : ∀ i c, WidthLE (x i c) h) :
    Can S (e.leaves * (1 / Q p)) fun T f (y : T.E → C → R) =>
      (∀ i c, WidthLE (y i c) (h + charge p η e)) ∧
      Run (hold T) (fun l => letters l ∘ f) e (Function.swap (x ∘ f)) (Function.swap y) := by
  induction e generalizing h S with
  | diag z keep =>
    refine Can.pure (fun i c => (if keep c then z else 0) • x i c) (by simp [Expr.leaves]) ?_
    intro T f
    refine ⟨fun i c => ?_, .diag ..⟩
    rw [Function.comp_apply, zsmul_eq_mul, add_comm]
    exact (WidthLE.intCast (charge_diag p η z keep c)).mul (hx _ _)
  | block dst src l =>
    -- Spend the letter cost, then score_approx the overhead to split.
    rw [charge_block, ← add_assoc] at hbudget ⊢
    have hp := hsplit S (letters l * fun i => x i src) (by positivity)
      (le_trans (le_add_of_nonneg_right (overhead_nonneg p)) hbudget)
      (fun i => by rw [add_comm]; exact (hl _ _).mul (hx _ _))
    rw [Expr.leaves, Nat.cast_one, one_mul]
    refine hp.map (fun _ v => Pi.single dst (v dst)) ?_
    rintro T f v ⟨hv, hs⟩
    refine ⟨fun i c => ?_, ?_⟩
    · simp only [Pi.single_apply]
      split
      · exact hv _ _
      · exact .zero
    · have heq :
          Function.swap (fun i => (Pi.single dst (v i dst) : C → R)) =
            Pi.single dst (Function.swap v dst) := by
        ext c i
        by_cases hc : c = dst <;> simp [hc, Function.swap]
      rw [heq]
      exact .block hs
  | add a b ia ib =>
    -- Evaluate the two branches, each fitting by charge_add.
    have hab := charge_add p hη h a b
    have ha := exp_le_exp.mp ((le_add_of_nonneg_right (exp_pos _).le).trans hab)
    have hb := exp_le_exp.mp ((le_add_of_nonneg_left (exp_pos _).le).trans hab)
    rw [Expr.leaves, Nat.cast_add, add_mul]
    have hp := (ia hh (ha.trans hbudget) S letters x hl hx).prod
      (ib hh (hb.trans hbudget) S letters x hl hx)
    refine hp.map (fun _ z => z.1 + z.2) ?_
    rintro T f z ⟨⟨hu, hurun⟩, ⟨hv, hvrun⟩⟩
    exact ⟨fun i c => (hu i c).add_of_le (hv i c) hab, hurun.add hvrun⟩
  | mul a b ia ib =>
    -- Run b, then run a on its already-computed vector output.
    rw [charge_mul, add_comm (charge p η a), ← add_assoc] at hbudget ⊢
    have hb := (le_add_of_nonneg_right (charge_nonneg p hη a)).trans hbudget
    rw [Expr.leaves, Nat.cast_add, add_mul, add_comm (_ * (1 / Q p))]
    refine (ib hh hb S letters x hl hx).bind _ le_rfl ?_
    intro T f y hy
    refine (ia (add_nonneg hh (charge_nonneg p hη b)) hbudget T (fun l => letters l ∘ f) y
      (fun _ _ => hl _ _) (hy T (.id T)).1).weaken ?_
    rintro U g z ⟨hz, hzrun⟩
    exact ⟨hz, hzrun.mul (hy U g).2⟩

end Realization

open Realization
open Fan (Bin)

/-- Realize a correction formula on the integral letters.

* A wall cell is picked for each bin of the fan, tall off its open sector.
* At birth error at most `p.tol`, we can obtain an integral `r` and a full trace,
  with split outputs held in the corresponding walls.
* Here `η` accounts for the log-width of `γ` in a low letter `γ b + A`.
  At most `d - m` such charges accumulate, fewer than the full scaled degree `d`. -/
public theorem realization (hsplit : Fan.SplittingThm) (K : Type) [Field K] [NumberField K] :
    ∃ B₀ : ℕ, ∀ p : Params, B₀ ≤ p.B →
      ∀ {n} (fan : Fan n)
      (_ : (Fintype.card (Bin n) : ℝ) ≤ exp ((p.B : ℝ) ^ 4))
      {t : Bin n → ℝ} {e} (_ : IsCorrection p t e)
      (ends : Finset (Bin n)) {η : ℝ} (_ : 0 ≤ η) (_ : η ≤ (p.B : ℝ) ^ 402)
      (S : State) (letters : Letter p.B → S.E → 𝓞 K) (y : S.E → 𝓞 K),
      (∀ l i, WidthLE (letters l i) ((p.B : ℝ) ^ 3 + l.cost * η)) →
      (∀ i, WidthLE (y i) p.B) →
      ∃ wall : Bin n → Cell, (∀ c P, P ∉ fan.inside c → p.Z * ‖P‖ ≤ (wall c).support P) ∧
      Can S p.tol fun T f (r : T.E → 𝓞 K) =>
        (∀ i, WidthLE (r i) (((p.d : ℝ) - p.m) * η + p.m * (p.B : ℝ) ^ 200)) ∧
        Trace (fun c => T.center.HoldsOn (wall c)) (fun l => letters l ∘ f) (y ∘ f) e ends r := by
  obtain ⟨C, hC⟩ := hsplit K
  obtain ⟨B₀, hB₀⟩ := exists_nat_ge C
  refine ⟨B₀, ?_⟩
  intro p hp n fan hcard t e he ends η hη hη' S letters y hl hy
  -- Fix walls and specialize the fan lemma to split from the origin.
  have hCQ := (hB₀.trans (Nat.cast_le.mpr hp)).trans (base_le_Q p)
  have hn : n ≤ Fintype.card (Bin n) := by simp
  obtain ⟨wall, hwall, hw⟩ := (hC _ hCQ).split fan
    ((Nat.cast_le.mpr hn).trans (hcard.trans (cells_le_Q p)))
  refine ⟨wall, fun c P h => ?_, ?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_right (walls_le_Q p) (norm_nonneg _)) (hwall c P h)
  have canSplit : CanSplit (R := 𝓞 K) p (fun T c => T.center.HoldsOn (wall c)) := by
    intro T z h hlo hhi hz
    have hcan := hw T ⊥ z hlo hhi hz (by
      rintro _ rfl
      exact T.view.holds_zero _)
    simp only [bot_sup_eq] at hcan
    refine hcan.weaken ?_
    rintro U g v ⟨hs, hv, hvw⟩
    exact ⟨hvw, ⟨by funext i; rw [Finset.sum_apply]; exact hs i, hv⟩⟩
  -- Split anchor, run, sum end cells.
  refine (canSplit S y (Nat.cast_nonneg _) (base_le_Q p) hy).bind _ (birth p he.leaves) ?_
  intro T f x hx
  have hwidth := width_with_charge p hη he
  have hbudget := le_trans (le_add_of_nonneg_right (by positivity))
    (hwidth.trans (width_le_Q p hη hη'))
  have hrun := canRun canSplit hη e
    (add_nonneg (Nat.cast_nonneg _) (overhead_nonneg p)) hbudget T (fun l => letters l ∘ f) x
    (fun _ _ => hl _ _) (hx T (.id T)).1
  refine hrun.map (fun _ z => ∑ c ∈ ends, z c) ?_
  rintro U g z ⟨hz, hzrun⟩
  refine ⟨fun i => ?_, _, _, (hx U g).2, hzrun, by funext i; rw [Finset.sum_apply]⟩
  have hends : ends.card ≤ exp ((p.B : ℝ) ^ 4) :=
    (Nat.cast_le.mpr (Finset.card_le_univ ends)).trans hcard
  exact (WidthLE.sum_of_card (fun c _ => hz i c) hends).mono hwidth

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
