module

public import OAI.Combinatorics.Langlands.Orthant.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # Absolute convergence of recurrent orthant sums. -/

@[expose] public section
noncomputable section
namespace OAI.Combinatorics.Langlands.Orthant
open Filter

variable {ι : Type*} {f : (ι → ℤ) → ℂ}

theorem summable_of_diff (hl : Lower f) {i : ι} {a : ℂ} (ha : ‖a‖ < 1)
    (hd : Summable (diff i a f)) : Summable f := by
  -- Convolve with geometric series.
  let F (p : (ι → ℤ) × ℕ) := a ^ p.2 * diff i a f (p.1 - (p.2 + 1) • step i)
  have hF : Summable F := by
    have ha' := (summable_geometric_of_norm_lt_one (x := a) ha).norm
    have hd' := hd.norm
    have h := summable_mul_of_summable_norm (f := fun n : ℕ => a ^ n) (g := diff i a f) ha' hd'
    refine h.comp_injective (i := fun p : (ι → ℤ) × ℕ => (p.2, p.1 - (p.2 + 1) • step i)) ?_
    rintro ⟨x, n⟩ ⟨y, m⟩
    simp only [Prod.mk.injEq]
    rintro ⟨rfl, h⟩
    exact ⟨sub_left_inj.mp h, rfl⟩
  refine hF.prod.congr fun x =>
    tendsto_nhds_unique (hF.prod_factor x).hasSum.tendsto_sum_nat ?_
  have eqn (n : ℕ) : ∑ j ∈ Finset.range n, F (x, j) = f x - a ^ n * f (x - n • step i) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      dsimp only [F, diff]
      rw [pow_succ, succ_nsmul, ← sub_sub, sub_add_cancel]
      ring
  obtain ⟨L, hl⟩ := hl i
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (x i - L).toNat] with n hn
  rw [eqn, hl (x - n • step i) (by simp; omega), mul_zero, sub_zero]


theorem summable [Finite ι] (R : ι → Set ℂ) (hl : Lower f)
    (hr : ∀ i, Rec i (R i) f) (hn : ∀ i, ∀ a ∈ R i, ‖a‖ < 1) : Summable f :=
  induction R (fun g => Summable g)
    (fun _ h => summable_of_hasFiniteSupport h)
    (fun i a ha _ hl _ => summable_of_diff hl (hn i a ha)) hl hr

theorem summable_weight [Finite ι] (R : ι → Set ℂ) (hl : Lower f)
    (hr : ∀ i, Rec i (R i) f)
    (w : (ι → ℤ) → ℂ) (r : ι → ℂ) (hw : ∀ i x, w (x + step i) = r i * w x)
    (hn : ∀ i, ∀ a ∈ R i, ‖a * r i‖ < 1) : Summable fun x => f x * w x := by
  apply summable (fun _ => {a | ‖a‖ < 1}) _ _ (fun _ _ h => h)
  · intro i
    obtain ⟨N, h⟩ := hl i
    exact ⟨N, fun x hx => by dsimp; rw [h x hx, zero_mul]⟩
  · intro i
    have hw' : Rec i {r i} w := rec_of_step rfl (hw i)
    refine (hr i).mul hw' ?_
    rintro a ha _ rfl
    exact hn i a ha

theorem summable_Ici [Finite ι] (R : ι → Set ℂ) (hr : ∀ i, Rec i (R i) f)
    (hn : ∀ i, ∀ a ∈ R i, ‖a‖ < 1) (z : ι → ℤ) : Summable fun x : Set.Ici z => f x := by
  classical
  let g (x : ι → ℤ) : ℂ := if z ≤ x then 1 else 0
  have hg (i : ι) : Rec i {1} g := by
    refine rec_of_eventually (a := 1) rfl (z i) ?_
    intro x hx
    have : z ≤ x + step i ↔ z ≤ x := by
      simp only [Pi.le_def, Pi.add_apply]
      refine forall_congr' fun j => ?_
      by_cases h : j = i
      · rw [h, step_self]
        omega
      rw [step_other h, add_zero]
    simp only [g, this, one_mul]
  have hl : Lower (f * g) := by
    intro i
    refine ⟨z i - 1, fun x hx => ?_⟩
    have : ¬z ≤ x := fun h => (show ¬ z i ≤ x i by omega) (h i)
    simp [g, this]
  have hs := summable R hl (fun i => (hr i).mul (hg i) (by simp)) hn
  refine (hs.subtype (· ∈ Set.Ici z)).congr ?_
  rintro ⟨x, hx : z ≤ _⟩
  simp [g, hx]

theorem summable_nat [Finite ι] (R : ι → Set ℂ) (hr : ∀ i, Rec i (R i) f)
    (hn : ∀ i, ∀ a ∈ R i, ‖a‖ < 1) : Summable fun x : ι → ℕ => f (fun i => x i) := by
  let j (x : ι → ℕ) : Set.Ici (0 : ι → ℤ) := ⟨_, fun i => Int.natCast_nonneg (x i)⟩
  refine (summable_Ici R hr hn 0).comp_injective (i := j) ?_
  exact fun x y h => funext fun i => Int.ofNat_inj.mp (congrFun (congrArg Subtype.val h) i)


end OAI.Combinatorics.Langlands.Orthant
