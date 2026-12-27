module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Det.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Entire.Entire
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Subharmonic


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

noncomputable section

namespace BSD.P3.Jensen

open Vol
open Potential _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Filter MeasureTheory
open scoped ENNReal Topology

variable {C : Type*} [Category C] [Preadditive C] [CostCat C]

/-- Polynomial cost hypothesis on Taylor coefficients.
See `IsEntire` for the estimates already implicit in the category. -/
def NSeries {X Y : Entire C} (f : X ⟶ Y) : Prop :=
  ∃ q : Growth, ∀ (n : ℕ) (t : ℝ), 0 ≤ t →
    ocost (f.series n) (-t) ≤ ENNReal.ofReal (q (n+t))

variable [Linear ℂ C] [CostLinear ℂ C]

section One

variable {X : Entire C}

/-- Log determinant of evaluated series, `⊥` if not invertible. -/
def ld (f : X ⟶ X) (z : ℂ) : EReal :=
  Det.D ((Entire.eval z).map f)

@[simp] theorem ld_ne_top (f : X ⟶ X) (z : ℂ) : ld f z ≠ ⊤ := Det.D_ne_top _

theorem ld_ne_bot_iff {f : X ⟶ X} {z : ℂ} :
    ld f z ≠ ⊥ ↔ IsIso ((Entire.eval z).map f) := Det.D_ne_bot_iff _

end One

section Family

variable {ι : Type*} {X : ι → Entire C} (f : ∀ i, X i ⟶ X i)

def jointCost (z : ℂ) (t : ℝ) : ℝ≥0∞ :=
  ∑' i, ocost ((Entire.eval z).map (f i) - 𝟙 _) (-t)

/-- Decay in a shifted sector. -/
def Decay (x : ℂ) (K : ℝ) : Prop :=
  ∀ z : ℂ, |z.im| ≤ z.re → ∀ t : ℝ, 0 ≤ t →
    jointCost f (x+z) t ≤ ENNReal.ofReal (K * Real.exp (t / 4) / (1 + ‖z‖)^6)

structure Sector : Prop where
  nuc : ∀ i, NSeries (f i - 𝟙 _)
  growth : ∃ q : Growth, ∀ (z : ℂ) (t : ℝ), 0 ≤ t →
    jointCost f z t ≤ ENNReal.ofReal (q (‖z‖ + t))
  decay : ∃ x : ℂ, ∃ K : ℝ, 0 < K ∧ Decay f x K

/-- Sum of absolute values in `[0,∞]`, including infinite summands. -/
def absSum (z : ℂ) : ℝ≥0∞ := ∑' i, (ld (f i) z).abs

structure Regular (z : ℂ) : Prop where
  iso : ∀ i, IsIso ((Entire.eval z).map (f i))
  summable : Summable (fun i ↦ (ld (f i) z).toReal)

variable {f}

lemma enorm_toReal_eq {x : EReal} (ht : x ≠ ⊤) (hb : x ≠ ⊥) :
    ‖x.toReal‖ₑ = x.abs := by
  lift x to ℝ using ⟨ht, hb⟩
  rw [EReal.toReal_coe, EReal.abs_def, ← Real.norm_eq_abs, ofReal_norm]

lemma enorm_toReal_le (x : EReal) : ‖x.toReal‖ₑ ≤ x.abs := by
  by_cases ht : x = ⊤
  · simp [ht]
  by_cases hb : x = ⊥
  · simp [hb]
  exact (enorm_toReal_eq ht hb).le

theorem Regular.ne_bot {z : ℂ} (h : Regular f z) (i : ι) :
    ld (f i) z ≠ ⊥ := ld_ne_bot_iff.mpr (h.iso i)

theorem regular_iff {z : ℂ} : Regular f z ↔ absSum f z < ∞ := by
  unfold absSum
  rw [lt_top_iff_ne_top]
  constructor
  · intro h
    simp_rw [← enorm_toReal_eq (ld_ne_top _ _) (h.ne_bot _)]
    exact tsum_enorm_ne_top_iff_summable_norm.mpr h.summable.norm
  · intro h
    constructor
    · intro i
      rw [← ld_ne_bot_iff]
      have hi := ENNReal.lt_top_of_tsum_ne_top h i
      intro e
      simp [e] at hi
    · apply Summable.of_norm
      apply tsum_enorm_ne_top_iff_summable_norm.mp
      exact ne_top_of_le_ne_top h (ENNReal.tsum_le_tsum fun _ ↦ enorm_toReal_le _)

section

variable {ι' : Type*} {a : ι' → ι}

theorem jointCost_reindex_le (f : ∀ i, X i ⟶ X i) (ha : Function.Injective a) (z : ℂ) (t : ℝ) :
    jointCost (fun i ↦ f (a i)) z t ≤ jointCost f z t := by
  unfold jointCost
  exact ENNReal.tsum_comp_le_tsum_of_injective ha
    (fun i ↦ ocost ((Entire.eval z).map (f i) - 𝟙 ((Entire.eval z).obj (X i))) (-t))

theorem Decay.reindex {x : ℂ} {K : ℝ}
    (h : Decay f x K) (ha : Function.Injective a) :
    Decay (fun i ↦ f (a i)) x K :=
  fun z hz t ht ↦ (jointCost_reindex_le f ha _ _).trans (h z hz t ht)

theorem Sector.reindex (h : Sector f) (ha : Function.Injective a) :
    Sector (fun i ↦ f (a i)) where
  nuc i := h.nuc (a i)
  growth := by
    obtain ⟨q, hq⟩ := h.growth
    exact ⟨q, fun z t ht ↦ (jointCost_reindex_le f ha _ _).trans (hq z t ht)⟩
  decay := by
    obtain ⟨x, K, hK, d⟩ := h.decay
    exact ⟨x, K, hK, d.reindex ha⟩

theorem absSum_reindex_le (f : ∀ i, X i ⟶ X i) (ha : Function.Injective a) (z : ℂ) :
    absSum (fun i ↦ f (a i)) z ≤ absSum f z :=
  ENNReal.tsum_comp_le_tsum_of_injective ha (fun i ↦ (ld (f i) z).abs)

theorem Regular.reindex {z : ℂ} (h : Regular f z) (ha : Function.Injective a) :
    Regular (fun i ↦ f (a i)) z :=
  regular_iff.mpr ((absSum_reindex_le f ha _).trans_lt (regular_iff.mp h))

end
end Family

section Graded

variable {X : ℤ → Entire C} (f : ∀ i, X i ⟶ X i)

/-- Determinant potential of an integer-indexed family.
The values are intended at `Regular` points (absolute convergence of finite values). -/
def pot (z : ℂ) : ℝ :=
  ∑' i, (-1)^(i+1) * (ld (f i) z).toReal

/-- Curvature presentation with odd/even contributions as positive/negative parts. -/
def potMass : Mass where
  pos := Measure.sum fun i : {i : ℤ // Odd i} ↦ riesz (ld (f i))
  neg := Measure.sum fun i : {i : ℤ // Even i} ↦ riesz (ld (f i))

theorem pot_le (z : ℂ) : ‖pot f z‖ₑ ≤ absSum f z := by
  unfold pot
  refine enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun i ↦ ?_)
  simpa [← ofReal_norm, Real.norm_eq_abs, abs_zpow] using enorm_toReal_le (ld (f i) z)

lemma summable_mix {a : ℤ → ℝ} (h : Summable a) :
    Summable (fun i ↦ (-1)^(i+1) * a i) := by
  apply Summable.of_norm
  simpa [norm_mul] using h.norm

theorem Regular.summable_signed {f : ∀ i, X i ⟶ X i} {z : ℂ} (h : Regular f z) :
    Summable (fun i ↦ (-1)^(i+1) * (ld (f i) z).toReal) :=
  summable_mix h.summable

private theorem compl_odd : {i : ℤ | Odd i}ᶜ = {i | Even i} := by
  ext
  exact Int.not_odd_iff_even

lemma mix_eq_sub {a : ℤ → ℝ} (h : Summable a) :
    (∑' i, (-1)^(i+1) * a i) =
      (∑' i : {i : ℤ // Odd i}, a i) - ∑' i : {i : ℤ // Even i}, a i := by
  rw [← (summable_mix h).tsum_subtype_add_tsum_subtype_compl {i | Odd i}, compl_odd,
    sub_eq_add_neg, ← tsum_neg]
  apply congrArg₂
  · refine tsum_congr fun i ↦ ?_
    rw [zpow_add_one₀ (by simp : (-1:ℝ) ≠ 0), Odd.neg_one_zpow i.2]
    simp
  · refine tsum_congr fun i ↦ ?_
    rw [zpow_add_one₀ (by simp : (-1:ℝ) ≠ 0), Even.neg_one_zpow i.2]
    simp

theorem Regular.pot_eq {f : ∀ i, X i ⟶ X i} {z : ℂ} (h : Regular f z) :
    pot f z = (∑' i : {i : ℤ // Odd i}, (ld (f i) z).toReal) -
      ∑' i : {i : ℤ // Even i}, (ld (f i) z).toReal :=
  mix_eq_sub h.summable

theorem potMass_total {K : Set ℂ} (hK : MeasurableSet K) :
    (potMass f).pos K + (potMass f).neg K = ∑' i, riesz (ld (f i)) K := by
  let a i := riesz (ld (f i)) K
  erw [potMass, Measure.sum_apply _ hK, Measure.sum_apply _ hK,
    tsum_subtype {i : ℤ | Odd i} a, tsum_subtype {i : ℤ | Even i} a, ← compl_odd, ← ENNReal.tsum_add]
  exact congrArg tsum (Set.indicator_self_add_compl _ a)

theorem potMass_eval {K : Set ℂ} (hK : MeasurableSet K)
    (h : ∑' i, riesz (ld (f i)) K < ∞) :
    (potMass f).eval K = ∑' i, (-1)^(i+1) * (riesz (ld (f i))).real K := by
  have ha := ENNReal.lt_top_of_tsum_ne_top h.ne
  simp only [Mass.eval, potMass, measureReal_def]
  rw [mix_eq_sub (ENNReal.summable_toReal h.ne), Measure.sum_apply _ hK, Measure.sum_apply _ hK,
    ENNReal.tsum_toReal_eq fun i ↦ (ha _).ne, ENNReal.tsum_toReal_eq fun i ↦ (ha _).ne]

end Graded

end BSD.P3.Jensen

end
end OAI.NumberTheory.BirchSwinnertonDyer
