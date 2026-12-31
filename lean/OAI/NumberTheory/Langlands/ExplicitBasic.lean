module

public import OAI.NumberTheory.Langlands.ExplicitData.ExplicitDefs
public import OAI.NumberTheory.Langlands.ArchBasic
public import OAI.NumberTheory.Langlands.IsWeilTest.WeilTestDefs
import OAI.NumberTheory.Langlands.PrimeBasic
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Basic properties of explicit data
-/

@[expose] public section
noncomputable section

open Complex Set
open scoped ComplexConjugate

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ExplicitData

attribute [ext] ExplicitData

instance : Inhabited ExplicitData := ⟨⟨0, 0, 0, 0⟩⟩

variable (D : ExplicitData)

lemma shiftSum_add (f g : ℂ → ℂ) :
    D.shiftSum (fun x ↦ f x + g x) = D.shiftSum f + D.shiftSum g := by
  simp [shiftSum, Multiset.sum_map_add]
  ring

lemma shiftSum_const_mul (c : ℂ) (f : ℂ → ℂ) :
    D.shiftSum (fun x ↦ c * f x) = c * D.shiftSum f := by
  simp [shiftSum, Multiset.sum_map_mul_left, mul_sub]

lemma shiftSum_eq_count (x : ℂ) :
    D.shiftSum (fun y ↦ if y = x then 1 else 0) =
      (D.pos.count x : ℂ) - D.neg.count x := by
  have h (m : Multiset ℂ) :
      (m.map (fun y ↦ if y = x then (1 : ℂ) else 0)).sum = (m.count x : ℂ) := by
    induction m using Multiset.induction with
    | empty => simp
    | cons y m ih =>
      by_cases h : y = x
      · subst y; simp [ih, add_comm]
      · simp [ih, h, Ne.symm h]
  simp only [shiftSum, h]


lemma pos_eq_of_shiftSum {D D' : ExplicitData}
    (hs : D.shiftSum = D'.shiftSum) (hn : D.neg = D'.neg) : D.pos = D'.pos := by
  ext x
  have h := D.shiftSum_eq_count x
  rw [hs, shiftSum_eq_count, hn, sub_left_inj] at h
  exact_mod_cast h.symm

variable {f g : ℝ → ℂ}

lemma half_const_mul (c : ℂ) (f : ℝ → ℂ) :
    D.half (fun x ↦ c * f x) = c * D.half f := by
  simp only [half, primeTerm, mul_left_comm _ c, tsum_mul_left,
    archDist_const_mul, shiftSum_const_mul]
  ring

lemma trace_const_mul (c : ℂ) (f : ℝ → ℂ) :
    D.trace (fun x ↦ c * f x) = c * D.trace f := by
  simp [trace, half_const_mul, mul_add]

lemma half_zero : D.half 0 = 0 := by simpa using! D.half_const_mul 0 0

lemma trace_zero : D.trace 0 = 0 := by simpa using! D.trace_const_mul 0 0

lemma half_congr (e : ∀ x, 0 ≤ x → f x = g x) : D.half f = D.half g := by
  simp only [half, primeTerm, e _ (primeTime_pos _).le, e _ le_rfl, archDist_congr _ e]

lemma trace_eq_half (h : ∀ x, x ≤ 0 → f x = 0) : D.trace f = D.half f := by
  have : D.half (fun x ↦ conj (f (-x))) = D.half 0 :=
    D.half_congr fun x hx ↦ by rw [h _ (by simpa), map_zero]; rfl
  simp [trace, this, half_zero]

lemma trace_conj (f : ℝ → ℂ) :
    D.trace (fun x ↦ conj (f (-x))) = conj (D.trace f) := by simp [trace, add_comm]

lemma summable_primeTerm (h : HasCompactSupport f) : Summable (D.primeTerm f) :=
  summable_of_hasFiniteSupport ((finite_support_comp_primeTime h).subset
    (Function.support_mul_subset_right _ _))

end OAI.NumberTheory.Langlands.ExplicitData

namespace OAI.NumberTheory.Langlands

/-- Compactly supported tests regular enough for the local side. -/
structure IsTraceTest (f : ℝ → ℂ) : Prop where
  measurable : Measurable f
  compact : HasCompactSupport f
  lip : ∃ C : ℝ, ∀ x, ‖f x - f 0‖ ≤ C * |x|

variable {f g : ℝ → ℂ}

lemma IsTraceTest.archIntegrable (hf : IsTraceTest f) (μ : ℂ) : ArchIntegrable μ f :=
  archIntegrable_of_compact μ hf.measurable hf.compact hf.lip.choose_spec

lemma IsTraceTest.add (hf : IsTraceTest f) (hg : IsTraceTest g) : IsTraceTest (f + g) := by
  refine ⟨hf.measurable.add hg.measurable, hf.compact.add hg.compact, ?_⟩
  obtain ⟨C,hC⟩ := hf.lip
  obtain ⟨E,hE⟩ := hg.lip
  refine ⟨C+E, fun x ↦ ?_⟩
  rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hC x) (hE x))

lemma IsTraceTest.conj_neg (hf : IsTraceTest f) :
    IsTraceTest (fun x ↦ conj (f (-x))) := by
  have h := hf.measurable
  refine ⟨by fun_prop, (hf.compact.comp_homeomorph (Homeomorph.neg ℝ)).comp_left
    (map_zero _), ?_⟩
  obtain ⟨C,hC⟩ := hf.lip
  exact ⟨C, fun x ↦ by simpa [← map_sub] using hC (-x)⟩

lemma IsWeilTest.traceTest (hf : IsWeilTest f) : IsTraceTest f := by
  obtain ⟨C, -, hC⟩ := hf.lip
  exact ⟨hf.continuous.measurable, hf.hasCompactSupport, C, hC⟩

open scoped ContDiff in
lemma isTraceTest_of_smooth (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    IsTraceTest f := by
  obtain ⟨C,hC⟩ := hf.lipschitzWith_of_hasCompactSupport hc (by simp)
  exact ⟨hf.continuous.measurable, hc, C, fun x ↦ by simpa [dist_eq_norm] using hC.dist_le_mul x 0⟩

namespace ExplicitData

variable (D : ExplicitData)

lemma half_add (hf : IsTraceTest f) (hg : IsTraceTest g) :
    D.half (fun x ↦ f x + g x) = D.half f + D.half g := by
  have e : D.primeTerm (fun x ↦ f x + g x) = (fun m ↦ D.primeTerm f m + D.primeTerm g m) := by
    ext; simp [primeTerm, mul_add]
  simp only [half, e, (D.summable_primeTerm hf.compact).tsum_add
    (D.summable_primeTerm hg.compact), archDist_add (hf.archIntegrable _) (hg.archIntegrable _),
    shiftSum_add]
  ring

lemma trace_add (hf : IsTraceTest f) (hg : IsTraceTest g) :
    D.trace (fun x ↦ f x + g x) = D.trace f + D.trace g := by
  simp only [trace, map_add, D.half_add hf hg, D.half_add hf.conj_neg hg.conj_neg]
  ring

end ExplicitData
end OAI.NumberTheory.Langlands
