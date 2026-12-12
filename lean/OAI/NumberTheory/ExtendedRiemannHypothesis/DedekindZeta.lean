module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Meromorphic.NormalForm
public import Mathlib.NumberTheory.NumberField.DedekindZeta

/-! # Meromorphic continuation of the Dedekind zeta function -/

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open Filter Topology NumberField

noncomputable section

/-- An entire continuation of the pole-removed Dedekind zeta function. -/
structure IsContinuation (K : Type) [Field K] [NumberField K] (g : ℂ → ℂ) : Prop where
  entire : Differentiable ℂ g
  one_ne_zero : g 1 ≠ 0
  eqOn : ∀ s : ℂ, 1 < s.re → g s = (s - 1) * NumberField.dedekindZeta K s

/-- The meromorphic function obtained by restoring the pole at one. -/
def meromorphicZeta (g : ℂ → ℂ) (s : ℂ) : ℂ := g s / (s - 1)

/-- Zeros as values (away from the pole). -/
theorem meromorphicZeta_zero_iff {g : ℂ → ℂ} {s : ℂ} (hs : s ≠ 1) :
    meromorphicZeta g s = 0 ↔ g s = 0 := by
  simp [meromorphicZeta, sub_ne_zero.mpr hs]

lemma eventually_one_lt_re : ∀ᶠ s : ℂ in 𝓝 2, 1 < s.re :=
  Complex.continuous_re.continuousAt.eventually (eventually_gt_nhds (by norm_num))

namespace IsContinuation

variable {K : Type} [Field K] [NumberField K] {f g : ℂ → ℂ} {s : ℂ}
variable (hg : IsContinuation K g)
include hg

/-- The right half-plane condition determines an entire function. -/
theorem eq_of_agrees (hf : Differentiable ℂ f)
    (hf' : ∀ s : ℂ, 1 < s.re → f s = (s - 1) * dedekindZeta K s) : g = f := by
  apply AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ) (fun z _ ↦ hg.entire.analyticAt z)
    (fun z _ ↦ hf.analyticAt z) (z₀ := 2)
  filter_upwards [eventually_one_lt_re] with z hz
  rw [hg.eqOn z hz, hf' z hz]

theorem unique (hf : IsContinuation K f) : g = f :=
  hg.eq_of_agrees hf.entire hf.eqOn

theorem meromorphicZeta_eq (hs : 1 < s.re) :
    meromorphicZeta g s = dedekindZeta K s := by
  have hne : s ≠ 1 := by rintro rfl; simp at hs
  rw [meromorphicZeta, hg.eqOn s hs, mul_comm, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hne)]

theorem analyticAt (hs : s ≠ 1) : AnalyticAt ℂ (meromorphicZeta g) s :=
  (hg.entire.analyticAt s).div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hs)

theorem meromorphicNFAt (s : ℂ) : MeromorphicNFAt (meromorphicZeta g) s := by
  rcases eq_or_ne s 1 with rfl | hs
  · exact MeromorphicNFOn.div (hg.entire.analyticAt 1)
      (analyticAt_id.sub analyticAt_const).meromorphicNFAt (Or.inr hg.one_ne_zero)
  · exact (hg.analyticAt hs).meromorphicNFAt

theorem meromorphicOn : MeromorphicOn (meromorphicZeta g) Set.univ :=
  fun s _ ↦ (hg.meromorphicNFAt s).meromorphicAt

/-- Simple pole. -/
theorem order_one : meromorphicOrderAt (meromorphicZeta g) 1 = ↑(-1 : ℤ) := by
  rw [meromorphicOrderAt_eq_int_iff (hg.meromorphicOn 1 (Set.mem_univ _))]
  refine ⟨g, hg.entire.analyticAt 1, hg.one_ne_zero, Eventually.of_forall fun z ↦ ?_⟩
  rw [meromorphicZeta, div_eq_mul_inv, mul_comm, smul_eq_mul, zpow_neg, zpow_one]

theorem order_ne_top (s : ℂ) : meromorphicOrderAt (meromorphicZeta g) s ≠ ⊤ :=
  hg.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ
    (Set.mem_univ 1) (Set.mem_univ s) (by simp [hg.order_one])

/-- Zeros via meromorphic order (independent of value convention at poles). -/
theorem order_pos_iff : 0 < meromorphicOrderAt (meromorphicZeta g) s ↔ g s = 0 := by
  rcases eq_or_ne s 1 with rfl | hs
  · rw [hg.order_one, iff_false_intro hg.one_ne_zero]
    simp
  · rw [lt_iff_le_and_ne, and_iff_right (hg.analyticAt hs).meromorphicOrderAt_nonneg,
      ne_comm, Ne, (hg.meromorphicNFAt s).meromorphicOrderAt_eq_zero_iff,
      not_ne_iff, meromorphicZeta_zero_iff hs]

end IsContinuation

/-- An entire continuation of the pole-removed zeta function determines its meromorphic
continuation and its zero and pole orders. -/
theorem dedekindZeta_meromorphicContinuation :
  ∀ (K : Type) [Field K] [NumberField K] (g : ℂ → ℂ), IsContinuation K g →
    (∀ h, IsContinuation K h → g = h) ∧
    let f := fun s : ℂ => g s / (s - 1)
    MeromorphicNFOn f Set.univ ∧
    (∀ s : ℂ, 1 < s.re → f s = dedekindZeta K s) ∧
    meromorphicOrderAt f 1 = ↑(-1 : ℤ) ∧
    (∀ s, s ≠ 1 → AnalyticAt ℂ f s) ∧
    (∀ s, 0 < meromorphicOrderAt f s ↔ g s = 0) :=
  fun _ _ _ _ hg =>
    ⟨fun _ => hg.unique, fun s _ => hg.meromorphicNFAt s, fun _ => hg.meromorphicZeta_eq,
      hg.order_one, fun _ => hg.analyticAt, fun _ => hg.order_pos_iff⟩

end

end OAI.NumberTheory.ExtendedRiemannHypothesis
