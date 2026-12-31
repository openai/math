module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Tariff

/-! # Nonnegative portions of an age -/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse

open Analysis.Langlands

open Set _root_.MeasureTheory Filter TimeGroup Surface
open scoped ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

local notation "κ" => kappa G
local notation "e+" => ENNReal.ofReal

structure Part (f : Age G) (l : TimeGroup G → ℝ) : Prop where
  meas : AEMeasurable l κ
  bounds : ∀ᵐ y ∂κ, l y ∈ Icc 0 (f y)

namespace Part

variable {f : Age G} {l g : TimeGroup G → ℝ}

lemma full (hf : 0 ≤ f) : Part f f :=
  ⟨f.measurable.aemeasurable,.of_forall fun y => ⟨Age.le_iff.mp hf y,le_rfl⟩⟩

lemma nn (h : Part f l) : 0 ≤ᵐ[κ] l := h.bounds.mono fun _ hy => hy.1

lemma integrable (h : Part f l) : Integrable l κ :=
  f.integrable.mono' h.meas.aestronglyMeasurable (h.bounds.mono fun _ hy => by
    rw [Real.norm_of_nonneg hy.1]; exact hy.2)

lemma integrable_u (h : Part f l) : Integrable (fun y => Age.u y * l y) κ :=
  f.integrable_u.mono' ((by fun_prop : Continuous (Age.u (G := G))).aemeasurable.mul
    h.meas).aestronglyMeasurable (h.bounds.mono fun y hy => by
      rw [Real.norm_of_nonneg (mul_nonneg (Age.u_pos y).le hy.1)]
      exact mul_le_mul_of_nonneg_left hy.2 (Age.u_pos _).le)

lemma indicator (h : Part f l) {a} (ha : MeasurableSet a) :
    Part f (a.indicator l) := by
  refine ⟨h.meas.indicator ha, h.bounds.mono fun y hy => ?_⟩
  by_cases e : y ∈ a
  · simpa [e]
  rw [indicator_of_notMem e]
  exact ⟨le_rfl,hy.1.trans hy.2⟩

lemma dist (h : Part f l) (k : Part f g) : Part f (fun y => |l y - g y|) := by
  refine ⟨(h.meas.sub k.meas).norm,?_⟩
  filter_upwards [h.bounds,k.bounds] with y hy ky
  exact ⟨abs_nonneg _, abs_sub_le_iff.mpr
    ⟨(sub_le_self _ ky.1).trans hy.2,(sub_le_self _ hy.1).trans ky.2⟩⟩

lemma le_weight (h : Part f l) :
    (∫ y, l y ∂κ) ≤ ∫ y, (1+Age.u y) * l y ∂κ := by
  simp_rw [add_mul,one_mul]
  rw [integral_add h.integrable h.integrable_u]
  exact le_add_of_nonneg_right (integral_nonneg_of_ae
    (h.nn.mono fun _ hy => mul_nonneg (Age.u_pos _).le hy))

variable {p : Nat.Primes} {a : ℝ}

lemma off (h : Part f l) (hf : Short a f) :
    ∀ᵐ y ∂κ, y ∉ window G p a → l y = 0 :=
  h.bounds.mono fun y hy e => le_antisymm (hy.2.trans_eq (hf.window p y e)) hy.1

lemma mass (h : Part f l) (hf : Short a f) :
    (∫⁻ y in window G p a, e+ (l y) ∂κ) = e+ (∫ y, l y ∂κ) := by
  rw [ofReal_integral_eq_lintegral_ofReal h.integrable h.nn,
    ← lintegral_indicator (measurableSet_window a)]
  exact lintegral_congr_ae ((h.off hf (p := p)).mono fun y hy => by
    by_cases e : y ∈ window G p a
    · rw [indicator_of_mem e]
    · simp [e,hy e])

end Part

lemma focal_mass [SecondCountableTopology G] (B : Surface G)
    {p : Nat.Primes} {a : ℝ} {l : TimeGroup G → ℝ}
    (hi : Integrable l κ) (hn : 0 ≤ᵐ[κ] l) (ho : ∀ᵐ y ∂κ, y ∉ window G p a → l y = 0) :
    (∫⁻ z, e+ (l (B.focal a z)) ∂legMeasure G p) =
      e+ (logPrime p) * e+ (∫ y, l y ∂κ) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (B.integrable_focal a hi) ((B.quasi_focal a).ae hn),
      B.integral_focal a hi, ENNReal.ofReal_mul (logPrime_pos p).le]
  rw [← integral_indicator (measurableSet_window a)]
  have eq : (window G p a).indicator l =ᵐ[κ] l :=
    ho.mono fun y hy => by
      by_cases e : y ∈ window G p a
      · rw [indicator_of_mem e]
      · rw [indicator_of_notMem e,hy e]
  rw [integral_congr_ae eq]

end OAI.NumberTheory.Langlands.BlochKato.Transverse
