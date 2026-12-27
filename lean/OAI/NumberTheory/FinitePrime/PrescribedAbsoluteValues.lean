module

public import OAI.NumberTheory.FinitePrime.AbsoluteValue
import OAI.RingTheory.DedekindDomain.PrescribedValuations

/-!
# Prescribing the absolute value at every finite place

Over a number field of class number one, local values attained on
nonzero elements are simultaneously attained when all but finitely
many of them are one.
-/

public section
open NumberField Filter

namespace OAI.NumberTheory.FinitePrime

variable {K : Type*} [Field K] [NumberField K]

theorem absoluteValue_eq_of_valuation_eq {v : FinitePrime K} {a b : K}
    (h : v.valuation K a = v.valuation K b) : FinitePlace.mk v a = FinitePlace.mk v b := by
  simp only [FinitePlace.mk_apply, FinitePlace.norm_embedding', h]

theorem exists_prescribed_absoluteValues [IsPrincipalIdealRing (𝓞 K)]
    (f : FinitePrime K → ℝ) (hf : ∀ v, ∃ x : Kˣ, FinitePlace.mk v (x : K) = f v)
    (hs : ∀ᶠ v in cofinite, f v = 1) :
    ∃ x : Kˣ, ∀ v, FinitePlace.mk v (x : K) = f v := by
  have h v : ∃ x : Kˣ, FinitePlace.mk v (x : K) = f v ∧ (f v = 1 → x = 1) := by
    by_cases hv : f v = 1
    · exact ⟨1, by simp [hv]⟩
    · simpa [hv] using hf v
  choose x hx hu using h
  have hfin : (Function.mulSupport fun v : FinitePrime K => v.valuation K (x v)).Finite :=
    show ∀ᶠ v : FinitePrime K in cofinite, v.valuation K (x v) = 1 from
      hs.mono fun v hv => by simp [hu v hv]
  obtain ⟨a, ha⟩ :=
    RingTheory.DedekindDomain.HeightOneSpectrum.exists_prescribed_valuations K
      (fun v => v.valuation K (x v)) (fun v => by simp) hfin
  exact ⟨a, fun v => (absoluteValue_eq_of_valuation_eq (ha v)).trans (hx v)⟩

/-- The values to be prescribed may be supplied on the completions themselves. -/
theorem exists_prescribed_completion_norms [IsPrincipalIdealRing (𝓞 K)]
    (f : FinitePrime K → ℝ) (hf : ∀ v : FinitePrime K, ∃ x : v.adicCompletion K, x ≠ 0 ∧ ‖x‖ = f v)
    (hs : ∀ᶠ v in cofinite, f v = 1) :
    ∃ x : Kˣ, ∀ v, FinitePlace.mk v (x : K) = f v := by
  refine exists_prescribed_absoluteValues f (fun v => ?_) hs
  obtain ⟨x, hx, h⟩ := hf v
  obtain ⟨y, hy⟩ := (IsDedekindDomain.HeightOneSpectrum.denseRange_algebraMap K v).exists_mem_open
    (IsUltrametricDist.isOpen_sphere 0 (norm_ne_zero_iff.mpr hx)) ⟨x, by simp⟩
  rw [Metric.mem_sphere, dist_zero_right] at hy
  have hn : y ≠ 0 := (map_ne_zero (algebraMap K (v.adicCompletion K))).mp
    (norm_ne_zero_iff.mp (hy.symm ▸ norm_ne_zero_iff.mpr hx))
  exact ⟨Units.mk0 y hn, hy.trans h⟩

end OAI.NumberTheory.FinitePrime
