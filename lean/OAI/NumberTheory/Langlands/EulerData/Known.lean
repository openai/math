module

public import OAI.NumberTheory.Langlands.HasFreq
public import OAI.NumberTheory.Langlands.HeckeLFunctions.WeakSpectrum

/-!
# Reading a known continuation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EulerData

open HeckeLFunctions

open Explicit MeasureTheory Complex

private def pair (s : Finset ℝ) (b : ℝ → ℕ) (r : ℂ) : Multiset (ℂ × ℂ) :=
  s.val.map fun t : ℝ ↦ (r - I * t, b t)

private theorem sum_pair (s : Finset ℝ) (b : ℝ → ℕ) (r : ℂ) (f : ℂ × ℂ → ℂ) :
    ((pair s b r).map f).sum = ∑ t ∈ s, f (r - I * t, b t) := by
  rw [pair, Multiset.map_map]
  rfl

private def polar (s : Finset ℝ) (b : ℝ → ℕ) : Multiset (ℂ × ℂ) :=
  pair s b (-1 / 2) + pair s b (1 / 2)

private theorem polar_mem {s : Finset ℝ} {b : ℝ → ℕ} {z} (h : z ∈ polar s b) :
    z.1.re ≠ 0 ∧ 0 ≤ z.2.re := by
  rcases Multiset.mem_add.mp h with h|h <;>
    obtain ⟨t,-,rfl⟩ := Multiset.mem_map.mp h <;> simp

private theorem poleTerms_eq {b : ℝ → ℕ} (hb : (Function.support b).Finite) (f : ℝ → ℂ) :
    poleTerms b f = polarTerm (polar hb.toFinset b) f := by
  rw [poleTerms, tsum_eq_sum (s := hb.toFinset) (by
    intro t ht; rw [hb.mem_toFinset, Function.notMem_support] at ht; simp [ht])]
  simp only [polarTerm, polar, Multiset.map_add, Multiset.sum_add, sum_pair, mul_add,
    Finset.sum_add_distrib]


variable {F : Type} [Field F] [NumberField F]
    {D : EulerData F} {Z : Measure ℝ} {b : ℝ → ℕ}

theorem HasFreq.weakSpectrum (h : D.HasFreq Z b) : WeakSpectrum D.trace :=
  WeakSpectrum.of_frequency (polar h.poles.toFinset b)
    (fun _ hi ↦ (polar_mem hi).2) h.bound fun f hf hc ↦ by
      rw [h.trace f hf hc, poleTerms_eq h.poles]

variable [ResidueTheory] {ε : ℂˣ}

theorem HasFreq.ord_eq (h : D.HasFreq Z b) (hc : D.HasContinuation) (he : D.HasFE ε)
    (t : ℝ) :
    (D.completed.ord (1 / 2 + I * t) : ℝ) = Z.real {t} := by
  have e := ResidueTheory.readout hc he (polar h.poles.toFinset b)
    (fun t ↦ -(Z.real {t} : ℂ))
    ⟨2, by simpa [abs_of_nonneg measureReal_nonneg] using h.bound.summable_weight⟩
    (fun f hf hk ↦ by
      rw [← poleTerms_eq h.poles]
      simp only [neg_mul, tsum_neg, (h.trace_atoms f hf hk).tsum_eq]
      abel)
    (I * t)
  rw [Multiset.sum_eq_zero, zero_add, ite_eq_left (by simp), neg_inj] at e
  · rw [show (I * (t : ℂ)).im = t by simp] at e
    exact_mod_cast e
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp hx
    exact ite_eq_right (fun heq ↦ (polar_mem hi).1 (by rw [heq]; simp))

theorem HasFreq.hasSpectrum_of_fe (h : D.HasFreq Z b) (hc : D.HasContinuation) (he : D.HasFE ε) :
    ∃ m, D.HasSpectrum m b ∧ ∀ t, Z {t} = m t := by
  let m t := (D.completed.ord (1 / 2 + I * (t : ℝ))).toNat
  have := h.bound.growth.isLocallyFiniteMeasure
  have hm (t : ℝ) : Z {t} = m t := by
    have e := h.ord_eq hc he t
    have he' : 0 ≤ D.completed.ord (1 / 2 + I * t) := by
      exact_mod_cast (e.ge.trans' measureReal_nonneg)
    have e' : (m t : ℝ) = Z.real {t} := by rw [← e]; exact_mod_cast Int.toNat_of_nonneg he'
    rw [← ofReal_measureReal (isCompact_singleton.measure_lt_top.ne), ← e',
      ENNReal.ofReal_natCast]
  exact ⟨m,h.hasSpectrum hm,hm⟩

end OAI.NumberTheory.Langlands.EulerData
