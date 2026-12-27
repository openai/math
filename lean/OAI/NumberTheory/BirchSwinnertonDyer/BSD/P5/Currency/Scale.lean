module

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Analytic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Match
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Integrated
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.More


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter MeasureTheory Real

namespace BSD.P5.Currency
open Common P3.Potential

/-- Inputs to Euler comparison on invariant coefficients. -/
structure Statute (S : Finset Nat.Primes) (E : Euler Nat.Primes) (σ d : ℝ)
    (φ : Finset Nat.Primes → ℂ → ℝ) : Prop where
  good : E.Good σ
  increment (T : Finset Nat.Primes) (h : S ⊆ T) (p : Nat.Primes) (hp : p ∉ T) :
    φ (insert p T) =ᵐ[volume] fun z => φ T z + 2 * d * log ‖E.D p z‖
  rapid : Rapid S φ
  norm : Normalized (φ S)
  atomic : Atomic (φ S)
  finite : (Chart.region (1/2) ∩ Function.support (residue (φ S))).Finite

namespace Statute
variable {S : Finset Nat.Primes} {E : Euler Nat.Primes} {σ d : ℝ}
  {φ ψ : Finset Nat.Primes → ℂ → ℝ}

private theorem rapid_smul (h : Rapid S φ) (c : ℝ) : Rapid S (c • φ) := by
  obtain ⟨b, hb, hr⟩ := h
  refine ⟨b,hb, fun a ha => ?_⟩
  filter_upwards [hr (a+1) (by positivity),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |c|)] with T hr hl
  obtain ⟨A,hA,ho,hi,he⟩ := hr
  refine ⟨A,hA,ho,hi.smul c,?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul, integral_const_mul]
  have hh : |c| ≤ exp T := hl.trans <| by linarith [add_one_le_exp T]
  refine (mul_le_mul_of_nonneg_left he (abs_nonneg _)).trans ?_
  refine (mul_le_mul_of_nonneg_right hh (exp_pos _).le).trans ?_
  rw [← exp_add]
  exact le_of_eq (by congr 1; ring)

private theorem ne_case (h : Statute S E σ d φ) (hd : d ≠ 0) :
    AEOn (φ S) (fun z => 2 * d * log ‖(E.without S).L z‖) {z | σ + 1 < z.re} := by
  have hen : Enlarge S E (d⁻¹ • φ) := by
    intro T hT p hp
    filter_upwards [h.increment T hT p hp] with z hz
    simp only [Pi.smul_apply, smul_eq_mul, hz]
    field_simp
  have hre := realizes_restore h.good hen (rapid_smul h.rapid _) (h.norm.smul _)
    (h.atomic.smul _) (h.finite.subset (by
      rintro z ⟨hz,hz'⟩
      refine ⟨hz, ?_⟩
      contrapose! hz'
      simp only [Function.mem_support, Pi.smul_apply, (h.atomic.at_point z).residue_smul]
      simp at hz'
      simp [hz']))
  filter_upwards [(comparisonAt_of_restored h.good hre).omitted.matches_log] with z hz
  rw [← hz]
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp

theorem right (h : Statute S E σ d φ) :
    AEOn (φ S) (fun z => 2 * d * log ‖(E.without S).L z‖) {z | σ + 1 < z.re} := by
  rcases eq_or_ne d 0 with rfl | hd
  · have g : Statute S 1 σ 1 φ := { h with
      good := by refine ⟨fun _ => Polynomial.monic_one, ?_, 0, ?_⟩ <;> simp
      increment := fun T hT p hp => by simpa [Euler.D_one] using h.increment T hT p hp }
    have em : (1 : Euler Nat.Primes).without S = 1 := by funext p; simp [Euler.without]
    simpa [em, Euler.L_one] using g.ne_case one_ne_zero
  · exact h.ne_case hd

theorem plane (h : Statute S E σ d φ) (hw : Statute S E σ 1 ψ) :
    φ S =ᵐ[volume] d • ψ S := by
  rw [← Measure.restrict_univ (μ := volume)]
  refine h.atomic.identity (hw.atomic.smul d) isOpen_univ isPreconnected_univ
    (Chart.isOpen_half (σ + 1)) ?_ ?_
  · rw [Set.univ_inter]; exact (Chart.isPathConnected_half _).nonempty
  · filter_upwards [h.right,hw.right] with z hz hz'
    rw [Pi.smul_apply, smul_eq_mul, hz, hz']
    ring

end Statute
end BSD.P5.Currency

end OAI.NumberTheory.BirchSwinnertonDyer
