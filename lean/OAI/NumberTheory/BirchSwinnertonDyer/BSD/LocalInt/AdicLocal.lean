module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalInt
public import Mathlib.RingTheory.AdicCompletion.Topology
public import Mathlib.NumberTheory.Basic

/-!
# Adic properties of rings of integers
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalInt

variable {F : Type*} [NormedField F] [IsUltrametricDist F]

lemma isAdic (t : LocalInt F) (ht : t ≠ 0) (h : ‖t‖ < 1) : IsAdic (Ideal.span {t}) := by
  rw [isAdic_iff]
  constructor
  · intro n
    apply isOpen_ideal
    rw [Ideal.span_singleton_pow, ne_eq, Ideal.span_singleton_eq_bot]
    exact pow_ne_zero _ ht
  · intro s hs
    obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp hs
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε h
    refine ⟨n, fun x hx => he ?_⟩
    change x ∈ Ideal.span {t} ^ n at hx
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, dvd_iff, norm_pow] at hx
    rw [Metric.mem_ball, dist_zero_right]
    exact hx.trans_lt hn

lemma isAdicComplete [CompleteSpace F] (t : LocalInt F) (h : ‖t‖ < 1) :
    IsAdicComplete (Ideal.span {t}) (LocalInt F) := by
  by_cases ht : t = 0
  · rw [Ideal.span_singleton_eq_bot.mpr ht]
    infer_instance
  exact (isAdic _ ht h).isAdicComplete_iff.mpr ⟨inferInstance, inferInstance⟩

lemma pow_gain {p : ℕ} {x y : F} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (h : ‖x - y‖ ≤ ‖(p : F)‖) (n : ℕ) :
    ‖x ^ p ^ n - y ^ p ^ n‖ ≤ ‖(p : F)‖ ^ (n+1) := by
  have d : (p : LocalInt F) ∣ (⟨x, hx⟩ : LocalInt F) - ⟨y, hy⟩ := by
    rw [dvd_iff]
    exact h
  rw [← norm_pow]
  exact dvd_iff.mp (dvd_sub_pow_of_dvd_sub d n)

variable (F) (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F]

omit [IsUltrametricDist F] in
lemma norm_p : ‖(p : F)‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] F), norm_algebraMap', Padic.norm_p]

omit [IsUltrametricDist F] in
lemma norm_p_lt_one : ‖(p : F)‖ < 1 := by
  rw [norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

omit [IsUltrametricDist F] in
lemma norm_p_pos : 0 < ‖(p : F)‖ := by
  have := (Fact.out : p.Prime).pos
  rw [norm_p]
  positivity

lemma isAdic_p : IsAdic (Ideal.span {(p : LocalInt F)}) :=
  isAdic _ (norm_pos_iff.mp (norm_p_pos _ _)) (norm_p_lt_one _ _)

lemma isAdicComplete_p [CompleteSpace F] :
    IsAdicComplete (Ideal.span {(p : LocalInt F)}) (LocalInt F) :=
  isAdicComplete _ (norm_p_lt_one _ _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalInt
