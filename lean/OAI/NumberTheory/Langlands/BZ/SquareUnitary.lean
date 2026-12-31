module

public import OAI.MeasureTheory.Langlands.InvariantMapOrZero

public import OAI.NumberTheory.Langlands.BZ.CenterDomain
import OAI.NumberTheory.Langlands.BZ.Central
import OAI.NumberTheory.Langlands.SmRep.Dual
import OAI.NumberTheory.Langlands.SmRep.Fixed
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Unitarity from square-integrable coefficients
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

open MeasureTheory.Langlands Langlands

open _root_.MeasureTheory Filter Langlands.MGL
open scoped ComplexConjugate

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K] {n : ℕ}
variable {π : SmRep (MGL n K)}

local notation "G" => MGL n K
local notation "D" => centerDomain K n

omit [LocalFld K] [IsUltrametricDist K] in
lemma continuous_coeff (L : π.dual) (x : π) :
    Continuous (fun g => π.eval L (π.ρ g x)) :=
  ((π.locallyConstant_ρ x).comp _).continuous

variable [MeasurableSpace K] [BorelSpace K]
variable (μ : Measure (MGL n K)) [μ.IsHaarMeasure]

lemma CompactCoefficients.hasLpCoefficients (hc : CompactCoefficients π)
    {p : ℝ} (hp : 0 < p) : HasLpCoefficients π μ p := by
  intro x L
  let f (g) := ‖π.eval L (π.ρ g x)‖ ^ p
  have hf : Continuous f :=
    (continuous_coeff L x).norm.rpow_const (fun _ => Or.inr hp.le)
  obtain ⟨T, hT, he⟩ := exists_compact_of_mod_center _ (Set.finite_Ico 0 (max (n : ℤ) 1))
    (show ∃ C, IsCompact C ∧ ∀ g ∈ Function.support (fun g => π.eval L (π.ρ g x)),
      ∃ a : Kˣ, ∃ c ∈ C, g = scalar (Fin n) a * c from hc L x)
  apply IntegrableOn.of_inter_support isClopen_centerDomain.isOpen.measurableSet
  apply (hf.continuousOn.integrableOn_compact hT).mono_set
  rintro g ⟨hg, (hne : f g ≠ 0)⟩
  refine he ⟨?_, hg⟩
  intro hz
  exact hne (by simp [f, hz, Real.zero_rpow hp.ne'])

omit [BorelSpace K] [μ.IsHaarMeasure] in
lemma integral_centerDomain_re_pos [hμ : IsHaarMeasureForMapOrZero μ] (f : (G) → ℂ)
    (hf : Continuous f) (hi : IntegrableOn f D μ)
    (hn : ∀ g, 0 ≤ (f g).re) (hp : 0 < (f 1).re) :
    0 < (∫ g in D, f g ∂μ).re := by
  let := hμ.haar
  change 0 < RCLike.re (∫ g in D, f g ∂μ)
  rw [← integral_re hi]
  change 0 < ∫ g in D, (f g).re ∂μ
  apply (setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall hn) hi.re).mpr
  have ho : IsOpen (Function.support (fun g => (f g).re) ∩ D) :=
    (isOpen_ne_fun (Complex.continuous_re.comp hf) continuous_const).inter
      isClopen_centerDomain.isOpen
  exact ho.measure_pos μ ⟨1, hp.ne', one_mem_centerDomain⟩

omit [LocalFld K] [IsUltrametricDist K] [MeasurableSpace K] [BorelSpace K] in
private lemma coeff_detect (hir : π.Irred) (L : π.dual) {u x : π}
    (hu : π.eval L u ≠ 0) (hx : x ≠ 0) :
    ∃ g : G, π.eval L (π.ρ g x) ≠ 0 := by
  by_contra! h
  have hle : (π.span {x}).toSubmodule ≤ (π.eval L).ker := by
    rw [π.toSubmodule_span_singleton, Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    exact h g
  rw [hir.span hx] at hle
  exact hu (show u ∈ (π.eval L).ker from hle (show u ∈ (⊤ : π.Sub) from trivial))

lemma HasLpCoefficients.unitarizable (hir : π.Irred)
    (hw : (central π).IsUnitary) (h : HasLpCoefficients π μ 2) :
    π.Unitarizable := by
  have := hir.nontrivial
  obtain ⟨u, hu⟩ := exists_ne (0 : π)
  obtain ⟨L, hL⟩ := SmRep.exists_dual hu
  let f (x y : π) (g : G) := conj (π.eval L (π.ρ g x)) * π.eval L (π.ρ g y)
  let B (x y : π) := ∫ g in D, f x y g ∂μ
  have hc (x y) : Continuous (f x y) :=
    (continuous_coeff L x).star.mul (continuous_coeff L y)
  have hi (x y) : IntegrableOn (f x y) D μ := by
    apply ((h x L).add (h y L)).mono' (hc x y).aestronglyMeasurable
    refine Eventually.of_forall fun g => ?_
    simp only [f, norm_mul, Complex.norm_conj, Pi.add_apply, Real.rpow_two]
    exact (show ∀ a b : ℝ, a*b ≤ a^2 + b^2 by intros a b; nlinarith [sq_nonneg (a-b)]) _ _
  have hz (x y : π) (a : Kˣ) (g : G) :
      f x y (scalar (Fin n) a * g) = f x y g := by
    dsimp only [f]
    rw [π.ρ_mul, π.ρ_mul, hasCentral_of_irred hir, hasCentral_of_irred hir,
      map_smul (π.eval L), map_smul (π.eval L), smul_eq_mul, smul_eq_mul, map_mul, mul_mul_mul_comm]
    have he : conj (central π a : ℂ) * (central π a : ℂ) = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hw a]
      simp
    rw [he, one_mul]
  have hiB (t : G) (x y) : B (π.ρ t x) (π.ρ t y) = B x y := by
    have he : f (π.ρ t x) (π.ρ t y) = fun g => f x y (g * t) := by
      ext g : 1
      simp only [f, ← π.ρ_mul]
    dsimp only [B]
    rw [he]
    apply integral_centerDomain_mul_right
    rintro ⟨z, j, rfl⟩ g
    change f x y ((scalar _ (uniformizer K)) ^ j * g) = _
    rw [← map_zpow, hz]
  have hpos (x : π) (hx : x ≠ 0) : 0 < (B x x).re := by
    obtain ⟨g, hg⟩ := coeff_detect hir L (u := u) (hL ▸ one_ne_zero) hx
    rw [← hiB g]
    apply integral_centerDomain_re_pos μ _ (hc ..) (hi ..)
    · intro t
      dsimp only [f]
      rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
      exact Complex.normSq_nonneg _
    · dsimp only [f]
      rw [π.ρ_one, mul_comm, Complex.mul_conj, Complex.ofReal_re]
      exact Complex.normSq_pos.mpr hg
  refine ⟨{ inner := B
            conj_inner_symm := ?_
            re_inner_nonneg := ?_
            add_left := ?_
            smul_left := ?_
            definite := ?_ }, hiB⟩
  · intro x y
    change conj (B y x) = B x y
    dsimp only [B]
    rw [← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    dsimp only [f]
    rw [map_mul, starRingEnd_self_apply, mul_comm]
  · intro x
    by_cases hx : x = 0
    · change 0 ≤ (B x x).re
      simp [hx, B, f]
    · exact (hpos x hx).le
  · intro x y z
    change B (x+y) z = B x z + B y z
    dsimp only [B]
    rw [← integral_add (hi ..) (hi ..)]
    simp only [f, map_add, add_mul]
  · intro x y r
    change B (r • x) y = conj r * B x y
    dsimp only [B]
    rw [← integral_const_mul]
    simp only [f, map_smul, smul_eq_mul, map_mul, mul_assoc]
  · intro x hx
    by_contra hne
    have hh := hpos x hne
    rw [show B x x = 0 from hx] at hh
    exact lt_irrefl _ hh

omit [MeasurableSpace K] [BorelSpace K] in
lemma CompactCoefficients.unitarizable (hc : CompactCoefficients π)
    (hir : π.Irred) (hw : (central π).IsUnitary) :
    π.Unitarizable := by
  borelize K
  exact HasLpCoefficients.unitarizable MeasureTheory.Measure.haar hir hw
    (hc.hasLpCoefficients _ (by norm_num))

end OAI.NumberTheory.Langlands.BZ
