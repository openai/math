module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.AggregateRow

import OAI.NumberTheory.Langlands.WeilTest
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.AggregateParticle
import OAI.NumberTheory.Langlands.ExplicitBasic
import OAI.GroupTheory.Langlands.FiniteCentral
import OAI.NumberTheory.Langlands.URep.URepBasic

/-!
# Archimedean terms in aggregation; assembly
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

open GroupTheory.Langlands

open Filter Function Real _root_.NumberField
open scoped BigOperators ComplexConjugate

section

variable {ι : Type*} {a : ι → ℝ → ℂ}

lemma weil_sum (ha : ∀ i, IsWeilTest (a i)) (s : Finset ι) :
    IsWeilTest (fun x => ∑ i ∈ s, a i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using IsWeilTest.zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (ha i).add ih

lemma weil_expect (ha : ∀ i, IsWeilTest (a i)) (s : Finset ι) :
    IsWeilTest (fun x => 𝔼 i ∈ s, a i x) := by
  simp only [Finset.expect_eq_sum_div_card, div_eq_inv_mul]
  exact (weil_sum ha s).const_mul _

lemma archDist_sum (ha : ∀ i, IsWeilTest (a i)) (s : Finset ι) (u : ℂ) :
    archDist u (fun x => ∑ i ∈ s, a i x) = ∑ i ∈ s, archDist u (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [archDist_add ((ha i).traceTest.archIntegrable u)
      ((weil_sum ha s).traceTest.archIntegrable u), ih]

lemma archDist_expect (ha : ∀ i, IsWeilTest (a i)) (s : Finset ι) (u : ℂ) :
    archDist u (fun x => 𝔼 i ∈ s, a i x) = 𝔼 i ∈ s, archDist u (a i) := by
  simp only [Finset.expect_eq_sum_div_card, div_eq_inv_mul,archDist_const_mul,archDist_sum ha]

lemma expect_re (s : Finset ι) (f : ι → ℂ) :
    (𝔼 i ∈ s, f i).re = 𝔼 i ∈ s, (f i).re := by
  rw [Finset.expect_eq_sum_div_card,Complex.div_natCast_re,Complex.re_sum,Finset.expect_eq_sum_div_card]

end

variable {K : Type} [Field K] [NumberField K]

local notation "G" => Gal(K/ℚ)
variable {a : Gal(K/ℚ) → ℝ → ℂ}

lemma isWeilTest_modeTest (ha : ∀ g, IsWeilTest (a g)) (ρ : UDual G) :
    IsWeilTest (modeTest a ρ) :=
  weil_expect (a := fun g x => conj (ρ.char g) * a g x) (fun g => (ha g).const_mul _) _

lemma modeTest_neg (hh : ∀ g x, a (g⁻¹) (-x) = conj (a g x)) (ρ : UDual G) (x : ℝ) :
    modeTest a ρ (-x) = conj (modeTest a ρ x) := by
  unfold modeTest
  rw [map_expect]
  symm
  refine Fintype.expect_equiv (Equiv.inv G) _ _ fun g => ?_
  rw [Equiv.inv_apply, show ρ.char (g⁻¹) = conj (ρ.char g) from ρ.urep.char_inv _,hh,map_mul]

variable [Fintype (UDual Gal(K/ℚ))]

lemma sum_modeTest (a : G → ℝ → ℂ) (g : G) (x : ℝ) :
    ∑ ρ : UDual G, ρ.char g * modeTest a ρ x = 𝔼 s, a (s*g*s⁻¹) x := by
  rw [avg_conj_expansion (fun g => a g x), tsum_fintype]
  rfl

lemma sum_modeTest_one (a : G → ℝ → ℂ) (x : ℝ) :
    ∑ ρ : UDual G, ρ.char 1 * modeTest a ρ x = a 1 x := by
  rw [sum_modeTest]
  simp

lemma archDist_modeTest (ha : ∀ g, IsWeilTest (a g)) (g : G) (u : ℂ) :
    ∑ ρ : UDual G, ρ.char g * archDist u (modeTest a ρ) =
      𝔼 s, archDist u (a (s*g*s⁻¹)) := by
  rw [avg_conj_expansion (fun g => archDist u (a g)), tsum_fintype]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  unfold modeTest
  rw [archDist_expect (a := fun g x => conj (ρ.char g) * a g x)
    (fun g => (ha g).const_mul _)]
  simp only [archDist_const_mul]

lemma sum_arch_modeTest (ha : ∀ g, IsWeilTest (a g)) (c : G) :
    (∑ ρ : UDual G, ((ρ.char 1 * (archDist 0 (modeTest a ρ) + archDist 1 (modeTest a ρ))).re +
      (ρ.char c * (archDist 0 (modeTest a ρ) - archDist 1 (modeTest a ρ))).re)) =
        aggArch c a := by
  simp only [mul_add,mul_sub,Finset.sum_add_distrib, ← Complex.re_sum]

  simp only [Finset.sum_sub_distrib,archDist_modeTest ha,mul_one,mul_inv_cancel]
  rw [← Finset.expect_sub_distrib, expect_re]
  simp [aggArch]

variable [IsGalois ℚ K]

lemma sum_overAll_modeTest (ha : ∀ g, IsWeilTest (a g)) :
    ∑ ρ : UDual G, overAll (fun g x => ρ.char g * modeTest a ρ x) = overAll a := by
  let b (g : G) (x) := 𝔼 s, a (s*g*s⁻¹) x
  calc
    _ = overAll b := by
      rw [overAll_linear (ι := UDual G) (fun _ => 1)
        (fun ρ g x => ρ.char g * modeTest a ρ x)
        (fun ρ _ => (isWeilTest_modeTest ha ρ).hasCompactSupport.mul_left)
        (a := b) (fun g x => by simp [b, ← sum_modeTest, Complex.re_sum])]
      simp
    _ = overAll a := by
      rw [overAll_linear (fun _ => (Fintype.card G : ℝ)⁻¹)
        (fun s g => a (MulAut.conj s g)) (fun _ _ => (ha _).hasCompactSupport)
        (a := b) (fun g x => by
          dsimp only [b]
          rw [expect_re, Finset.expect_eq_sum_div_card,
            Finset.card_univ,div_eq_inv_mul,Finset.mul_sum]; rfl)]
      simp only [overAll_conjugate,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      exact mul_inv_cancel_left₀ (by positivity) _


omit [Fintype (UDual G)] in
theorem aggregate_of
    (h : ∀ ρ : UDual G, IsArtinExplicit ρ.char (artinExplicit ρ.char))
    (hL : HasSum (fun v : FinPlace K => v.toPlace.weight * ∑ g, v.contact g)
      (Real.log (NumberField.rootDiscr K))) :
    Aggregate K where
  formula {_ _} hc {_} ha hh := by
    have : Finite (UDual G) := finiteUDual_of_finite
    let := Fintype.ofFinite (UDual G)
    have e (ρ : UDual G) :=
      trace_particle (h ρ) (fun g => ρ.urep.char_inv g) (modeTest_neg hh ρ)
        (isWeilTest_modeTest ha ρ).hasCompactSupport hc hL
    rw [tsum_fintype]
    simp_rw [e]
    rw [← Complex.ofReal_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      sum_arch_modeTest ha,sum_overAll_modeTest ha, ← Finset.mul_sum,
      ← Complex.re_sum,sum_modeTest_one]
    rfl
  finite := finite_aggRow

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
