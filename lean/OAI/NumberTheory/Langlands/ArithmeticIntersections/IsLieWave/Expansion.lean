module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.WaveDefs
public import Mathlib.Algebra.BigOperators.Expect
import OAI.GroupTheory.Langlands.FiniteCentral
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Wave.WaveChar
import OAI.NumberTheory.Langlands.Distribution
import OAI.NumberTheory.Langlands.LieInstance

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open GroupTheory.Langlands
open scoped BigOperators ComplexConjugate ContDiff
open Multiplicative
variable {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Fintype G]
  [IsCompactLie G] [MeasurableSpace G]
  {S : Set Nat.Primes} {h : Nat.Primes → MeasureTheory.Measure G} {W : LieWave G}

public theorem IsLieWave.characters (hw : IsLieWave S h W)
    {f : TimeGroup G → ℂ} (hf : IsGroupTest f)
    (m : UDual G → ℝ → ℂ)
    (hm : ∀ ρ t, m ρ t = 𝔼 g, conj (ρ.char g) * f (ofAdd t, g))
    (d : ∀ ρ, ContDiff ℝ ∞ (m ρ)) (c : ∀ ρ, HasCompactSupport (m ρ)) :
    W.L f = ∑' ρ, modeWave S h ρ (m ρ) := by
  let : Finite (UDual G) := finiteUDual_of_finite
  let := Fintype.ofFinite (UDual G)
  let F (s : G) (z : TimeGroup G) := f ((1,s) * z * (1,s)⁻¹)
  let M (ρ : UDual G) (z : TimeGroup G) := m ρ z.1.toAdd * ρ.char z.2
  let u := (Fintype.card G : ℂ)
  have ft (s) : IsGroupTest (F s) := hf.comp_conj _
  have a : W.L (∑ s, F s) = u * W.L f := by
    rw [hw.sum (fun s _ => ft s)]
    have r (s) : W.L (F s) = W.L f := hw.central _ hf
    simp [r,u]
  have r : u⁻¹ • (∑ s, F s) = ∑ ρ, M ρ := by
    funext ⟨t,g⟩
    simp only [Pi.smul_apply, Finset.sum_apply, M]
    have e := avg_conj_expansion (fun k => f (t,k)) g
    rw [tsum_fintype, Finset.expect_eq_sum_div_card] at e
    simpa [F,Prod.mk_mul_mk,u,hm,div_eq_inv_mul,mul_comm] using e
  have mt (ρ) : IsGroupTest (M ρ) := Wave.test_char _ (d ρ) (c ρ)
  have b := congrArg W.L r
  rw [hw.smul _ (IsGroupTest.sum fun s _ => ft s), a,
    inv_mul_cancel_left₀ (show u ≠ 0 by unfold u; exact_mod_cast Fintype.card_ne_zero),
    hw.sum (fun ρ _ => mt ρ)] at b
  rw [b, tsum_fintype]
  exact Finset.sum_congr rfl fun ρ _ => hw.char _ (d ρ) (c ρ)

end OAI.NumberTheory.Langlands.ArithmeticIntersections
