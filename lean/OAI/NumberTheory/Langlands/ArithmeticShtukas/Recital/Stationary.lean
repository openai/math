module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Horizontal.HorizAPI
import OAI.NumberTheory.Langlands.CAT0RadialCalculus

/-!
# Cyclotomic row wave: exact lag criterion
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital

open Langlands

open Langlands.TimeGroup Langlands.ArithmeticIntersections Langlands.EN _root_.Filter Topology Horizontal

variable {K : LabelKit} {B : Base} {N : Sky K B.R} [IsCone N.gen]
variable {A : Lab K} {E : GField} {x : TimeGroup Gal(E/ℚ) → State N.gen A}

theorem stationary
    (hshift : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ z h, |h| < δ → dist (x z) (x (z * tauBack h)) ≤ ε)
    (hcheap : ∀ z, ∀ ε > (0:ℝ), ∀ᶠ t in atTop, N.height (x (z * tauBack t)) ≤ ↑ε)
    {c : ℝ} (hc : 0 < c) (q : ℝ)
    (hLag : ∀ z (p : Nat.Primes), q < logPrime p → ∀ v : AbovePrime E p,
      let σ := N.sun (B.place E (.finite v.val))
      let T := c * scale z * deltaPrime p
      σ (dilate T (x z)) = σ (dilate T (x (lag E z v (logPrime p))))) :
    Wave B N E x where
  steady := hshift
  cheap z ε hε := by
    filter_upwards [hcheap z ε hε] with t ht
    exact ⟨_, (dist_self _).le.trans hε.le, ht⟩
  continuous := by
    rw [continuous_iff_continuousAt]
    intro z
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨δ,hδ,k⟩ := hshift _ (half_pos hε)
    have h1 : ∀ᶠ w in 𝓝 z, w.2 = z.2 :=
      continuous_snd.continuousAt.eventually (show ∀ᶠ g in 𝓝 z.2, g = z.2 by simp [nhds_discrete])
    have h2 : ∀ᶠ w in 𝓝 z, |w.1.toAdd - z.1.toAdd| < δ :=
      Metric.tendsto_nhds.mp continuous_fst.toAdd.continuousAt _ hδ
    filter_upwards [h1,h2] with w hw e
    specialize k w _ e
    have : w * tauBack (w.1.toAdd - z.1.toAdd) = z :=
      Prod.ext (congrArg Multiplicative.ofAdd
        (by abel : w.1.toAdd + -(w.1.toAdd - z.1.toAdd) = z.1.toAdd)) (by simp [hw])
    rw [this] at k
    exact k.trans_lt (half_lt_self hε)
  agreement := by
    refine ⟨_, hc, fun z η hη => ?_⟩
    obtain ⟨δ,hδ,k⟩ := hshift _ hη
    refine ⟨_,hδ,fun ε hε => ?_⟩
    filter_upwards [eventually_ge_atTop (max q 0 + δ)] with t ht W hW
    suffices h : ∀ p, p ∉ W by
      rw [Finset.eq_empty_of_forall_notMem h, Finset.sum_empty]; exact hε.le
    intro p hp
    obtain ⟨h, v, hv⟩ := hW p hp
    have hq : max q 0 < logPrime p := by linarith [(abs_lt.mp h).1]
    have hp' : 0 < (p.val : ℝ) := by exact_mod_cast p.prop.pos
    have hT : 0 < c * scale z * deltaPrime p :=
      mul_pos (mul_pos hc (scale_pos _)) (div_pos (max_lt_iff.mp hq).2 hp')
    apply hv.not_ge
    apply (div_le_iff₀ hT).mpr
    rw [hLag z p (max_lt_iff.mp hq).1 v, dist_comm]
    apply le_trans (Solar.dist_le _ _ _)
    rw [dist_dilate _ _ hT.le, mul_comm η]
    have : lag E z v t * tauBack (logPrime p - t) = lag E z v (logPrime p) :=
      Prod.ext (congrArg Multiplicative.ofAdd
        (by abel : z.1.toAdd + -t + -(logPrime p - t) = z.1.toAdd + -logPrime p)) (mul_one _)
    rw [← this]
    exact mul_le_mul_of_nonneg_left (k _ _ h) hT.le

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Recital
