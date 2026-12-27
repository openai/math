module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Discrepancy.Depth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment.Moment
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.P5RecoveryTarget
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment.Core
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment.Diagonal
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Diagonal mass cumulative up to log-prime s -/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Discrepancy

open Filter Real Moment

/-- Main term coefficient in the paired prime sum. -/
def dd (T U : Target) : ℝ := T.A.homDim U.A

lemma one_le_dd_sub (T U : Target) (h : ¬T.A.Isogenous U.A) :
    1 ≤ dd T T + dd U U - dd T U - dd U T := by
  have law := Trace.Moment.goal.1 ℚ _ _ T.av U.av
  have ip : 1 ≤ Trace.Moment.distSq T.A U.A :=
    Int.add_one_le_iff.mpr (law.nonneg.lt_of_ne (Ne.symm (mt law.isogeny.mp h)))
  unfold dd
  rw [← law.symmetric, sub_sub, ← two_mul]
  unfold Trace.Moment.distSq at ip
  exact_mod_cast ip

lemma dd_self_curve (T : Target) (h : T.g = 1) : dd T T = 1 := by
  simp [dd, (Trace.Moment.goal.2 _ T.av (T.g_eq.symm.trans h)).1]

lemma dd_curve (T U : Target) (ht : T.g = 1) (hu : U.g = 1) (h : ¬T.A.Isogenous U.A) :
    dd T U = 0 := by
  have lo := one_le_dd_sub T U h
  rw [dd_self_curve _ ht, dd_self_curve _ hu] at lo
  unfold dd at *
  rw [← (Trace.Moment.goal.1 ℚ _ _ T.av U.av).symmetric] at lo
  have l : T.A.homDim U.A < 1 := by
    exact_mod_cast (by linarith : (T.A.homDim U.A : ℝ) < 1)
  simp [Nat.lt_one_iff.mp l]

open Abelian Sonar
open scoped ComplexConjugate

private def cross (T U : Target) (x : ℝ) : ℝ :=
  ∑ p ∈ primes (x/8), T.flux p * U.flux p

private def sweep (x : ℝ) := (Set.Ioc 1 x).indicator (fun _ => (1 : ℂ))

private lemma sums (T U : Target) {x : ℝ} (hx : 1 ≤ x) :
    (∑ᶠ v : FinitePrime ℚ, atom q (tones T.D) (v,0) *
      conj (atom q (tones U.D) (v,0)) * sweep x (log (q v))) =
      (↑(cross T U x - cross T U 1) : ℂ) := by
  obtain ⟨e,eq,_⟩ := T.has_index
  have hm (p : Nat.Primes) : q (e p) = p := congr_fun eq p
  have ha (V : Target) (p : Nat.Primes) :
      atom q (tones V.D) (e p,0) = V.flux p := by
    rw [atom, size, V.flux_prime p.prop]
    dsimp only
    change -_ * powers (V.P (q (e p))) 1 / _ = _
    rw [hm, ← V.t_cast]
    simp
  rw [← finsum_comp_equiv e]
  simp_rw [ha, Complex.conj_ofReal, hm]
  unfold Nat.Primes
  rw [← finsum_mem_range (Subtype.val_injective (p := Nat.Prime))
    (f := fun n => (T.flux n : ℂ) * (U.flux n : ℂ) * sweep x (log n)),
    show Set.range (Subtype.val (p := Nat.Prime)) = {n | n.Prime} from Subtype.range_val,
    finsum_mem_def]
  let s := primes (x/8) \ primes (1/8)
  have hs (n : ℕ) : n ∈ s ↔ n.Prime ∧ log n ∈ Set.Ioc 1 x := by
    simp only [s, Finset.mem_sdiff, mem_primes, Set.mem_Ioc,
      show ∀ z : ℝ, 8 * (z/8) = z from fun _ => by ring]
    grind

  rw [finsum_eq_sum_of_support_subset _ (s := s)]
  · rw [cross, cross, ← Finset.sum_sdiff_eq_sub (primes_mono (by gcongr)),
      Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    obtain ⟨hp,hx⟩ := (hs n).mp hn
    simp [hp, sweep, hx]
  · intro n hn
    exact (hs n).mpr (by
      by_contra! h
      apply hn
      by_cases hp : n.Prime
      · simp [hp, sweep, h hp]
      · simp [hp])

open MeasureTheory

private lemma integral_sweep {x : ℝ} (hx : 1 ≤ x) :
    (∫ t : ℝ, t * sweep x t) = (↑((x^2 - 1)/2 : ℝ) : ℂ) := by
  have h : (fun t : ℝ => t * sweep x t) = (Set.Ioc 1 x).indicator (fun t => (t : ℂ)) := by
    ext1 t
    by_cases ht : t ∈ Set.Ioc 1 x <;> simp [ht, sweep]
  rw [h, integral_indicator measurableSet_Ioc, integral_complex_ofReal,
    ← intervalIntegral.integral_of_le hx, integral_id, one_pow]

lemma paired_mass (T U : Target) : ∃ A : ℝ, ∀ s : ℝ, 1 ≤ s →
    |(∑ p ∈ primes (s/8), T.flux p * U.flux p) - dd T U * (s^2/2)| ≤ A := by
  have hp (V : Target) : IsProj V.A 1 V.D :=
    ((Trace.Moment.goal.1 ℚ _ _ V.av V.av).proj_one _).mpr V.D_eq
  obtain ⟨η,_,C,_,hd⟩ := Trace.Moment.diagonal _ _ _ _ _ _ T.av U.av
    (one_mul _) (one_mul _) (hp T) (hp U)

  refine ⟨C * exp (-η * 1) * 2 + |cross T U 1 - dd T U / 2|, fun s hs => ?_⟩
  have supp : Function.support (sweep s) ⊆ Set.Icc 1 s := by
    simp [sweep]
    exact Set.inter_subset_left.trans Set.Ioc_subset_Icc_self
  specialize hd 1 le_rfl (sweep s)
    (.of_support_subset_isCompact isCompact_Icc supp) (supp.trans Set.Icc_subset_Ici_self)
    2 (by
      simpa [sweep] using VariationBound.indicator_const
        (show (Set.Ioc 1 s).OrdConnected from inferInstance) (1 : ℂ))
  rw [sums _ _ hs, Trace.Moment.corner_one _ _ T.av U.av, integral_sweep hs,
    ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at hd
  have h : cross T U s - dd T U * (s^2/2) =
      (cross T U s - cross T U 1 - dd T U * ((s^2-1)/2)) + (cross T U 1 - dd T U / 2) := by ring
  rw [← cross, h]
  exact (abs_add_le ..).trans (add_le_add hd le_rfl)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Discrepancy
