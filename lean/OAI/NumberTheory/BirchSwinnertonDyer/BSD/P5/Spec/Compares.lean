module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Euler
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Spec.Fits
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Missing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Integrated
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Analytic

/-!
# Euler comparison bridge
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set Filter MeasureTheory InnerProductSpace Real Metric
open scoped Topology ENNReal

namespace BSD.P5.Spec

open BSDSpec Ports

open Common Behavior BSDSpec.Abelian P4.Spec

theorem fitting : Fitting where
  exceptional h := by
    obtain ⟨E, he⟩ := (fits_iff.mp h).2.exceptional
    exact ⟨E, _, he⟩
  unique h k := (fits_iff.mp h).2.unique (fits_iff.mp k).2
  mono h hle := fits_iff.mpr ⟨(fits_iff.mp h).1, (fits_iff.mp h).2.mono hle⟩
  quotient h m := fits_iff.mpr ⟨FiniteGrowth.sum (fun i _ => (fits_iff.mp (h i)).1.smul _),
    Realizes.quotient (fun i => (fits_iff.mp (h i)).2) m⟩
  persists h _ ho hc _ hm _ hz hzl hzl' := by
    obtain ⟨ha, hb, hc⟩ := (fits_iff.mp h).2.persists ho hc.2 hm hz hzl hzl'
    exact ⟨ha, fun w hw => ⟨hb w hw, fun r v hr => (central_iff.mp hr).2.1.symm.trans (hc w hw)⟩⟩

variable {E : Euler Nat.Primes} {σ : ℝ}

theorem missing_ofCovariant (hE : E.Good σ)
    (S : Finset Nat.Primes) (z : ℂ) (hz : σ + 1 < z.re) :
    missing (ofCovariant E) S z = (E.without S).L z := by
  rw [missing, L_ofCovariant, add_sub_cancel_right, gap_ofCovariant]
  exact (hE.L_without hz S).symm

/-- Change Euler polynomial convention. -/
theorem matched_ofCovariant {φ : ℂ → ℝ} {S : Finset Nat.Primes}
    (hE : E.Good σ)
    (hr : Realizes (P5.restore E φ S) E.L (σ + 1))
    (ho : Realizes ((2⁻¹ : ℝ) • φ) (E.without S).L (σ + 1))
    (hg : FiniteGrowth (P5.restore E φ S))
    (hf : FiniteGrowth φ) :
    Matched (ofCovariant E) S φ (σ + 1) where
  full := by
    simp only [restore_ofCovariant, L_ofCovariant, add_sub_cancel_right]
    exact fits_iff.mpr ⟨hg, hr⟩
  omitted := by
    simp_rw [div_eq_inv_mul]
    exact fits_iff.mpr ⟨hf.smul _, ho.transfer fun z hz => (missing_ofCovariant hE S z hz).symm⟩

theorem compares_ofCovariant {Φ : Finset Nat.Primes → ℂ → ℝ} {allowed : Finset Nat.Primes → Prop}
    (hE : E.Good σ)
    (h : ∀ S, allowed S → Integrated E Φ (σ + 1) S) :
    Compares (ofCovariant E) Φ allowed (σ + 1) where
  converges z hz := by
    rw [L_ofCovariant, ← FPlace.equivPrime.hasProd_iff, ← FPlace.equivPrime.summable_iff,
      Function.Surjective.forall FPlace.equivPrime.surjective]
    simp_rw [Function.comp_def, show ∀ v : FPlace ℚ, FPlace.equivPrime v = v.toPrime from fun _ => rfl,
      factor_ofCovariant, add_sub_cancel_right]
    exact ⟨fun _ => inv_ne_zero (hE.D_ne_zero (by linarith) _),
      hE.summable_norm_sub hz, hE.hasProd_L hz⟩
  matched S hs := by
    have hp := h S hs
    exact matched_ofCovariant hE hp.restored hp.omitted hp.growth hp.raw_growth
  enlarge S hs p hp := by
    simp only [drop_ofCovariant]
    exact (h S hs).enlarge S (by rfl) p hp
  moving a ha := by
    filter_upwards [moving hE a ha] with T ht S hs hlog
    exact ht hlog (h S hs).omitted

end BSD.P5.Spec

end OAI.NumberTheory.BirchSwinnertonDyer
