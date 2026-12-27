module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Excursion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Teich
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.White

/-!
# Positive and negative fundamental powers

Also phasewise powers, using the same rule on durations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open _root_.CategoryTheory CategoryTheory P2 P3 Patch SharedCat Common Hodge _root_.MeasureTheory MeasureTheory
open scoped NNRat

/-- Simple power of the shift, with bounds on duration. -/
structure Pin.Drive (p : Nat.Primes) where
  pow : SimpleFunc (Phase p) ℚ≥0
  gain : NNReal
  loss : NNReal
  lower (q) : gain ≤ (pow q : ℝ) * q.delta
  upper (q) : (pow q : ℝ) * q.delta ≤ loss

variable {p : Nat.Primes}

namespace Pin.Drive

variable (d : Drive p)

def const (p : Nat.Primes) (r : ℚ≥0) : Drive p where
  pow := .const _ r
  gain := ⟨(r : ℝ) / p * Phase.period p, mul_nonneg (by positivity) (Phase.period_pos p).le⟩
  loss := ⟨(r : ℝ) * Phase.period p, mul_nonneg (by positivity) (Phase.period_pos p).le⟩
  lower q := by
    change (r : ℝ) / p * _ ≤ (r : ℝ) * _
    rw [div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left q.lt_delta.le (by positivity)
  upper q := mul_le_mul_of_nonneg_left q.delta_le (show 0 ≤ (r : ℝ) by positivity)

lemma gain_le_loss : d.gain ≤ d.loss :=
  (d.lower (Classical.ofNonempty)).trans (d.upper _)

def mist : Mist p := d.pow.map (AInf.zPow p)

lemma mist_apply (q) : d.mist q = AInf.zPow p (d.pow q) := rfl

lemma zPow_natCast (k : ℕ) (q) : AInf.zPow p k = (Mist.z p ^ k) q := by
  rw [SimpleFunc.pow_apply, Mist.z_apply, ← AInf.zPow_one, ← AInf.zPow_mul_natCast,one_mul]

lemma mist_const_natCast (k : ℕ) : (const p k).mist = Mist.z p ^ k := by
  ext
  exact zPow_natCast k _

def flat : SimpleFunc (Phase p) (TiltInt p) := d.pow.map (pFlatPow p)

lemma flat_ne (q) : d.flat q ≠ 0 := by
  change pFlatPow p (d.pow q) ≠ 0
  exact fun h => by simpa [h] using v_pFlatPow p (d.pow q)

abbrev dur := Duration.valuationCut d.flat

lemma dur_ae : d.dur.val =ᵐ[volume] fun q => (d.pow q : ℝ) * q.delta := by
  filter_upwards [Duration.valuationCut_ae d.flat] with q h
  refine h.trans ?_
  simp [flat, Duration.exponentOf, v_pFlatPow]

variable {I : Type} (i : I)

lemma width_le_dur :
    STw.width p i d.gain ≤ STw.dur i d.dur := by
  refine (STw.dur_le i).mpr ?_
  change Duration.const p d.gain ≤ d.dur.val
  rw [Duration.le_iff]
  filter_upwards [d.dur_ae] with q h
  rw [Duration.const_apply,h]
  exact d.lower q

lemma dur_le_width :
    STw.dur i d.dur ≤ STw.width p i d.loss := by
  refine (STw.dur_le i).mpr ?_
  change d.dur.val ≤ Duration.const p d.loss
  rw [Duration.le_iff]
  filter_upwards [d.dur_ae] with q h
  rw [Duration.const_apply,h]
  exact d.upper q

end Pin.Drive

namespace Sense
open Pin

variable {R : Realization} [R.World]
variable {I : Type} [Finite I] [LinearOrder I] (S : Sense R p I)
variable (x : Wrd I) (i : I) (d : Drive p)

def winch :
    Excursion ((S.sky x).op i (Mist.red p S.n d.mist))
      (STw.dur i d.dur) :=
  Classical.choice (LevelDuration.excursion
    (S.teich_levelDuration x i d.flat d.flat_ne)
    ((S.sky x).reg i) (S.dur_bounded ..))

variable {i} {ps : List (Cut (STw p I))} (m : S.Moored ps i)

lemma winch_exact :
    (((S.winch x i d).out (m.live x)).relax
      (neg_nonpos.mpr (STw.dur i d.dur).2)).nat =
      S.brume x m (Brume.ofMist p d.mist) := by
  rw [Excursion.exact, brume_apply, Brume.red_ofMist]
  rfl

end Sense
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
