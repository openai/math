module

public import OAI.NumberTheory.Langlands.BlochKato.Assay.SceneBand
import OAI.NumberTheory.Langlands.BlochKato.PlanRead
import OAI.NumberTheory.Langlands.BlochKato.PhaseScript

/-! # Fits and uniform ordinary Lipschitz bounds -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Assay

open EN Lab TimeGroup _root_.MeasureTheory Filter

section

variable {Ω X : Type} [MeasurableSpace Ω] [MetricSpace X] [Zero X]

/-- A Lipschitz phasewise reading. -/
structure Reads (μ : Measure Ω) (C : ℝ) (f : X → Ω → ℝ) : Prop where
  zero z : f 0 z = 0
  meas x : AEMeasurable (f x) μ
  lip x y : ∀ᵐ z ∂μ, |f x z - f y z| ≤ C * dist x y

namespace Reads

variable {μ : Measure Ω} {C : ℝ} {f : X → Ω → ℝ}

lemma pull (h : Reads μ C f) {Ω' : Type} [MeasurableSpace Ω'] {ν : Measure Ω'} {r}
    (hr : Measure.QuasiMeasurePreserving r ν μ) : Reads ν C (fun x z => f x (r z)) where
  zero _ := h.zero _
  meas x := (h.meas x).comp_quasiMeasurePreserving hr
  lip x y := hr.ae (h.lip x y)

lemma weight (h : Reads μ C f) {w : Ω → ℝ} {D : ℝ}
    (hw : AEMeasurable w μ) (hd : ∀ᵐ z ∂μ, |w z| ≤ D) :
    Reads μ (D*C) (fun x z => w z * f x z) where
  zero z := by rw [h.zero, mul_zero]
  meas x := hw.mul (h.meas x)
  lip x y := by
    filter_upwards [h.lip x y, hd] with z hz hd
    rw [← mul_sub, abs_mul, mul_assoc]
    exact mul_le_mul hd hz (abs_nonneg _) ((abs_nonneg _).trans hd)

lemma bound (h : Reads μ C f) (x) : ∀ᵐ z ∂μ, |f x z| ≤ C * dist x 0 := by
  simpa only [h.zero, sub_zero] using h.lip x 0

lemma integrable_mul (h : Reads μ C f) {w : Ω → ℝ} (hw : Integrable w μ) (x) :
    Integrable (fun z => w z * f x z) μ := by
  refine (hw.abs.mul_const (C * dist x 0)).mono'
    (hw.aestronglyMeasurable.mul (h.meas x).aestronglyMeasurable) ?_
  filter_upwards [h.bound x] with z hz
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)

variable [IsFiniteMeasure μ]

lemma int (h : Reads μ C f) (x) : Integrable (f x) μ :=
  (integrable_const _).mono' (h.meas x).aestronglyMeasurable (h.bound x)

lemma integral (h : Reads μ C f) (x y) :
    |(∫ z, f x z ∂μ) - ∫ z, f y z ∂μ| ≤ μ.real Set.univ * C * dist x y := by
  rw [← integral_sub (h.int x) (h.int y), ← Real.norm_eq_abs, mul_assoc]
  exact (norm_integral_le_of_norm_le (integrable_const _) (h.lip x y)).trans_eq
    (by rw [integral_const, smul_eq_mul])

end Reads
end

namespace Scene

open Analysis.Langlands

def coeff (j : Bool) {G : Type} (z : TimeGroup G) := if j then Age.u z else 1

lemma coeff_meas (G : Type) [MeasurableSpace G] (j) :
    Measurable (coeff j : TimeGroup G → ℝ) := by
  unfold coeff Age.u
  split
  · exact (show Measurable (fun z : TimeGroup G => z.1.toAdd) from measurable_fst).exp
  · exact measurable_const

def cap (S : Scene) : ℝ := max 1 (Real.exp S.right)

lemma coeff_bound (S : Scene) (j) {G : Type} {z} (hz : z ∈ S.band G) : |coeff j z| ≤ S.cap := by
  unfold coeff Age.u
  split
  · rw [abs_of_pos (Real.exp_pos _)]
    exact (Real.exp_le_exp.mpr hz.2).trans (le_max_right ..)
  · rw [abs_one]; exact le_max_left ..

def slope (S : Scene) (C : ℝ) := S.width * (S.cap * C) + ∑ q ∈ S.primes, logPrime q * C

end Scene

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {E : Engine B} {A : Lab finiteKit}
  {L : Bool → Lottery} {p : Pad E.remote A L} {V : Type} [Zero V]
  {W : Logbook G L V} {S : Scene} {C : ℝ}

/-- Package valid fit data at one engine. -/
structure Entry (E : Engine B) (p : Pad E.remote A L) (W : Logbook G L V)
    (S : Scene) (C : ℝ) : Prop where
  core : E.CoreLaw
  valid : p.plan.Valid
  fits : S.Fits C p W

namespace Entry

variable (h : Entry E p W S C)
include h

lemma rel : Reads (kappa G) C (E.Jrel p.rel) where
  zero z := h.core.rel.zero_left _ z
  meas x := h.core.rel.meas x _ p.rel.measurable_rel.aemeasurable
  lip x y := (h.core.rel.lip x y).mono fun z hz =>
    (hz _ (h.valid.rel.rel_good z)).trans
      ((mul_le_mul_of_nonneg_left (h.fits.bdd_rel z) dist_nonneg).trans_eq (mul_comm ..))

lemma axis (j k q) :
    Reads (phaseMeasure G q) C (fun x => E.Jaxis j (p.axis j k) x q) where
  zero z := (h.core.axis j q).zero_left _ z
  meas x := (h.core.axis j q).meas x _ ((p.axis j k).measurable_axis j q).aemeasurable
  lip x y := ((h.core.axis j q).lip x y).mono fun z hz =>
    (hz _ ((h.valid.axis j k).axis_good j q z)).trans
      ((mul_le_mul_of_nonneg_left (h.fits.bdd_axis j k q z) dist_nonneg).trans_eq (mul_comm ..))

lemma off (x) {z} (hz : z ∉ S.band G) : E.Jrel p.rel x z = 0 := by
  rw [Engine.Jrel, (h.fits.rel z hz).1]; exact h.core.rel.zero_right ..

lemma read (j x) :
    E.ordinary p.plan j x =
      (∫ z, Scene.coeff j z * E.Jrel p.rel x z ∂(S.μ G)) +
      (L j).avg (fun k => ∑ q ∈ S.primes,
        ∫ z, E.Jaxis j (p.axis j k) x q z ∂phaseMeasure G q) := by
  rw [h.core.read h.valid,
    S.integral_band G (fun z hz => by rw [h.off x hz, mul_zero])]
  refine congrArg (_ + ·) ((L j).avg_congr fun k => ?_)

  refine finsum_eq_finsetSum_of_support_subset _ (fun q ne => ?_)
  by_contra hq
  have zero z : E.Jaxis j (p.plan.axis j k) x q z = 0 := by
    change E.Jaxis j (p.axis j k) x q z = 0
    rw [Engine.Jaxis, (h.fits.axis j k q hq).1]; exact (h.core.axis j q).zero_right ..
  exact ne (by simp only [zero, integral_zero])

private lemma coeff (j) :
    Reads (S.μ G) (S.cap * C) (fun x z => Scene.coeff j z * E.Jrel p.rel x z) := by
  have hr : Measure.QuasiMeasurePreserving id (S.μ G) (kappa G) :=
    ⟨measurable_id, by
      rw [Measure.map_id]
      exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self⟩
  exact (h.rel.pull hr).weight (Scene.coeff_meas G j).aemeasurable
    ((ae_restrict_mem (S.meas G)).mono fun _ hz => S.coeff_bound j hz)

lemma lip (j x y) :
    |E.ordinary p.plan j x - E.ordinary p.plan j y| ≤ S.slope C * dist x y := by
  rw [h.read, h.read, add_sub_add_comm, ← Lottery.avg_sub, Scene.slope, add_mul]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · rw [← S.real_mass G]
    exact (h.coeff j).integral x y
  · rw [Finset.sum_mul]
    refine (L j).abs_avg_le fun k => ?_
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun q _ => ?_)
    rw [← phaseMeasure_real_univ G q]
    exact (h.axis j k q).integral x y

end Entry
end OAI.NumberTheory.Langlands.BlochKato.Assay
