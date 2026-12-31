module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Shots
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The profile measure and the mean quantities

In particular relate the total energy of a shot to the integral
of its truncated normalized surplus.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Set _root_.MeasureTheory Filter
open scoped Topology

/-- θ-weighted measure on the negative half-line. -/
def law : Measure ℝ :=
  (volume.restrict (Iic 0)).withDensity (fun s ↦ ENNReal.ofReal (θ s))

/-- Product law. -/
def law2 : Measure (ℝ × ℝ) := law.prod law

theorem law_le : law ≤ volume.restrict (Iic 0) := by
  unfold law
  exact le_trans (withDensity_mono (g := 1)
    (.of_forall fun _ => ENNReal.ofReal_le_one.mpr (min_le_left ..))) (by simp)

instance : IsLocallyFiniteMeasure law :=
  Measure.isLocallyFiniteMeasure_of_le law_le

theorem law_neg : ∀ᵐ s ∂law, s < 0 := by
  apply (Measure.absolutelyContinuous_of_le law_le).ae_le
  rw [← restrict_Iio_eq_restrict_Iic]
  exact ae_restrict_mem measurableSet_Iio

theorem law2_neg : ∀ᵐ p ∂law2, p.1 < 0 ∧ p.2 < 0 :=
  (Measure.quasiMeasurePreserving_fst.ae law_neg).and
    (Measure.quasiMeasurePreserving_snd.ae law_neg)

variable {B : ℝ}

theorem integral_arθ (hB : 1 ≤ B) (f : ℝ → ℝ) :
    (∫ s in Icc (-B) 0, f s ∂law) = arθ B f := by
  rw [law, setIntegral_withDensity_eq_setIntegral_toReal_smul _ _ _ measurableSet_Icc,
    Measure.restrict_restrict measurableSet_Icc, inter_eq_left.mpr Icc_subset_Iic_self,
    integral_Icc_eq_integral_Ioc, arθ, intervalIntegral.integral_of_le (by linarith)]
  · simp [ENNReal.toReal_ofReal (θ_nonneg _)]
  · exact continuous_θ.measurable.ennreal_ofReal
  · exact .of_forall fun _ => ENNReal.ofReal_lt_top

theorem exp_integrable : Integrable Real.exp law :=
  Integrable.mono_measure (integrableOn_exp_Iic 0) law_le

theorem Jθ_pos : 0 < Jθ := by
  refine (Real.exp_pos (-1)).trans_le ?_
  exact (tip_const _).ge.trans (tip_le continuous_const Real.continuous_exp
    fun _ hs => Real.exp_le_exp.mpr hs.1)

theorem exp_integral : (∫ s, Real.exp s ∂law) = Jθ := by
  let f (B : ℝ) := (Icc (-B) 0).indicator Real.exp
  have h : Tendsto (fun B ↦ ∫ s, f B s ∂law) atTop (𝓝 (∫ s, Real.exp s ∂law)) := by
    refine tendsto_integral_filter_of_dominated_convergence Real.exp ?_ ?_ exp_integrable ?_
    · exact .of_forall fun _ => Real.continuous_exp.aestronglyMeasurable.indicator measurableSet_Icc
    · exact .of_forall fun B => .of_forall fun s =>
        (norm_indicator_le_norm_self _ _).trans (Real.norm_of_nonneg (Real.exp_pos s).le).le
    filter_upwards [law_neg] with s hs
    exact tendsto_const_nhds.congr' <| (eventually_ge_atTop (-s)).mono fun B h =>
      (indicator_of_mem (show s ∈ Icc (-B) 0 from ⟨by linarith, hs.le⟩) Real.exp).symm
  apply tendsto_nhds_unique h
  have e := Real.tendsto_exp_neg_atTop_nhds_zero.const_sub Jθ
  rw [sub_zero] at e
  apply e.congr'
  filter_upwards [eventually_ge_atTop 1] with B hB
  rw [integral_indicator measurableSet_Icc, integral_arθ hB,
    arθ_deriv hB Real.continuous_exp Real.hasDerivAt_exp]
  rfl

theorem profile_pos (s r) : 0 < profile s r :=
  div_pos (Real.exp_pos _) (pow_pos Jθ_pos _)

theorem profile_symm (s r) : profile s r = profile r s := by rw [profile, profile, add_comm]

theorem profile_integrable : Integrable (fun p => profile p.1 p.2) law2 := by
  simp only [profile, Real.exp_add]
  exact (exp_integrable.mul_prod exp_integrable).div_const _

theorem profile_integral : (∫ p, profile p.1 p.2 ∂law2) = 1 := by
  simp only [profile, Real.exp_add]
  rw [law2, integral_div, integral_prod_mul, exp_integral, ← sq,
    div_self (pow_pos Jθ_pos _).ne']

def squareB (B : ℝ) := Icc (-B) 0 ×ˢ Icc (-B) 0

theorem compact_squareB (B : ℝ) : IsCompact (squareB B) :=
  isCompact_Icc.prod isCompact_Icc

instance : IsLocallyFiniteMeasure law2 := by unfold law2; infer_instance

variable {f : ℝ → ℝ → ℝ}

theorem square_fubini (hB : 1 ≤ B) (hf : Continuous (fun p : ℝ × ℝ ↦ f p.1 p.2)) :
    let I := ∫ p in squareB B, f p.1 p.2 ∂law2
    I = arθ B (fun s ↦ arθ B (f s)) ∧
    I = arθ B (fun r ↦ arθ B (fun s ↦ f s r)) := by
  have hi := hf.continuousOn.integrableOn_compact (μ := law2) (compact_squareB B)
  rw [IntegrableOn, law2, squareB, ← Measure.prod_restrict] at hi
  dsimp only
  rw [law2, squareB, ← Measure.prod_restrict]
  constructor
  · rw [integral_prod _ hi]
    simp only [integral_arθ hB]
  · rw [integral_prod_symm _ hi]
    simp only [integral_arθ hB]

variable {ι : Type} [DecidableEq ι] [Fintype ι]
variable {R : Spectrum ι} {K : ℝ}

namespace Shot

variable (z : Shot R K)

def field : ℝ × ℝ → ℝ :=
  (squareB z.B).indicator fun p => z.S p.1 p.2

theorem field_nn (p) : 0 ≤ z.field p :=
  indicator_nonneg (fun _ _ => z.S_nn ..) p

variable [Nonempty ι]

theorem continuous_S : Continuous (fun p : ℝ × ℝ => z.S p.1 p.2) :=
  (z.p.continuous_S z.ht z.ht continuous_const (continuous_fst.add continuous_const)
    (continuous_snd.add continuous_const)).div_const _

theorem field_integrable : Integrable z.field law2 :=
  (integrable_indicator_iff (compact_squareB _).measurableSet).mpr
    (z.continuous_S.continuousOn.integrableOn_compact (compact_squareB _))

private theorem arθ_div {g : ℝ → ℝ} (c : ℝ) :
    arθ B (fun s ↦ g s / c) = arθ B g / c := by
  simp_rw [div_eq_inv_mul, arθ_mul]

omit [Nonempty ι] in
theorem energy_eq' :
    z.energy = arθ z.B (fun r ↦ arθ z.B (fun s ↦ z.S s r)) := by
  let g (r s) := z.p.S z.x z.t z.t (z.sft s) (z.sft r)
  change avg z.B (fun r ↦ avg z.B (g r)) =
    arθ z.B (fun r ↦ arθ z.B (fun s ↦ g r s / (thetaMass z.B)^2))
  simp only [avg, arθ_div, div_div, sq]

theorem energy_eq :
    z.energy = arθ z.B (fun s ↦ arθ z.B (z.S s)) := by
  obtain ⟨a, b⟩ := square_fubini z.one_le z.continuous_S
  rw [z.energy_eq', ← b, a]

theorem field_integral : (∫ p, z.field p ∂law2) = z.energy := by
  rw [field, integral_indicator (compact_squareB _).measurableSet, energy_eq]
  exact (square_fubini z.one_le z.continuous_S).1

end Shot

namespace Shot
variable (z : Shot R K)

@[simp] theorem flip_flip : z.flip.flip = z := rfl

theorem flip_H (s) : z.flip.H s = z.V s := by
  unfold V
  rw [z.mirror.vert _ _ z.ht, z.mirror.vert _ _ z.ht]
  rfl

theorem flip_V (r) : z.flip.V r = z.H r := (z.flip.flip_H r).symm

theorem flip_DH (s) : z.flip.DH s = z.DV s := by
  unfold DV
  rw [z.mirror.vert _ _ z.ht, z.mirror.vert _ _ (mul_pos two_pos z.ht)]
  rfl

theorem flip_DV (r) : z.flip.DV r = z.DH r := (z.flip.flip_DH r).symm

theorem flip_S (s r) : z.flip.S s r = z.S r s := by
  change _ = z.p.S z.x z.t z.t (z.sft r) (z.sft s) / z.Λ ^ 2
  rw [z.mirror.both _ _ _ z.ht z.ht]
  rfl

private theorem total_symm {t} (ht : 0 < t) : z.q.total t z.L z.x = z.p.total t z.L z.x := by
  ext s
  rw [Ports.total, Ports.total, z.mirror.vert _ _ ht, z.mirror.horiz _ _ ht, add_comm]

theorem flip_trace : z.flip.trace = z.trace := by
  unfold trace Ports.fee
  rw [← z.total_symm z.ht]
  rfl

theorem flip_doubling : z.flip.doubling = z.doubling := by
  unfold doubling Ports.mean
  rw [← z.total_symm z.ht, ← z.total_symm (mul_pos two_pos z.ht)]
  rfl

theorem flip_energy [Nonempty ι] : z.flip.energy = z.energy := by
  rw [energy_eq', energy_eq]
  simp_rw [flip_S]
  rfl

end Shot

theorem Admiss.flip [Nonempty ι] {ρ i : ℝ} {A : Type*} {l : Filter A} {z : A → Shot R K}
    (h : Admiss ρ i l z) :
    Admiss ρ i l (fun n ↦ (z n).flip) where
  width := h.width
  time := h.time
  doubling := by simpa only [Shot.flip_doubling] using h.doubling
  trace := by simpa only [Shot.flip_trace] using h.trace
  energy := by simpa only [Shot.flip_energy] using h.energy

end OAI.NumberTheory.Langlands.BlochKato.SR
