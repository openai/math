module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Memory.StreamPhaseMemoryChart
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Data
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CostPatch
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Frequency
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CarrierEstimatesAndLabelSeparation

/-!
# Phase atlases on each lane

The same stripe geometry and phase weights apply in flight (lab frame)
as in the cylinder phase (emitting frame). Only the prototype velocity
changes by the frame shift U.

With these atlases in memory mode allowing high labels
(`mode = none`), high labels require:

* heat (bank lane, on speed, in incoming time window);
* coarse detuning license (unit accuracy);
* payment of the ramp weight (startup).

The first condition switches probes and demodulation;
license and payment bundled into
a single label-weighting, stable under small shifts.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer
open Analysis.AsymptoticField Memory Set
open scoped FastPack
variable [Scale]

namespace Itin

def HotSpeed (q : 𝓡) : Prop := ‖q - 1‖ < 1 ∨ ‖q - 2‖ < 1

/-- Short window with valuation margin. -/
def HotPhase (p : 𝓡) : Prop :=
  ∃ δ : 𝓡, ‖δ‖ < ‖emissionTimescale‖ ∧ |p| ≤ 99 * emissionTimescale + δ

lemma HotSpeed.mem {q} (h : HotSpeed q) : q ∈ Icc 0.94 3.11 := by
  have aux (u : 𝓡) (hu : ‖u‖ < 1) : -(1 / 20) ≤ u ∧ u ≤ 1 / 20 := by
    rw [← abs_le]
    by_contra! hh
    have h' := norm_mono (by positivity) hh.le
    apply hu.not_ge
    simpa [norm_abs_eq_norm] using h'
  rcases h with h | h <;> obtain ⟨l, r⟩ := aux _ h <;> constructor <;> linarith

lemma HotPhase.le {p} (h : HotPhase p) : |p| ≤ 100 * emissionTimescale := by
  obtain ⟨d, hd, hp⟩ := h
  rw [show (100 : 𝓡) = 99 + 1 by norm_num, add_mul, one_mul]
  refine hp.trans (add_le_add le_rfl ?_)
  by_contra! hh
  exact hd.not_ge (norm_mono (cpowN_pos _).le hh.le)

section
variable {q q' p p' : 𝓡}

lemma HotSpeed.shift (h : HotSpeed q) (hq : ‖q' - q‖ < 1) : HotSpeed q' := by
  exact h.imp (um_trans_lt hq) (um_trans_lt hq)

lemma HotPhase.shift (h : HotPhase p) (hp : ‖p' - p‖ < ‖emissionTimescale‖) : HotPhase p' := by
  obtain ⟨δ, hδ, h⟩ := h
  refine ⟨|p' - p| + δ, um_add_lt ((norm_abs_eq_norm _).trans_lt hp) hδ, ?_⟩
  have : |p'| ≤ |p' - p| + |p| := by simpa using abs_add_le (p' - p) p
  linarith

lemma HotPhase.of_le (h : |p| ≤ 99 * emissionTimescale) : HotPhase p :=
  ⟨0, by simp [Real.exp_pos], by simpa⟩

/-- Subgroup constraint on labels (coarse detuning). -/
def License (q : 𝓡) (l : Label) : Prop :=
  ‖Width.wide.κ l * q - Label.ω l‖ ≤ 1

lemma License.low {l} (hl : Label.low l) : License q l := by
  simp [License, Width.κ_wide_low hl, hl.ω_eq]

lemma License.add {l j} (hl : License q l) (hj : License q j) :
    License q (l + j) := by
  rw [License, map_add, map_add, add_mul, add_sub_add_comm]
  exact um_add hl hj

lemma license_neg {l} : License q (-l) ↔ License q l := by
  rw [License, map_neg, map_neg, neg_mul, ← neg_sub', norm_neg]
  rfl

lemma License.shift {l} (h : License q l) (hq : ‖q' - q‖ ≤ ‖K‖⁻¹) :
    License q' l := by
  unfold License
  rw [← sub_add_cancel q' q, mul_add, add_sub_assoc]
  refine um_add ?_ h
  rw [norm_mul]
  exact (mul_le_mul (Width.norm_κ_le ..) hq (norm_nonneg _) (norm_nonneg _)).trans
    mul_inv_le_one

open Classical in
def weight (q p : 𝓡) : LWeight where
  w l := if License q l then (rampWeight (-p)).eval l else 0
  nonneg l := by split; exact Wt.nonneg_eval ..; exact le_rfl
  le l := by split; exact Wt.eval_le ..; exact zero_le_one
  zero := by rw [ite_eq_left (.low Label.low_zero), Wt.zero_label]
  mul l j := by
    have nn := Wt.nonneg_eval (rampWeight (-p)) (l + j)
    split_ifs with hl hj h
    · exact Wt.mul_le_add ..
    · exact (h (hl.add hj)).elim
    all_goals simp [nn]
  neg l := by simp [license_neg]

lemma weight_low (q p : 𝓡) {l} (hl : Label.low l) : (weight q p).w l = 1 := by
  have hc := Label.charge_eq_zero hl.not_isK
  simp [weight, License.low (q := q) hl, Wt.neutral _ hc]

lemma weight_eq (hq : ‖q' - q‖ ≤ ‖K‖⁻¹) (hp : ‖p' - p‖ < ‖Time.rise‖) :
    weight q' p' = weight q p := by
  classical
  unfold weight
  congr 1
  funext l
  have iff : License q' l ↔ License q l :=
    ⟨fun h => h.shift (um_symm hq), fun h => h.shift hq⟩
  have hw : rampWeight (-p') = rampWeight (-p) := rampWeight_eq (by rwa [← neg_sub', norm_neg])
  rw [hw]
  exact if_congr iff rfl rfl

lemma weight_eq_of_license {l} (h : License q l) :
    (weight q p).w l = (rampWeight (-p)).eval l := ite_eq_left h

lemma license_of_weight_ne {l} (h : (weight q p).w l ≠ 0) : License q l :=
  by_contra fun hn => h (ite_eq_right hn)

lemma weight_le {l} : (weight q p).w l ≤ (rampWeight (-p)).eval l := by
  by_cases h : (weight q p).w l = 0
  · exact h.trans_le (Wt.nonneg_eval ..)
  · exact (weight_eq_of_license (license_of_weight_ne h)).le

open AxisymmetricTransport

variable {b : Block} {i : Strip}

def stripe (b : Block) (i : Strip) : Set 𝓡 :=
  {q | (banked b i ∨ padded b i) ∧ q ∈ Icc 0.94 3.11}

def slope (b : Block) (i : Strip) : 𝓡 := if padded b i then P else 1

def heat (b : Block) (i : Strip) (q p : 𝓡) : Prop :=
  banked b i ∧ HotSpeed q ∧ HotPhase p

lemma heat_shift (h : heat b i q p)
    (hq : ‖q' - q‖ < 1) (hp : ‖p' - p‖ < ‖emissionTimescale‖) : heat b i q' p' :=
  ⟨h.1, h.2.1.shift hq, h.2.2.shift hp⟩

lemma heat_iff (hq : ‖q' - q‖ < 1) (hp : ‖p' - p‖ < ‖emissionTimescale‖) :
    heat b i q' p' ↔ heat b i q p :=
  ⟨fun h => heat_shift h (by rwa [norm_sub_rev]) (by rwa [norm_sub_rev]), fun h =>
    heat_shift h hq hp⟩
end

open AxisymmetricTransport

variable [Layout] [LayoutBounds] (b : Block) (i : Strip)

lemma norm_design {q} (hq : q ∈ qBand.dom) : ‖design b i q‖ ≤ ‖P‖ := by
  have h := norm_mono ((cpowN_pos _).le.trans (LayoutBounds.low b i hq)) (LayoutBounds.high b i hq)
  simpa using h

lemma design_eq {q} (hq : q ∈ stripe b i) (p) : design b i p = slope b i * p := by
  rcases hq.1 with h | h
  · simp only [slope, ite_eq_right (not_padded h), one_mul]
    apply LayoutBounds.compact
    rcases banked_iff.mp h with ⟨rfl | rfl, rfl⟩ <;> rfl
  · simp only [slope, ite_eq_left h]
    rcases padded_iff.mp h with ⟨rfl | rfl, rfl⟩ <;> exact LayoutBounds.pad (by decide) p

def cyl : Atlas where
  v := design b i
  stripe := stripe b i
  μ := slope b i
  offset := 0
  heat := heat b i
  weight := weight
  reg := (LayoutBounds.reg b i).mono (subset_univ _)
  jet _ h := (LayoutBounds.cjet b i h).mono (le_max_right ..)
  speed _ h := norm_design b i h
  interior _ h := Icc_subset_Icc (by norm_num) (by norm_num) h.2
  affine _ h := Filter.Eventually.of_forall fun p => by simp only [add_zero, design_eq b i h]
  slope := by unfold slope; split <;> simp
  offset_le := by simp
  heated := by
    rintro q p ⟨hb, hq, hp⟩
    exact ⟨⟨.inl hb, hq.mem⟩, ite_eq_right (not_padded hb), hp.le⟩
  low q p _ _ h := weight_low q p h

def lab : Atlas :=
  have hU : ‖U‖ ≤ 1 := by
    rw [norm_cpowN, Real.exp_le_one_iff]
    norm_num [Ex.U, Ex.Bd, Ex.b]
  have hP : 1 ≤ ‖P‖ := by
    rw [norm_cpowN, Real.one_le_exp_iff]
    norm_num [Ex.P]
  { cyl b i with
    v := fun q => design b i q - U
    offset := -U
    reg := (cyl b i).reg.sub (.const _)
    jet := fun q h => ((LayoutBounds.cjet b i h).sub (.const U)).mono (by
      apply max_le _ (hU.trans (le_max_left ..))
      exact um_pass (le_max_right ..) (hU.trans (le_max_left ..)))
    speed := fun _ h => um_sub (norm_design b i h) (hU.trans hP)
    affine := fun _ h => Filter.Eventually.of_forall fun p =>
      (sub_eq_add_neg ..).trans (congrArg (· + -U) (design_eq b i h p))
    offset_le := by
      rw [norm_neg]
      rcases (cyl b i).slope with h | h
      · exact hU.trans_eq h.symm
      exact (hU.trans hP).trans_eq h.symm }

@[simp] lemma cyl_v : (cyl b i).v = design b i := rfl
@[simp] lemma lab_v (q) : (lab b i).v q = design b i q - U := rfl
@[simp] lemma cyl_stripe : (cyl b i).stripe = stripe b i := rfl
@[simp] lemma cyl_μ : (cyl b i).μ = slope b i := rfl
@[simp] lemma cyl_weight : (cyl b i).weight = weight := rfl
@[simp] lemma cyl_heat : (cyl b i).heat = heat b i := rfl
@[simp] lemma lab_stripe : (lab b i).stripe = stripe b i := rfl
@[simp] lemma lab_μ : (lab b i).μ = slope b i := rfl
@[simp] lemma lab_weight : (lab b i).weight = weight := rfl
@[simp] lemma lab_heat : (lab b i).heat = heat b i := rfl

end Itin
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
