module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Time.Ramp
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Frequency
public import OAI.Analysis.AsymptoticField.AnalyticDisc.RestrictedRegularity
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Rate
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Envelopes
import OAI.Analysis.AsymptoticField.Ultrametric


open OAI.Analysis AsymptoticField.AnalyticDisc
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Time
open AsymptoticField

variable [Scale]

class Division where
  /-- Linear division by the startup ramp (right inverse on `Charged`). -/
  divide : TrigonometricField timeTile →ₗ[𝓒] TrigonometricField timeTile

export Division (divide)

/-- Symbol-rate field bounded by M times the startup ramp. -/
structure Charged (w : Width) (M : ℝ) (f : TrigonometricField timeTile) : Prop where
  rate : TrigonometricField.Rate 1 (fun _ => w.tRate) f
  bound : ∀ t ∈ timeTile.dom, ‖f t‖ ≤ M * ‖alpha t‖

section
variable [Division]

/-- The operator does not inflate the constant and maintains rates over the whole slab. -/
class DivisionLaw : Prop where
  exact {w M f} (h : Charged w M f) : alpha * divide f = f
  norm {w M f} (h : Charged w M f) : ‖divide f‖ ≤ M
  rate {w M f} (h : Charged w M f) : TrigonometricField.Rate 1 (fun _ => w.tRate) (divide f)
  conj (f) : star (divide f) = divide (star f)
  rig (w M) : RigOn divide {f | Charged w M f}
end

/-! ## The weighted domain -/

open Set
open scoped FastPack

namespace Charged
variable {w : Width} {f g : TrigonometricField timeTile} {M N : ℝ}

lemma zero : Charged w 0 0 := ⟨.zero, by simp⟩

lemma nonneg (h : Charged w M f) : 0 ≤ M := by
  have h' := h.bound 0 zero_mem
  rw [alpha_one zero_mem (neg_nonpos.mpr (cpowN_pos _).le), norm_one, mul_one] at h'
  exact (norm_nonneg _).trans h'

lemma norm (h : Charged w M f) : ‖f‖ ≤ M := TrigonometricField.norm_le fun t ht =>
  (h.bound t ht).trans (mul_le_of_le_one_right h.nonneg ((alpha.norm_apply_le t).trans norm_alpha))

lemma mono (h : Charged w M f) (hm : M ≤ N) : Charged w N f :=
  ⟨h.rate, fun t ht => (h.bound t ht).trans
    (mul_le_mul_of_nonneg_right hm (norm_nonneg _))⟩

lemma wide (h : Charged w M f) : Charged .wide M f :=
  ⟨h.rate.mono (fun _ _ => w.tRate_pos.le) (fun _ _ => w.tRate_le), h.bound⟩

lemma star (h : Charged w M f) : Charged w M (star f) :=
  ⟨h.rate.star, fun t ht => (norm_star _).trans_le (h.bound t ht)⟩

lemma neg (h : Charged w M f) : Charged w M (-f) :=
  ⟨h.rate.neg, fun t ht => (norm_neg _).trans_le (h.bound t ht)⟩

lemma add (h : Charged w M f) (h' : Charged w M g) : Charged w M (f + g) :=
  ⟨h.rate.add h'.rate, fun t ht => um_add (h.bound t ht) (h'.bound t ht)⟩

lemma add_max (h : Charged w M f) (h' : Charged w N g) : Charged w (max M N) (f + g) :=
  (h.mono (le_max_left _ _)).add (h'.mono (le_max_right _ _))

lemma sub_max (h : Charged w M f) (h' : Charged w N g) : Charged w (max M N) (f - g) :=
  sub_eq_add_neg f g ▸ h.add_max h'.neg

lemma smul (h : Charged w M f) (a : 𝓒) : Charged w (‖a‖ * M) (a • f) := by
  refine ⟨h.rate.smul a, fun t ht => ?_⟩
  rw [TrigonometricField.smul_apply, mul_assoc]
  exact AsymptoticField.norm_smul_le_of_le le_rfl (h.bound t ht)

lemma smul_real (h : Charged w M f) (a : 𝓡) : Charged w (‖a‖ * M) (a • f) := by
  have h := h.smul (a : 𝓒)
  rwa [norm_algebraMap', algebraMap_smul] at h

lemma disk (w : Width) (hM : 0 ≤ M) : IsDisk {f | Charged w M f} :=
  ⟨zero.mono hM, fun _ _ => add, fun a _ ha hx =>
    (smul_real hx a).mono (mul_le_of_le_one_left hM ha)⟩

lemma closed (w : Width) (M : ℝ) : IsClosed {f | Charged w M f} := by
  have : {f | Charged w M f} =
      {f : TrigonometricField timeTile | TrigonometricField.Rate 1 (fun _ => w.tRate) f} ∩
      ⋂ t ∈ timeTile.dom, {f : TrigonometricField timeTile | ‖f t‖ ≤ M * ‖alpha t‖} := by
    ext
    simp only [mem_inter_iff, mem_ofPred_eq, mem_iInter]
    exact ⟨fun h => ⟨h.rate, h.bound⟩, fun h => ⟨h.1, h.2⟩⟩
  rw [this]
  exact (TrigonometricField.isClosed_rate (rateOK (le_sig.trans w.sig_le_tRate))).inter
    (isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le (TrigonometricField.continuous_apply _).norm continuous_const)

end Charged
end HarmonicTransfer.Time

end

end OAI.MathematicalPhysics.NavierStokes
