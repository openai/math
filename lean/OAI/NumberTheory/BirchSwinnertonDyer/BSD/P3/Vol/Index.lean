module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Form.FormAbelian
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.LCDefs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Impl.FormAbelian
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.VolScalar


@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter
open scoped ENNReal Topology

namespace BSD.P3.Vol
open Probe Probe.RAb

variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜]

namespace Form

/-- Integral normalization. -/
abbrev integral (L : Form P) : ℝ := integralOrigin L.hom

variable [P.Saturated]
variable {L M : Form P}

theorem finite_src_iff (L : Form P) : LCFinite L.src ↔ IsZero L.tgt := by
  exact Impl.form_finite_src_iff L

theorem mono_tgtMap_iff (f : L ⟶ M) :
    Mono (tgtMap f) ↔ LCFinite (kernel (srcMap f)) := by
    have h := L.isForm.isLCForm.kernel_map M.isForm.isLCForm (comm f).symm
    rw [Impl.finite_src_iff h (Impl.finite_of_kernel L.isForm.tgt M.isForm.tgt (.kernel _))]
    exact ⟨fun _ => isZero_kernel_of_mono _,
      fun h => (ExactPair.kernel _).mono_iff.mpr (h.eq_zero_of_src _)⟩

theorem epi_tgtMap_iff (f : L ⟶ M) :
    Epi (tgtMap f) ↔ LCFinite (cokernel (srcMap f)) := by
    have h := L.isForm.isLCForm.cokernel_map M.isForm.isLCForm (comm f).symm
    rw [Impl.finite_src_iff h (Impl.finite_of_cokernel L.isForm.tgt M.isForm.tgt h.tgt (.cokernel _))]
    exact ⟨fun _ => isZero_cokernel_of_epi _,
      fun h => (ExactPair.cokernel _).epi_iff.mpr (h.eq_zero_of_tgt _)⟩

theorem isIso_tgtMap_iff (f : L ⟶ M) :
    IsIso (tgtMap f) ↔ LCFinite (kernel (srcMap f)) ∧ LCFinite (cokernel (srcMap f)) := by
  rw [← mono_tgtMap_iff, ← epi_tgtMap_iff]
  refine ⟨fun _ => ⟨inferInstance, inferInstance⟩, ?_⟩
  rintro ⟨_, _⟩; exact isIso_of_mono_of_epi _

theorem integral_of_isZero_tgt (h : IsZero L.tgt) :
    L.integral = L.src.entropy.toReal := by
  exact L.isForm.isLCForm.integral_of_isZero h

theorem logDet_tgtMap (f : L ⟶ M) [IsIso f] :
    logDet (tgtMap f) = L.integral - M.integral := by
  exact L.isForm.isLCForm.logDet _ _ (comm f)

theorem defect_tgtMap {S : ShortComplex (Form P)} (hS : S.ShortExact) :
    defect (tgtMap S.f) (tgtMap S.g) = S.X₁.integral + S.X₃.integral - S.X₂.integral := by
  exact S.X₁.isForm.isLCForm.defect S.X₂.isForm.isLCForm S.X₃.isForm.isLCForm
    (hS.map_of_exact (srcFunctor P)).ses (hS.map_of_exact (tgtFunctor P)).ses
    (comm S.f) (comm S.g)

theorem index (f : L ⟶ M) [IsIso (tgtMap f)] :
    logDet (tgtMap f) + M.integral - L.integral =
      (cokernel (srcMap f)).entropy.toReal - (kernel (srcMap f)).entropy.toReal := by
  exact L.isForm.isLCForm.index M.isForm.isLCForm (comm f)

end Form

variable [P.Saturated] {X Y : P.RAb}

theorem FiniteBan.logDet_nat (hX : FiniteBan X) (n : ℕ) (hn : 0 < n) :
    logDet (n • 𝟙 X) = dim X * Real.log n := by
  exact hX.logDet_nat' n hn

namespace IsForm

variable {f : X ⟶ Y}

theorem finite_src_iff (hf : IsForm f) : LCFinite X ↔ IsZero Y :=
  Form.finite_src_iff (Form.of f hf)

theorem finite_kernel_nat (hf : IsForm f) (n : ℕ) (hn : 0 < n) :
    LCFinite (kernel (n • 𝟙 X)) := by
  have := hf.tgt.isIso_nat n hn
  let L := Form.of f hf
  have hi : IsIso (Form.tgtMap (n • 𝟙 L)) := by
    rw [Form.tgtMap_nsmul, Form.tgtMap_id]
    exact this
  have := ((Form.isIso_tgtMap_iff _).mp hi).1
  rw [Form.srcMap_nsmul, Form.srcMap_id] at this
  exact this

theorem finite_cokernel_nat (hf : IsForm f) (n : ℕ) (hn : 0 < n) :
    LCFinite (cokernel (n • 𝟙 X)) := by
  have := hf.tgt.isIso_nat n hn
  let L := Form.of f hf
  have hi : IsIso (Form.tgtMap (n • 𝟙 L)) := by
    rw [Form.tgtMap_nsmul, Form.tgtMap_id]
    exact this
  have := ((Form.isIso_tgtMap_iff _).mp hi).2
  rw [Form.srcMap_nsmul, Form.srcMap_id] at this
  exact this

theorem index_nat_real (hf : IsForm f) (n : ℕ) (hn : 0 < n) :
    (cokernel (n • 𝟙 X)).entropy.toReal - (kernel (n • 𝟙 X)).entropy.toReal =
      dim Y * Real.log n := by
  let L := Form.of f hf
  have hi : IsIso (Form.tgtMap (n • 𝟙 L)) := by
    rw [Form.tgtMap_nsmul, Form.tgtMap_id]
    exact hf.tgt.isIso_nat n hn
  have e := Form.index (n • 𝟙 L)
  simp only [Form.srcMap_nsmul, Form.srcMap_id, Form.tgtMap_nsmul, Form.tgtMap_id,
    add_sub_cancel_right] at e
  rw [← hf.tgt.logDet_nat n hn]
  exact e.symm

theorem index_nat (hf : IsForm f) (n : ℕ) (hn : 0 < n) :
    (cokernel (n • 𝟙 X)).entropy = (kernel (n • 𝟙 X)).entropy +
      ENNReal.ofReal (dim Y * Real.log n) := by
  have hd : 0 ≤ dim Y := by rw [dim, _root_.dite_eq_left hf.tgt]; exact ENNReal.toReal_nonneg
  have hl : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have e := sub_eq_iff_eq_add'.mp (hf.index_nat_real n hn)
  rw [← ENNReal.ofReal_toReal (hf.finite_cokernel_nat n hn), e,
    ENNReal.ofReal_add ENNReal.toReal_nonneg (mul_nonneg hd hl),
    ENNReal.ofReal_toReal (hf.finite_kernel_nat n hn)]

end IsForm

namespace IsLatticeMap

omit [P.Saturated] in
private theorem entropy_zero (hX : IsZero X) : X.entropy = 0 := by
  refine nonpos_iff_eq_zero.mp (iSup_le fun U => iSup_le fun x => iSup_le fun _ => ?_)
  refine le_trans (cost_le (𝟙 U) ?_) (by simp)
  rw [Pre.res_id, Part.bot_apply]
  exact RAb.congr_apply ((IsZero.iff_id_eq_zero X).mp hX) x

variable {f : X ⟶ Y}

theorem entropy_cokernel_nat (hf : IsLatticeMap f) (n : ℕ) (hn : 0 < n) :
    (cokernel (n • 𝟙 X)).entropy = ENNReal.ofReal (dim Y * Real.log n) := by
  have := hf.mono_nat n hn
  rw [hf.isForm.index_nat n hn, entropy_zero (isZero_kernel_of_mono _), zero_add]

omit [P.Saturated] in
private theorem h_quot (f : X ⟶ Y) :
    h ⊤ ((⊤ : X.Part).image f) = (cokernel f).entropy := by
    rw [(pair_iff_part _ _).mp (ExactPair.cokernel f), ← h_image, Part.image_top]
    rfl

omit [P.Saturated] in
private theorem h_img (f : X ⟶ Y) [Mono f] (A B : X.Part) :
    h (A.image f) (B.image f) = h A B := by
  exact h_image_of_mono _ _ _

theorem index_nat (hf : IsLatticeMap f) (n : ℕ) (hn : 0 < n) :
    h ⊤ ((⊤ : X.Part).image (n • 𝟙 X)) = ENNReal.ofReal (dim Y * Real.log n) := by
  rw [h_quot, hf.entropy_cokernel_nat n hn]

theorem index_image_nat (hf : IsLatticeMap f) (n : ℕ) (hn : 0 < n) :
    h ((⊤ : X.Part).image f) (((⊤ : X.Part).image f).image (n • 𝟙 Y)) =
      ENNReal.ofReal (dim Y * Real.log n) := by
  have := hf.mono
  have e : f ≫ (n • 𝟙 Y) = (n • 𝟙 X) ≫ f := by simp
  rw [← Part.image_comp, e, Part.image_comp, h_img, hf.index_nat n hn]

end IsLatticeMap

end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
