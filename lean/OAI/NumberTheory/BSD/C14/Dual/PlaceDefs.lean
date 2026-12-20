module

public import OAI.NumberTheory.BSD.C03.LocalStage
public import OAI.NumberTheory.BSD.C14.Dual.Basic

/-!
# Dual specialization

`v.dspec t B X` specializes dual cut X at place v through duration t
(truncated to zero when negative), landing in `v.L`, the stage of
local objects. Length unit as in `OAI.NumberTheory.BSD.C03.LocalStage`: through whole
duration t, one generic rank gives length max(t,0); each unit of length
is charged `v.n` when incorporated in degree estimates.

For a bare place use `dsp` for DGood cuts.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AC
open HeckeWeil.AR ShaFiniteness Stage Obj OrderDual
open scoped HeckeWeil.AR.DualLen

variable {A : AC} {s t : ℝ} {B D : A.Bundle}

namespace BarePlace

variable (v : A.BarePlace)

/-! ### Change of stage -/

def dwrapR (t : ℝ) (B : A.Bundle) : (v.R t B).DCut ≃o (v.RL t B).DCut :=
  (v.wrapR t B).dual

@[simp] lemma ofDual_dwrapR (U : (v.R t B).DCut) :
    ofDual (v.dwrapR t B U) = v.wrapR t B (ofDual U) := rfl

@[simp] lemma ofDual_dwrapR_symm (U : (v.RL t B).DCut) :
    ofDual ((v.dwrapR t B).symm U) = (v.wrapR t B).symm (ofDual U) := rfl

def dcutK (t : ℝ) (B : A.Bundle) : (v.RL t B).DCut ≃o (v.RK t B).DCut :=
  (v.cutK t B).dual

@[simp] lemma ofDual_dcutK (U : (v.RL t B).DCut) :
    ofDual (v.dcutK t B U) = v.cutK t B (ofDual U) := rfl

@[simp] lemma gap_dcutK (U V : (v.RL t B).DCut) :
    gap (v.dcutK t B U) (v.dcutK t B V) = gap U V / t := by
  rw [DCut.gap_def, ofDual_dcutK, ofDual_dcutK, gap_cutK, DCut.gap_def U]

@[simp] lemma len_dcutK (U : (v.RL t B).DCut) :
    len (v.dcutK t B U) = len U / t := by
  simpa [map_bot, gap] using v.gap_dcutK U ⊥

@[simp] lemma dist_dcutK (U V : (v.RL t B).DCut) :
    dist (v.dcutK t B U) (v.dcutK t B V) = dist U V / t :=
  v.dist_cutK (ofDual U) (ofDual V)

lemma continuous_dcutK (t : ℝ) (B : A.Bundle) :
    Continuous (v.dcutK t B) :=
  v.continuous_cutK t B

@[simp] lemma ofDual_dcutK_symm (U : (v.RK t B).DCut) :
    ofDual ((v.dcutK t B).symm U) = (v.cutK t B).symm (ofDual U) := rfl

@[simp] lemma gap_dcutK_symm (U V : (v.RK t B).DCut) :
    gap ((v.dcutK t B).symm U) ((v.dcutK t B).symm V) = t * gap U V := by
  rw [DCut.gap_def, ofDual_dcutK_symm, ofDual_dcutK_symm, gap_cutK_symm, DCut.gap_def U]

@[simp] lemma len_dcutK_symm (U : (v.RK t B).DCut) :
    len ((v.dcutK t B).symm U) = t * len U := by
  simpa [map_bot, gap] using v.gap_dcutK_symm U ⊥

@[simp] lemma dist_dcutK_symm (U V : (v.RK t B).DCut) :
    dist ((v.dcutK t B).symm U) ((v.dcutK t B).symm V) = t * dist U V :=
  v.dist_cutK_symm (ofDual U) (ofDual V)

lemma continuous_dcutK_symm (t : ℝ) (B : A.Bundle) :
    Continuous ((v.dcutK t B).symm) :=
  v.continuous_cutK_symm t B

/-! ### Specialization of rational dual cuts -/

/-- Specialization for a bare place; useful primarily on DGood cuts. -/
def dsp (t : ℝ) (B : A.Bundle) (X : B.DCut) : (v.RL t B).DCut :=
  v.dwrapR t B (toDual (v.sp t B (ofDual X)))

@[simp] lemma ofDual_dsp (t : ℝ) (B : A.Bundle) (X : B.DCut) :
    ofDual (v.dsp t B X) = v.wrapR t B (v.sp t B (ofDual X)) := rfl

lemma len_dsp (t : ℝ) {X : B.DCut} (h : B.DGood X) :
    len (v.dsp t B X) = max t 0 * len X := by
  rw [DCut.len_def, ofDual_dsp, vol_RL, len_wrapR, ord_len_sp _ _ h.good,
    ← mul_sub, DCut.len_def X]
  rfl

lemma dcomap_shorterL_dsp (h : s ≤ t) (B : A.Bundle) (X : B.DCut) :
    (v.shorterL h B.obj).dcomap (v.dsp t B X) = v.dsp s B X :=
  congrArg (fun U => v.dwrapR s B (toDual U)) (v.shorter_sp h B (ofDual X))

lemma dmap_shorterL_dsp (h : s ≤ t) (B : A.Bundle) (X : B.DCut) :
    (v.shorterL h B.obj).dmap (v.dsp s B X) =
      v.dsp t B X ⊓ (v.shorterL h B.obj).drange := by
  rw [← v.dcomap_shorterL_dsp h, Hom.dmap_dcomap, inf_comm]

end BarePlace

namespace Place

variable [A.Tensor] (v : A.Place)

/-- Specialization of dual cut through duration t.
Length in target is measured with local scale (not normalized to unit duration). -/
def dspec (t : ℝ) (B : A.Bundle) (X : B.DCut) : (v.RL t B).DCut :=
  toDual (v.specL t B (ofDual X))

@[simp] lemma ofDual_dspec (t : ℝ) (B : A.Bundle) (X : B.DCut) :
    ofDual (v.dspec t B X) = v.specL t B (ofDual X) := rfl

lemma dspec_mono (t : ℝ) (B : A.Bundle) : Monotone (v.dspec t B) :=
  fun _ _ h => v.specL_mono t B h

@[simp] lemma dspec_bot (t : ℝ) (B : A.Bundle) : v.dspec t B ⊥ = ⊥ :=
  congrArg toDual (v.specL_top t B)

@[simp] lemma dspec_top (t : ℝ) (B : A.Bundle) : v.dspec t B ⊤ = ⊤ :=
  congrArg toDual (v.specL_bot t B)

@[simp] lemma len_dspec (t : ℝ) (B : A.Bundle) (X : B.DCut) :
    len (v.dspec t B X) = max t 0 * len X := by
  rw [DCut.len_def, ofDual_dspec, BarePlace.vol_RL, len_specL, ← mul_sub, DCut.len_def X]
  rfl

lemma gap_dspec_le (t : ℝ) (B : A.Bundle) (X Y : B.DCut) :
    gap (v.dspec t B X) (v.dspec t B Y) ≤ max t 0 * gap X Y := by
  rw [DCut.gap_def, ofDual_dspec, ofDual_dspec, DCut.gap_def X]
  exact v.gap_specL_le ..

lemma dist_dspec_le (t : ℝ) (B : A.Bundle) (X Y : B.DCut) :
    dist (v.dspec t B X) (v.dspec t B Y) ≤ max t 0 * dist X Y :=
  v.dist_specL_le t B (ofDual X) (ofDual Y)

lemma lipschitz_dspec (t : ℝ) (B : A.Bundle) :
    LipschitzWith t.toNNReal (v.dspec t B) :=
  v.lipschitz_specL t B

lemma continuous_dspec (t : ℝ) (B : A.Bundle) : Continuous (v.dspec t B) :=
  (v.lipschitz_dspec t B).continuous

lemma le_dcomap_dspec (t : ℝ) (f : B ⟶ᵦ D) {X : D.DCut} {Y : B.DCut}
    (h : X ≤ f.fiber.dcomap Y) :
    v.dspec t D X ≤ ((v.redL t).map f.obj).dcomap (v.dspec t B Y) :=
  v.map_specL_le t f (X := ofDual Y) (Y := ofDual X) h

lemma dmap_dspec_le (t : ℝ) (f : B ⟶ᵦ D) {X : D.DCut} {Y : B.DCut}
    (h : f.fiber.dmap X ≤ Y) :
    ((v.redL t).map f.obj).dmap (v.dspec t D X) ≤ v.dspec t B Y :=
  Hom.dmap_le_iff_le_dcomap.mpr (v.le_dcomap_dspec t f (Hom.dmap_le_iff_le_dcomap.mp h))

lemma dcomap_shorterL_dspec (h : s ≤ t) (B : A.Bundle) (X : B.DCut) :
    (v.shorterL h B.obj).dcomap (v.dspec t B X) = v.dspec s B X :=
  congrArg toDual (v.shorterL_specL h B (ofDual X))

lemma dmap_shorterL_dspec (h : s ≤ t) (B : A.Bundle) (X : B.DCut) :
    (v.shorterL h B.obj).dmap (v.dspec s B X) =
      v.dspec t B X ⊓ (v.shorterL h B.obj).drange := by
  rw [← v.dcomap_shorterL_dspec h, Hom.dmap_dcomap, inf_comm]

end Place
end OAI.NumberTheory.BSD.AC
