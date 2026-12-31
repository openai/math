module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import OAI.Analysis.NormEstimates.ScopedInstances

/-!
# Bounded measurable histories

Inputs to parabolic problems. Sup norm (not essential sup). Raw everywhere
histories (no quotient); measurability means AE strongly measurable. Includes
the case of maps to normed spaces of fields.
-/

open OAI.Analysis.NormEstimates

namespace OAI.Analysis.IncompressibleFlow

@[expose] public noncomputable section

namespace Vorticity

open _root_.MeasureTheory
open scoped FastNormed

def historySubgroup (E : Type*) [NormedAddCommGroup E] :
    AddSubgroup (lp (fun _ : ℝ ↦ E) ⊤) where
  carrier := {f | AEStronglyMeasurable (⇑f) volume}
  zero_mem' := aestronglyMeasurable_const
  add_mem' h k := h.add k
  neg_mem' h := h.neg

/-- Space of bounded, measurable histories taking values in `E`. -/
def MeasHist (E : Type*) [NormedAddCommGroup E] : Type _ := historySubgroup E

namespace MeasHist

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  (𝕜 : Type*) [NontriviallyNormedField 𝕜]

instance : NormedAddCommGroup (MeasHist E) :=
  inferInstanceAs (NormedAddCommGroup (historySubgroup E))

@[coe] def toFun (f : MeasHist E) : ℝ → E := f.val

instance : CoeFun (MeasHist E) (fun _ ↦ ℝ → E) := ⟨toFun⟩

@[ext] theorem ext {f g : MeasHist E} (h : ∀ t, f t = g t) : f = g :=
  Subtype.ext (Subtype.ext (funext h))

lemma meas (f : MeasHist E) : AEStronglyMeasurable (⇑f) volume := f.property

@[simp] lemma zero_apply (t) : (0 : MeasHist E) t = 0 := rfl
@[simp] lemma add_apply (f g : MeasHist E) (t) : (f + g) t = f t + g t := rfl
@[simp] lemma sub_apply (f g : MeasHist E) (t) : (f - g) t = f t - g t := rfl

lemma bound (f : MeasHist E) (t) : ‖f t‖ ≤ ‖f‖ :=
  lp.norm_apply_le_norm ENNReal.top_ne_zero f.val t

lemma norm_le {f : MeasHist E} {M : ℝ} (h : ∀ t, ‖f t‖ ≤ M) : ‖f‖ ≤ M :=
  lp.norm_le_of_forall_le' _ h

def ofBound {f : ℝ → E} {M : ℝ} (hf : AEStronglyMeasurable f volume)
    (hb : ∀ t, ‖f t‖ ≤ M) : MeasHist E :=
  ⟨⟨f, memℓp_infty ⟨_, Set.forall_mem_range.mpr hb⟩⟩, hf⟩

@[simp] lemma ofBound_apply {f : ℝ → E} {M : ℝ} (hf) (hb : ∀ t, ‖f t‖ ≤ M) (t) :
    ofBound hf hb t = f t := rfl

open Filter Topology

instance [CompleteSpace E] : CompleteSpace (MeasHist E) := by
  have hc : IsClosed (historySubgroup E : Set (lp (fun _ : ℝ ↦ E) ⊤)) := by
    apply IsSeqClosed.isClosed
    intro u x h hx
    exact aestronglyMeasurable_of_tendsto_ae _ h <| Eventually.of_forall fun t =>
      (lp.lipschitzWith_one_eval ⊤ t).continuous.continuousAt.tendsto.comp hx
  exact hc.completeSpace_coe

variable [NormedSpace 𝕜 E] [NormedSpace 𝕜 F]

def submodule : Submodule 𝕜 (lp (fun _ : ℝ ↦ E) ⊤) where
  __ := historySubgroup E
  smul_mem' c _ h := h.const_smul c

instance : NormedSpace 𝕜 (MeasHist E) :=
  inferInstanceAs (NormedSpace 𝕜 (submodule (E := E) 𝕜))

def eval (t : ℝ) : MeasHist E →L[𝕜] E :=
  LinearMap.mkContinuous {
    toFun := fun f => f t
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
  } 1 (fun f => (f.bound t).trans_eq (one_mul _).symm)

@[simp] lemma eval_apply (t : ℝ) (f : MeasHist E) : eval 𝕜 t f = f t := rfl

variable {𝕜}

@[simp] lemma smul_apply (c : 𝕜) (f : MeasHist E) (t) : (c • f) t = c • f t := rfl

def map (A : E →L[𝕜] F) : MeasHist E →L[𝕜] MeasHist F := by
  have b (f : MeasHist E) t : ‖A (f t)‖ ≤ ‖A‖ * ‖f‖ :=
    A.le_opNorm_of_le (f.bound t)
  exact LinearMap.mkContinuous {
    toFun := fun f ↦ ofBound (A.continuous.comp_aestronglyMeasurable f.meas) (b f)
    map_add' _ _ := ext fun _ => A.map_add _ _
    map_smul' _ _ := ext fun _ => A.map_smul _ _
  } ‖A‖ fun f => norm_le (b f)

@[simp] lemma map_apply (A : E →L[𝕜] F) (f : MeasHist E) (t) :
    map A f t = A (f t) := rfl

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- Pointwise bounded bilinear map on histories. -/
def bil (B : E →L[𝕜] F →L[𝕜] G) : MeasHist E →L[𝕜] MeasHist F →L[𝕜] MeasHist G := by
  have b (f : MeasHist E) (g : MeasHist F) t : ‖B (f t) (g t)‖ ≤ ‖B‖ * ‖f‖ * ‖g‖ :=
    B.le_of_opNorm₂_le_of_le le_rfl (f.bound t) (g.bound t)
  let m (f : MeasHist E) (g : MeasHist F) :=
    ofBound (B.isBoundedBilinearMap.continuous.comp_aestronglyMeasurable
      (f := fun t => (f t, g t)) (f.meas.prodMk g.meas)) (b f g)
  refine (LinearMap.mk₂ 𝕜 m ?_ ?_ ?_ ?_).mkContinuous₂ ‖B‖ (fun f g => norm_le (b f g))
  · exact fun x y z => ext fun t => DFunLike.congr_fun (B.map_add _ _) _
  · exact fun c x z => ext fun t => DFunLike.congr_fun (B.map_smul _ _) _
  · exact fun x y z => ext fun t => (B _).map_add _ _
  · exact fun c x z => ext fun t => (B _).map_smul _ _

end MeasHist
end Vorticity

end

end OAI.Analysis.IncompressibleFlow
