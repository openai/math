module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Basic.Frames
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Comparison
import OAI.NumberTheory.Transcendence.Groups.VecDescent

/-!
# Dual, tensor vs scale and specialization
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration

open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems.FormalFlags Matrix

variable {K L : Type} [Field K] [Field L] {I J : Type}

section Scale

variable (σ : K →+* L)

-- Adapted from OAI.NumberTheory.Transcendence.Groups.Hodge.Recognition scalar_tens,
-- cf. OAI.NumberTheory.Transcendence.MumfordTate.Padic.Closed vecSpan_vecTensor.
private lemma scalar_tens
    (A : Submodule K (I → K)) (B : Submodule K (J → K)) :
    vecSpan σ (Submodule.map₂ vecTensor A B) =
      Submodule.map₂ vecTensor (vecSpan σ A) (vecSpan σ B) := by
  rw [← Submodule.span_eq A, ← Submodule.span_eq B, Submodule.map₂_span_span,
    vecSpan_span, vecSpan_span, vecSpan_span, Submodule.map₂_span_span, Set.image_image2,
    Set.image2_image_left, Set.image2_image_right]
  simp only [vecMap_vecTensor]

lemma scale_tensor (F : ModuleFlag K I) (G : ModuleFlag K J) :
    (F.tensor G).vecScale σ = (F.vecScale σ).tensor (G.vecScale σ) := by
  funext r
  simp only [ModuleFlag.vecScale, ModuleFlag.tensor, convSub, vecSpan_iSup, scalar_tens]

variable [Fintype I]

lemma scale_dual (F : ModuleFlag K I) :
    (dualF F).vecScale σ = dualF (F.vecScale σ) :=
  funext fun _ => vecSpan_dotPerp ..

lemma scale_jump (r : ℤ) :
    (ModuleFlag.jump r : ModuleFlag K I).vecScale σ = ModuleFlag.jump r := by
  funext i
  by_cases h : i ≤ r <;> simp [ModuleFlag.vecScale, ModuleFlag.jump, h]

end Scale

open scoped LaurentSeries PowerSeries

variable [Fintype I] [Fintype J]

lemma sp_gl [DecidableEq I] (g : GL I K⟦X⟧) (p : I → ℤ) :
    (framed (g.map (algebraMap K⟦X⟧ K⸨X⸩)).val p).sp =
      framed (g.map PowerSeries.constantCoeff).val p :=
  ModuleFlag.sp_framed g p

lemma sp_dual {F : ModuleFlag K⸨X⸩ I} (h : F.Good) : (dualF F).sp = dualF F.sp := by
  classical
  obtain ⟨M,p,rfl⟩ := h.exists_lattice_frame
  change (dualF (framed (M.map (algebraMap _ K⸨X⸩)).val p)).sp =
    dualF (framed (M.map (algebraMap _ K⸨X⸩)).val p).sp
  rw [sp_gl, dual_framed, dual_framed, ← map_glDual, ← map_glDual, sp_gl]

-- Adapted from FormalFlags.FinalCut sp_tensor.
lemma sp_tensor {F : ModuleFlag K⸨X⸩ I} {G : ModuleFlag K⸨X⸩ J} (h : F.Good) (g : G.Good) :
    (F.tensor G).sp = F.sp.tensor G.sp := by
  classical
  obtain ⟨M,p,hM⟩ := h.exists_lattice_frame
  obtain ⟨N,q,hN⟩ := g.exists_lattice_frame
  change F = framed (M.map (algebraMap _ K⸨X⸩)).val p at hM
  change G = framed (N.map (algebraMap _ K⸨X⸩)).val q at hN
  rw [hM, hN, sp_gl, sp_gl, tensor_framed, tensor_framed,
    ← map_glTens, ← map_glTens, sp_gl]

lemma dualF_tensor {F : ModuleFlag K I} {G : ModuleFlag K J} (h : F.Good) (g : G.Good) :
    dualF (F.tensor G) = (dualF F).tensor (dualF G) := by
  classical
  obtain ⟨M,p,rfl⟩ := h.exists_framed
  obtain ⟨N,q,rfl⟩ := g.exists_framed
  rw [tensor_framed, dual_framed, dual_framed, dual_framed, tensor_framed,
    show -(fun r : I × J => p r.1 + q r.2) =
      (fun r => (-p) r.1 + (-q) r.2) from funext fun _ => neg_add _ _]
  rfl

end OAI.AlgebraicGeometry.ZilberPink.FlagGeneration
