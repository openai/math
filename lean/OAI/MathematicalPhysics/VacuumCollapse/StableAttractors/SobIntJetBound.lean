module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcNorm2 -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntNorm -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD

-- internal

/-!
# Integer Sobolev norm bounds from uniform C^n control
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Real

lemma lpNorm_bound_two {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → E} {r : ℝ} (hf : MemLp f 2 μ)
    (hb : ∀ᵐ x ∂μ, ‖f x‖ ≤ r) (hr : 0 ≤ r) :
    lpNorm f 2 μ ≤ √(μ.real univ) * r := /-impl-/ by
  rw [← norm2_eq_lpNorm hf.aestronglyMeasurable]
  refine (norm2_mono_ae (memLp_const r) (hb.mono fun _ h => h.trans (le_abs_self _))).trans_eq ?_
  rw [norm2_const, Real.norm_of_nonneg hr]

variable {d n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] {s : Set (X d)} {f : X d → E} {r : ℝ}

/-- Uniform classical jet bounds give Sobolev control at the same order. -/
lemma hNorm_jet (hc : COn n f (interior s)) (hs : volume (interior s) ≠ ⊤)
    (hb : ∀ w : List (Fin d), w.length ≤ n → ∀ x ∈ interior s, ‖pds w f x‖ ≤ r)
    (hr : 0 ≤ r) :
    MemH n f s ∧ hNorm n f s ≤
      √(hWords d n).card * √(volume.real (interior s)) * r := /-impl-/ by
  have : IsFiniteMeasure (volIn s) := isFiniteMeasure_restrict.mpr hs
  have bd (w : List (Fin d)) (hw : w.length ≤ n) :
      ∀ᵐ x ∂volIn s, ‖pds w f x‖ ≤ r :=
    ae_volIn_interior.mono (hb w hw)
  have lp (w : List (Fin d)) (hw : w.length ≤ n) :
      MemLp (pds w f) 2 (volIn s) :=
    MemLp.of_bound ((hc.partials_on (m := 0) (by rwa [zero_add])).continuousOn
      |>.aestronglyMeasurable isOpen_interior.measurableSet) _ (bd w hw)
  have hf := (memH_iff_lp_pds hc).mpr lp
  refine ⟨hf, ?_⟩
  rw [mul_assoc]
  apply hNorm_bound
  intro w hw
  rw [hf.pds_eq hw (hc.lower (by exact_mod_cast hw)), ← measureReal_restrict_apply_univ]
  exact lpNorm_bound_two (lp w hw) (bd w hw) hr

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
