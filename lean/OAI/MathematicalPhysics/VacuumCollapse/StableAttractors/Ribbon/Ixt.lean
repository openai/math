module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LinBasic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Calculus of tube coordinates
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon

set_option autoImplicit false

lemma Span.box_convex (s : Span) (hi : ℝ) : Convex ℝ (s.Box hi) := by
  rintro x ⟨⟨ux, wx⟩, tx⟩ y ⟨⟨uy, wy⟩, ty⟩ u v hu hv e
  exact ⟨⟨abs_le.mpr (convex_Icc _ _ (abs_le.mp ux) (abs_le.mp uy) hu hv e),
    mem_closedBall_zero_iff.mp (convex_closedBall 0 _
      (mem_closedBall_zero_iff.mpr wx) (mem_closedBall_zero_iff.mpr wy) hu hv e)⟩,
    convex_Icc _ _ tx ty hu hv e⟩

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Assemble tube coordinate slots by a continuous linear map. -/
def ixtCLM : F × (Fin 2 → F) × F →L[ℝ] (Fin 4 → F) where
  toFun z := ixt z.1 z.2.1 z.2.2
  map_add' x y := by funext i; fin_cases i <;> rfl
  map_smul' c x := by funext i; fin_cases i <;> rfl
  cont := by
    refine continuous_pi (fun i => ?_)
    fin_cases i
    · exact continuous_fst
    · exact (continuous_apply 0).comp continuous_snd.fst
    · exact (continuous_apply 1).comp continuous_snd.fst
    · exact continuous_snd.snd

variable {F} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞}

lemma contDiff_ixt {u t : E → F} {x : E → Fin 2 → F}
    (hu : ContDiff ℝ n u) (hx : ContDiff ℝ n x) (ht : ContDiff ℝ n t) :
    ContDiff ℝ n (fun z => ixt (u z) (x z) (t z)) :=
  (ixtCLM F).contDiff.comp (hu.prodMk (hx.prodMk ht))

lemma Extensions.HasDerivAt.ixt {u t : ℝ → F} {x : ℝ → Fin 2 → F}
    {du dt : F} {dx : Fin 2 → F} {s : ℝ}
    (hu : HasDerivAt u du s) (hx : HasDerivAt x dx s) (ht : HasDerivAt t dt s) :
    HasDerivAt (fun z => ixt (u z) (x z) (t z)) (ixt du dx dt) s :=
  (ixtCLM F).hasFDerivAt.comp_hasDerivAt s (hu.prodMk (hx.prodMk ht))

lemma contDiff_axisPt : ContDiff ℝ n axisPt :=
  contDiff_ixt contDiff_fst contDiff_const contDiff_snd

lemma axisPt_continuous : Continuous axisPt :=
  (contDiff_axisPt (n := 0)).continuous

lemma ixt_xx (z : X 4) : ixt (z 0) (xx z) (z 3) = z := by
  funext i
  fin_cases i <;> rfl

variable (u : ℝ) (x : X 2) (t : ℝ)

open Extensions

lemma hasDerivAt_ixt_u :
    HasDerivAt (fun s => ixt s x t) (axis (X 4) 0) u := by
  rw [show axis (X 4) 0 = ixt 1 0 0 by funext i; fin_cases i <;> rfl]
  exact (hasDerivAt_id' u).ixt (hasDerivAt_const u x) (hasDerivAt_const u t)

lemma hasDerivAt_ixt_t :
    HasDerivAt (fun s => ixt u x s) (axis (X 4) 3) t := by
  rw [show axis (X 4) 3 = ixt 0 0 1 by funext i; fin_cases i <;> rfl]
  exact (hasDerivAt_const t u).ixt (hasDerivAt_const t x) (hasDerivAt_id' t)

lemma ixt_axis_tx (i : Fin 2) : ixt 0 (axis (X 2) i) 0 = axis (X 4) (tx i) := by
  funext j
  fin_cases i <;> fin_cases j <;> rfl

lemma pd_ixt_tx (i : Fin 2) : pd i (fun y => ixt u y t) x = axis (X 4) (tx i) := by
  change fderiv ℝ (ixtCLM ℝ ∘ fun y => (u, id y, t)) x (axis (X 2) i) = _
  rw [((ixtCLM ℝ).hasFDerivAt.comp x
    ((hasFDerivAt_const u x).prodMk ((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)))).fderiv]
  exact ixt_axis_tx i

lemma hasDerivAt_ixt_tx (i : Fin 2) (s : ℝ) :
    HasDerivAt (fun r : ℝ => ixt u (x + r • axis (X 2) i) t) (axis (X 4) (tx i)) s := by
  rw [← ixt_axis_tx]
  refine (hasDerivAt_const s u).ixt ?_ (hasDerivAt_const s t)
  simpa only [one_smul] using
    ((hasDerivAt_id' s).smul_const (axis (X 2) i)).const_add x

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon
