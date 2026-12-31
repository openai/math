module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.ClipAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Pitch.Coda

/-!
# Silent proposal

The pitch estimates are all unchanged; we specify a silent solver kit
and track silence through the tile formulas.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Clip

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Ultra Render Render.High Stat Stat.D Cyl Micro
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix
open scoped Render.ModuleShortcut

open Stat.D.Pitch Stat.Chart Render.High.Chart Filter

section

theorem lay_silent (w : ℕ) {z : Tiles} (hz : ∀ᶠ j in atTop, z j = 0) :
    Silent (lay (γ w) z) := by
  obtain ⟨j, hj⟩ := eventually_atTop.mp hz
  have h := (mask_γ w).annular
  obtain ⟨K,hK,-,hs⟩ := (mask_γ w).annular
  obtain ⟨R,hR⟩ := hK.bddAbove_image continuous_rad.continuousOn
  refine ⟨2^j * R + 1, fun x hx => ?_⟩
  rw [lay_apply, patchSum_apply]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hb : rad (dy (-i) x) ≤ R := hR ⟨_, hs ((mem_patchAt h).mp hi), rfl⟩
  have ht : j ≤ i := by
    by_contra! hji
    apply not_le_of_gt (lt_of_lt_of_le (lt_add_one _) hx)
    calc
      rad x = (2:ℝ)^i * rad (dy (-i) x) := by rw [← rad_dy, dy_dy_neg]
      _ ≤ _ := mul_le_mul (zpow_right_mono₀ (by norm_num) hji.le) hb
        (rad_nonneg _) (by positivity)
  simp only [hj i ht, map_zero, Pi.zero_apply]

theorem propose_silent (P : Pack) (n : ℝ) (t : D.Tune) (a : Pitch.Act)
    (hs : SilentKit a.d P.toKit) {f : Tensor} (hf : Silent f) :
    SilentY (P.propose n t a (f,0)) := by
  have h := hs.low f hf
  have hz : ∀ᶠ j in atTop, P.tiles n t a (f,0) j = 0 := hs.high _ f hf
  have hc := P.cap_eq n t a (f,0)
  simp only [map_zero, sub_zero] at hc
  refine ⟨?_, ?_, hc.symm ▸ h.cap, ?_, ?_⟩
  all_goals rw [Pack.propose_eq]
  · refine h.h.add (lay_silent _ ?_)
    filter_upwards [hz] with j hj
    change lpLow _ (P.tiles _ _ _ _ _) = 0
    rw [hj, map_zero]
  · refine lay_silent _ ?_
    filter_upwards [hz] with j hj
    change P.tiles _ _ _ _ _ - lpLow _ (P.tiles _ _ _ _ _) = 0
    rw [hj, map_zero, sub_self]
  · exact h.gauge
  · exact h.launch

theorem plan_silent (P : Pack) (n : ℝ) (t : D.Tune) (C : Calendar)
    (hs : ∀ d ∈ C.K, SilentKit d P.toKit) :
    SilentPlan C (P.plan n t) :=
  fun _ hd _ _ _ hf => propose_silent P n t _ (hs _ hd) hf

open Stat.D.Corr

theorem api [DilationAPI] [TorBoxAPI] [Gravity.API]
    [QTAPI] [ParaAPI] [TraceAPI] [CheckAPI] :
    ClipAPI where
  clip {_ _ op C t} hc ht ho h := by
    obtain ⟨st,-⟩ := Stencil.exists_narrow 4 zero_lt_one
    obtain ⟨Q,hQ,h⟩ := (hc.old'.map₂ ho (fun C op Q =>
        Q.cfg.stencil = st ∧ kitLaw op C t Q ∧ ∀ d ∈ C.K, SilentKit d Q)).ev_exists.mp (by
      filter_upwards [h, hc.budget t.k] with _ h hk
      exact h st _ (levels_ok ht hk) (by simp [levels]))
    obtain ⟨V,hV⟩ := arrange (L := op) hc ht (fun _ h => pitch h hc ht)
      hQ ⟨st,h.mono fun h => h.1⟩ (h.mono fun h => h.2.1)
    refine ⟨_, _, hV.ready, ?_⟩
    exact h.mono fun h => plan_silent ⟨Q,V⟩ _ _ _ h.2.2

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Cone.Clip.api

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Clip
