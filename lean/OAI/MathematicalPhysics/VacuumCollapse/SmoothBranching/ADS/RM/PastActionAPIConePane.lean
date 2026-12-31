module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PastActionAPIConeAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BaseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyAPI

/-!
# Time cutoffs preserve narrow cones

Exact spectral property needed for wave fields on the windows used for
leakage and front estimates (ADS Y). The small angular loss is controlled
by the spectral width of the time cutoff.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

@[expose] public section

noncomputable section

open Micro

variable {x y : Wave} {w d : ℝ}

section
variable [Period]

open Classical in
def sliceCone (w : ℝ) (k : ℤ) : SOp WaveIx WaveIx :=
  sp fun s n => if coneOK w s k n then 1 else 0

theorem coneOK.shift_time {s l n} (h : coneOK w s l n)
    (hn : 1 ≤ n) {k} (hk : |tau k - tau l| ≤ d) :
    coneOK (w + d) s k n := by
  have h₁ : |s.val * tau k - s.val * tau l| ≤ d := by
    rw [← mul_sub, abs_mul, Sense.abs_val, one_mul]
    exact hk
  have h₂ : d ≤ d * n :=
    le_mul_of_one_le_right ((abs_nonneg _).trans hk) (by exact_mod_cast hn)
  rw [coneOK, add_mul, add_comm]
  exact (abs_sub_le _ _ _).trans (add_le_add (h₁.trans h₂) h)

end

variable [JointAPI] [BaseAPI]

section
variable [Period]

theorem fiber_coneCut (w k) (x : Wave) :
    fiber k (coneCut w x) = sliceCone w k (fiber k x) := by
  rw [coneCut, spectralCut, csp]
  exact fiber_fiberOp (.of_rowFin (by rw [sp_eq]; apply rowFin_jointDegree))

theorem InCone.slice_out (hx : InCone w x) {k l} (hk : |tau k - tau l| ≤ d) :
    sliceCone (w + d) k (fiber l x) = fiber l x := by
  have hm : sliceCone (w + d) k ⊚ sliceCone w l = sliceCone w l := by
    unfold sliceCone
    rw [sp_eq, sp_eq, jointDegree_mul]
    apply jointDegree_congr
    intro s m n _
    by_cases h : coneOK w s l (waveFreq m n)
    · rw [ite_eq_left h, ite_eq_left (h.shift_time (one_le_waveFreq ..) hk), one_mul]
    · rw [ite_eq_right h, mul_zero]
  have hr : (sliceCone (w + d) k).RowFin := by
    rw [sliceCone, sp_eq]
    apply rowFin_jointDegree
  rw [← hx.fixed, fiber_coneCut, ← hr.mul_ap, hm]

theorem InCone.of_fibers (hx : InCone w x)
    (h : ∀ k, ∃ (s : Finset ℤ) (c : ℤ → ℂ),
      (∀ l ∈ s, |tau k - tau l| ≤ d) ∧ fiber k y = ∑ l ∈ s, c l • fiber l x) :
    InCone (w + d) y := by
  apply fiber_ext
  intro k
  obtain ⟨s, c, hk, eq⟩ := h k
  rw [fiber_coneCut, eq, map_sum]
  exact Finset.sum_congr rfl fun l hl => by rw [map_smul, hx.slice_out (hk l hl)]

end

theorem fiber_projectTT (k) (x : Wave) :
    fiber k (projectTT x) = sprojectTT (fiber k x) := by
  rw [projectTT]
  exact fiber_fiberOp (.of_rowFin (by rw [sprojectTT]; apply rowFin_jointDegree))

theorem IsTT.of_fibers (hx : IsTT x)
    (h : ∀ k, ∃ (s : Finset ℤ) (c : ℤ → ℂ), fiber k y = ∑ l ∈ s, c l • fiber l x) :
    IsTT y := by
  apply fiber_ext
  intro k
  obtain ⟨s, c, eq⟩ := h k
  rw [fiber_projectTT, eq, map_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [map_smul, ← fiber_projectTT, hx.fixed]

open Years
variable [GalaxyAPI]

theorem InCone.map_narrow [Period] (hx : InCone w x) {f T} (h : NarrowShutter f T) :
    InCone (w + 1e-7) (T _ x) := by
  apply hx.of_fibers
  intro k
  obtain ⟨s, c, bd, eq⟩ := h.fiber k
  exact ⟨s, c, bd, eq x⟩

theorem IsTT.map_narrow [Period] (hx : IsTT x) {f T} (h : NarrowShutter f T) :
    IsTT (T _ x) := by
  apply hx.of_fibers
  intro k
  obtain ⟨s, c, _, eq⟩ := h.fiber k
  exact ⟨s, c, eq x⟩

theorem InCone.map_film [Period] (hx : InCone w x) (i) :
    InCone (w + 1e-7) (film i x) :=
  hx.map_narrow (film_narrow i)

theorem IsTT.map_film [Period] (hx : IsTT x) (i) :
    IsTT (film i x) :=
  hx.map_narrow (film_narrow i)

theorem InCone.map_pane [Period] (hx : InCone w x) (i) :
    InCone (w + 1e-7) (pane i x) :=
  hx.map_narrow (pane_narrow i)

theorem IsTT.map_pane [Period] (hx : IsTT x) (i) :
    IsTT (pane i x) :=
  hx.map_narrow (pane_narrow i)

theorem InCone.map_Wide [Request] [Design] [Moment] (hx : InCone w x) (i) :
    InCone (w + 1e-7) (Wide i x) :=
  hx.map_narrow (Wide_narrow i)

theorem IsTT.map_Wide [Request] [Design] [Moment] (hx : IsTT x) (i) :
    IsTT (Wide i x) :=
  hx.map_narrow (Wide_narrow i)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
