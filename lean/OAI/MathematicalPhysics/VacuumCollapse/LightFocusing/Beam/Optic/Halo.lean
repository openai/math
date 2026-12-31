module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic.Step
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.FreqBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX

/-!
# Tools for the short-step interface
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic

open scoped Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
sb_fix_matrix

@[expose] public section
noncomputable section
open SmoothBranching
open scoped SmoothBranching.Ultra.Grow

open Set Filter SmoothBranching.Ultra SmoothBranching.Stat
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

open SmoothBranching.Stat.Freq (N)

lemma near_sub {E : Type*} [NormedAddCommGroup E] {p : E} {x y : Hy E}
    (hx : Near (𝓝 p) x) (h : ‖y - x‖ ≺ 1) : Near (𝓝 p) y := by
  refine hx.trans_dist (near_zero_iff.mpr ?_)
  simpa only [dist_eq_norm, norm_sub_rev] using h

lemma near_finite {E : Type*} [NormedAddCommGroup E] {p : E} {x : Hy E}
    (hx : Near (𝓝 p) x) : ‖x‖ ≲ 1 := by
  obtain ⟨C, hC, e⟩ := hx.bounded
  refine ⟨C, hC, ?_⟩
  filter_upwards [e] with i h
  simpa using h.le

lemma band_bound {t : Hy ℝ} (ht : Ev (t ∈ band)) : t ≲ 1 :=
  .of_le ht.left ht.right

lemma band_zero : (0 : ℝ) ∈ band := left_mem_Icc.mpr zero_le_one
lemma band_one : (1 : ℝ) ∈ band := right_mem_Icc.mpr zero_le_one
lemma ev_band_zero : Ev ((0 : ℝ) ∈ band) := .of_forall band_zero
lemma ev_band_one : Ev ((1 : ℝ) ∈ band) := .of_forall band_one

variable {U : Set (V 3)} {x y : Hy X}

lemma Halo.mem (h : Halo U x) (ho : IsOpen U) : Ev (x ∈ plank U) := by
  obtain ⟨p, hp, xp⟩ := h.near
  exact h.time.and (xp.open (ho.preimage continuous_sp) hp.2)

lemma Halo.finite (h : Halo U x) : ‖x‖ ≲ 1 := by
  obtain ⟨p, -, xp⟩ := h.near
  exact near_finite xp

lemma Halo.congr (h : Halo U x) (he : Ev (x = y)) : Halo U y := by
  obtain ⟨p, hp, xp⟩ := h.near
  refine ⟨?_, p, hp, xp.congr he⟩
  filter_upwards [he, h.time] with i e ht
  rwa [← e]

lemma Halo.nearby (h : Halo U x) (hy : Ev (y 0 ∈ band)) (he : ‖y - x‖ ≺ 1) :
    Halo U y := by
  obtain ⟨p, hp, xp⟩ := h.near
  exact ⟨hy, p, hp, near_sub xp he⟩

lemma Halo.offset {w : Hy X} (h : Halo U x) (hw : Ev (w 0 = 0)) (he : ‖w‖ ≺ 1) :
    Halo U (x + w) := by
  apply h.nearby
  · filter_upwards [hw, h.time] with i hw ht
    simpa only [Pi.add_apply, hw, add_zero] using ht
  · simpa using he

lemma Halo.segment {v : Hy X} {t : Hy ℝ} (h : Halo U x)
    (he : Ev ((x + v) 0 ∈ band)) (hv : ‖v‖ ≺ 1) (ht : Ev (t ∈ band)) :
    Halo U (x + t • v) := by
  apply h.nearby
  · filter_upwards [h.time, he, ht] with i hx he ht
    simpa only [Pi.add_apply, Pi.smul_apply, add_sub_cancel_left] using
      (convex_Icc (𝕜 := ℝ) 0 1).add_smul_sub_mem hx he ht
  · simp only [add_sub_cancel_left]
    vgrow [band_bound ht, hv]

variable [Freq]

namespace Short

variable {d b : Hy ℝ}

lemma tiny (h : Short d) : d ≺ₛ 1 := by
  ugrow [h.upper, Freq.huge.pos, Freq.large]

lemma small (h : Short d) : d ≺ 1 := by
  ugrow [h.tiny]

lemma sq (h : Short d) : d^2 ≺ₛ N⁻¹ := by
  ugrow [h.upper, Freq.huge.pos, Freq.large]

lemma nz (h : Short d) : Ev (d ≠ 0) := h.lower.nz

lemma of_same (h : Short d) (he : b ≐ₛ d) : Short b :=
  ⟨h.lower.trans_bound he.2, he.1.trans h.upper⟩

end Short

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic
