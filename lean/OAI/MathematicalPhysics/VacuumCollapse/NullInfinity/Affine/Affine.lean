module

public import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Affine.Statement
import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Affine.First
import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Affine.Second

/-!
# Paper II.A

Assemble `time_remaining`. See also `Affine.Statement`.

The transport estimate initializes tracking at physical affine time
zero along the launches. We choose the per-shot constant k so that
the initial rate is the ratio b and the scaled initial velocity
is the launch velocity divided by b. The resulting scaled initial velocity
is N + o(√y), just as needed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Affine

set_option autoImplicit false

noncomputable section

open SmoothBranching

open Set Filter
open scoped Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {S : Scene}

open scoped SmoothBranching.Assembly.Main

def Arrival.shot (a : Arrival S) (W : ℝ → V 4) (t : ℝ) : Shot S :=
  ⟨a.launch W t, a.height t / √(a.ratio W t)⟩

lemma Ready.starts {a : Arrival S} {W} {bStar} (h : Ready a W bStar) :
    Starts a.collar bStar (map (a.shot W) atTop) := by
  let z := a.shot W
  let b := a.ratio W
  have ray (t) : (z t).ray 0 = a.launch W t := S.g.flow_zero _ _
  have x (t) : (z t).x a.start 0 = a.x t := congrArg _ (ray t)
  have ev : ∀ᶠ t in atTop, (z t).Here a.start 0 ∧
      (z t).r a.start 0 = b t ∧
      (z t).d a.start 0 =
        (b t)⁻¹ • a.start.deviation (a.x t) (a.w W t) (b t) := by
    filter_upwards [a.height_pos, a.mem_final, a.source_final,
      h.ratio.eventually_const_lt h.positive] with t hk ht src hb
    have base : (z t).path 0 = a.η t := S.g.pos_zero S.U (z t).l
    have r : (z t).r a.start 0 = b t := by
      rw [Shot.r, x]
      change (a.height t / (a.height t / √(b t))) ^ 2 = b t
      rw [div_div_cancel₀ hk.ne', Real.sq_sqrt hb.le]
    refine ⟨⟨div_pos hk (Real.sqrt_pos_of_pos hb), h.toTest.light ht,
      S.regular.lives_zero (a.start.source src), base ▸ src⟩, r, ?_⟩
    have v : (z t).v a.start 0 = (b t)⁻¹ • a.w W t := by
      change ((z t).r a.start 0)⁻¹ • a.start.vec ((z t).ray 0) = _
      rw [r, ray]
    rw [Shot.d, x, v]
    unfold Patch.deviation Patch.dev
    rw [one_smul, smul_comm (b t)⁻¹, smul_sub (b t)⁻¹, inv_smul_smul₀ hb.ne']
  have eq : tau S bStar 0 = 0 := mul_zero _
  have dom : tau S bStar 0 ∈ a.start.dom := by rw [eq]; exact a.dom
  refine ⟨h.positive, a.start, a.mem, dom, Tracks.of dom (eventually_map.mpr
    (ev.mono fun _ e => e.1)) ?_ ?_ ?_⟩
  · rw [Patch.aim, eq, tendsto_map'_iff]
    exact a.x_lim.congr (fun t => (x t).symm)
  · rw [tendsto_map'_iff]
    exact h.ratio.congr' (ev.mono fun _ e => e.2.1.symm)
  · rw [tendsto_map'_iff]
    have lim := (h.ratio.inv₀ h.positive.ne').smul h.deviation
    rw [smul_zero] at lim
    exact lim.congr' (ev.mono fun _ e => e.2.2.symm)

/-- Theorem II.A (see `TimeRemaining` for statement). -/
public theorem time_remaining : TimeRemaining := by
  intro S a
  refine ⟨a.complete, a.v_lim, a.exists_parallel, ?_⟩
  intro W t
  obtain ⟨bStar, h⟩ := t.ready
  exact ⟨fun _ => t.light, bStar, h.positive, h.ratio, h.velocity,
    tendsto_map'_iff.mp h.starts.limit⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Affine
