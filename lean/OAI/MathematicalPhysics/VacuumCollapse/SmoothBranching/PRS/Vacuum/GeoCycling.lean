module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum.LogicGoal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SphereRide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Kernel.KernelBright
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.GeometryAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Rowing.Trial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.SpherePureStress
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchSliceDataAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Cut

/-!
# Riding through raw stations

The kernel criterion with slow cycles of background metrics. The corrected
flow comparison comes with local Killing witnesses at all scales; we also
keep covariance under periods, which may be shorter than the (necessarily
long) comparison period.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum

set_option autoImplicit false
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Ultra Sphere Geometry Cyl Coord Real
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

public theorem cycling [EAlg.GeometryAPI] [Kernel.API] [Kernel.LocalBrightAPI] [KillingAPI] :
    ∃ m : ℕ, ∀ {n k : ℕ} {M : Hy ℝ} {p q : Hy ℕ} {f v : Hy Fabric} {w : ℝ → Fabric},
      60 ≤ n → k + 6 ≤ n → Near Filter.atTop M →
      Looping (shift p) (shift q) →
      Ev (Goal n m p M f v) → Ev (Echo p f ∧ IsCd n f) →
      (∀ u, Base (w u)) → (∀ u, w (-u) = w u) →
      (∀ {a : Hy ℝ} {u}, Tick (shift q) a u →
        TendsCOn n uf (fun _ => Bichar.dilate (exp a) f) (w u) X) →
      ∃ c : Hy Bichar.Corr, Ride k p v f c w q ∧
        Ev (∀ j : ℕ, Echo j f → Echo j v → c.dilate (exp (shift j)) = c) ∧
        ∀ {a : Hy ℝ} {u}, Tick (shift q) a u →
          ∀ {x r}, 0 < r → Metric.closedBall x r ⊆ X → ricci (met (w u)) x ≠ 0 →
          Ev (NoHomothety (met (Bichar.dilate (exp a) v)) (Metric.ball x r)) := by
  obtain ⟨m, hb⟩ := Kernel.localBright
  refine ⟨max Kernel.order m, ?_⟩
  intro n k M p q f v w hn hk hM hp hgoal hf hw he ht
  have hv := hgoal.mono Goal.base
  have ha := hgoal.mono Goal.audition
  unfold Audition at ha
  obtain ⟨s, hs⟩ := ev_exists.mp ha
  have h : Rowing.Trial n s M p q f v w := by
    refine ⟨hp, ⟨hn, hs.mono (fun h => ⟨h.1.mono (le_max_left ..), h.2.1⟩), hM, ?_⟩, hw, he, ht⟩
    filter_upwards [hs, hf, hv] with _ hs hf hv
    exact ⟨hf.1, hv.echo, hf.2, hv.cd, hv.good, fun a => hs.2.2.2 _ (exp_pos a)⟩
  refine ⟨_, h.ride hk, ?_, ?_⟩
  · apply Ev.of_forall
    intro _ j hf hv
    rw [Rowing.corr_zoom, Rowing.zoom_shift, Rowing.zoom_shift]
    exact congrArg₂ (Rowing.corr s) (funext hf) (funext hv)
  · intro a u ht x r
    have hst : Kernel.Stat m X (met (w u)) (met (Rowing.zoom a f)) (met (Rowing.zoom a v)) s rad :=
      { h.attempt.stat (h.base _) (h.follows ht) with good := hs.mono fun h => h.1.mono (le_max_right ..) }
    refine hb hst ?_
    have h2 : (2 : WithTop ENat) ≤ n := by exact_mod_cast (le_trans (by decide : 2 ≤ 60) hn)
    intro y hy
    filter_upwards [hv, Rowing.inX hy] with _ hv hy
    have hy' : exp a • y ∈ Render.region 2 :=
      Render.region_two.symm ▸ smul_ne_zero (exp_pos _).ne' hy
    change ricci (fun z => met v (exp a • z)) _ = 0
    rw [ricci_comp_smul, hv.vac.ricci hv.good (hv.cd.of_le h2) hy', smul_zero]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum
