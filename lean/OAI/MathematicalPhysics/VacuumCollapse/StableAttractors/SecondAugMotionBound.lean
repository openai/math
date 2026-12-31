module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.Jump
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSafe
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcXSym -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff

-- internal

/-!
# Symbol cost of moving-chart variation
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Gauge

section
variable {G : Gauge} {k : ℕ∞} {R w : ℋ ℝ}

/-- Symbol cost for a smooth tangent map over a lower-cost safe base. -/
theorem Gauge.Drift.iso_tangent
    {E F H ι : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [Axes H ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] {p : E → F} {s : Set E} {t : ℋ H} {a b : ℋ (H → E)}
    (ha : G.Drift k a t 1 1)
    (reg : COn ⊤ p s) (hs : G.Safe s (a t)) (hL : G.Dom (1 : ℋ ℝ) R)
    (hb : G.Sym k b t (fun _ => R) w) :
    G.Sym k (fun t => fderiv ℝ p (a t) (b t)) t (fun _ => R) w := /-impl-/ by
  have d : COn k (fderiv ℝ p) s :=
    fun _ hz => (reg _ hz).fderiv_c le_top
  simpa using (((ha.smooth d hs).cost fun _ => hL).eval hb)

end

namespace Aug.Play

open Filter Cyl Source

variable {c : Config} {p : ℋ (Play c)} {x : ℋ (Run c ℝ)}
  {G : Gauge} {k : ℕ∞} {R w : ℋ ℝ} {z : ℋ (X 4)}

/-- Chart displacement has the same symbol bound as the slot variation,
at unit or higher cost, provided the background pose has unit cost
and stays safe. The chart does not need to be tested within a tube. -/
theorem displace_cost (hR : G.Dom (1 : ℋ ℝ) R)
    (hp : G.Sym k p.pose (z 0) 1 1)
    (hs : G.Safe {a : Pose c | a.Valid} (p.pose (z 0)))
    (hx : G.Sym k x.slots (z 0) (fun _ => R) w) :
    G.Sym k (p.displace x) z (fun _ => R) w := /-impl-/ by
  have i : G.Drift k id z 1 1 := Drift.id
  have pose := hp.comp (x := z) (i.apply 0).fits_one
  have tail : G.Drift k X.tail z 1 1 := Drift.pi fun j => i.apply j.succ
  have v := pose.drift.prodMk tail
  by_cases h : Ev (X.tail z ∈ Metric.closedBall focus 0.04)
  · -- Nearby: safety gives a symbolic bound on the derivative kernel.
    have t : G.Fits k (fun y => y 0) z (fun _ => R) (fun _ => R) :=
      Fits.id.coord 0
    have e := v.iso_tangent (p := Function.uncurry Pose.fwd)
      (fun _ ha => Pose.Valid.smooth_fwd ha.1 _)
      (hs.prod (Safe.of_compact (isCompact_closedBall ..) h)) hR
      ((hx.comp (x := z) t).fst.fst.prodMk Sym.zero)
    exact Sym.zero.xcons e

  -- Far out, the forward map is locally the second projection.
  apply Sym.zero.congr
  evt [Ev.not_iff.mpr h, hs.mem, v.uc.continuous] with h vp cp
  have e : Function.uncurry Pose.fwd =ᶠ[nhds (p.pose (z 0), X.tail z)] Prod.snd := by
    have o := Pose.isOpen_valid.mem_nhds vp
    have r := Metric.isClosed_closedBall.isOpen_compl.mem_nhds h
    filter_upwards [continuous_fst.continuousAt.eventually o,
      continuous_snd.continuousAt.eventually r] with y vy hy
    apply vy.fwd_support
    exact le_of_not_ge (by simpa [Metric.mem_closedBall, dist_eq_norm] using hy)
  filter_upwards [cp.eventually (e.fderiv (𝕜 := ℝ))] with y ey
  dsimp only [Function.comp_apply, id] at ey
  rw [displace, ey, hasFDerivAt_snd.fderiv]
  exact X.cons_zero_zero

end Aug.Play

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
