module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewSat
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.Plot
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotBall
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotPd -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewRegular

-- internal

/-!
# Power balls of fields and plots

Bridge for a bare (unweighted) view. A power-ball plot is pointwise a
plot. On a regular domain in a fixed cap, the converse also holds for
ball structure at any order; use the observer criterion with renewal
from values.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View

set_option autoImplicit false
noncomputable section

public section

variable {K : Scale} {E F ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι] [Finite ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {d : View K E} {x : ℝ} {n : ℕ} {m : PlotKind} {f : ℋ (ℝ → E → F)}

omit [Finite ι] in
lemma of_ball_plot (hf : (d.ball F n x).Plot m f) (hd : d.bare = d) : d.Plot m f := /-impl-/ by
  intro y hy
  refine PowerBall.Plot.normed (hf.map (b := 0) (LinearMap.proj y) ?_)
  intro g hg
  have hb : d.bare.Bd 0 g := hd.symm ▸ View.Band.bd hg
  exact bd_bare.mp hb y hy

lemma Plot.ball_n (hf : d.Plot m f) (n : ℕ) (hd : d.bare = d) (hs : Sat d.has)
    (hr : d.Reg x) (hm : ∀ t : ℋ ℝ, K.PlotDom m t → d.Cap x (f t)) :
    (d.ball F n x).Plot m f := /-impl-/ by
  refine PowerBall.plot_of_observer hs (fun y => LinearMap.proj y) ?_
    (fun t ht => ball_modt.mpr (hm t ht)) hf
  intro b
  refine ⟨b - n * max x 0, ?_⟩
  intro g hg hh
  have hb : d.Bd (b - n * max x 0) g := by
    rw [← hd]
    exact bd_bare.mpr hh
  change d.Band n x b g
  simpa only [Nat.sub_zero, sub_add_cancel] using (hr.renew_bd (ball_modt.mp hg) hb).trade n

omit [Finite ι] in
lemma ball_handles : (d.ball F n x).HandlesPCoeff := /-impl-/
  fun _ _ _ h _ => Band.pcoeff h _

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View
