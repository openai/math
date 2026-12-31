module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Wave.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorLorentz
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc

/-! # Basic lemmas on the wave residual -/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Wave

set_option autoImplicit false

public section

open Set Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise

open SmoothBranching.Extensions

variable {P E : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  (W : Wave P E)
  {p q : V 4 → P} {u v : V 4 → E} {x : V 4} {I : Set ℝ}

theorem contDiffAt_metric {n : ℕ∞ω} (hn : n ≤ ∞) (hp : ContDiffAt ℝ n p x)
    (hu : ContDiffAt ℝ n u x) (hd : (p x, u x) ∈ W.dom) :
    ContDiffAt ℝ n (W.metric p u) x :=
  ((W.smooth_g.of_le hn).contDiffAt (W.open_dom.mem_nhds hd)).comp x (hp.prodMk hu)

theorem metric_congr (hp : p =ᶠ[𝓝 x] q) (hu : u =ᶠ[𝓝 x] v) :
    W.metric p u =ᶠ[𝓝 x] W.metric q v :=
  (hp.prodMk hu).fun_comp W.g

theorem perOn_metric (hp : PerOn I p) (hu : PerOn I u) :
    PerOn I (W.metric p u) :=
  (hp.prodMk hu).comp W.g

theorem contDiffAt_resid {n : ℕ∞ω} (hn : n ≤ ∞) (hp : ContDiffAt ℝ n p x)
    (hu : ContDiffAt ℝ (n + 2) u x) (hd : (p x, u x) ∈ W.dom) :
    ContDiffAt ℝ n (W.resid p u) x := by
  have hu' : ContDiffAt ℝ n u x := hu.of_le le_self_add
  have hinv := (W.contDiffAt_metric hn hp hu' hd).matrix_inv (W.sliced _ hd).det_ne
  have hgrad : ContDiffAt ℝ n (grad u) x := hu.grad (by gcongr; norm_num)
  have hF : ContDiffAt ℝ n W.F ((p x, u x), grad u x) :=
    (W.smooth_F.of_le hn).contDiffAt
      ((W.open_dom.prod isOpen_univ).mem_nhds ⟨hd, mem_univ _⟩)
  exact (hinv.wavePrincipal hu le_rfl).sub (hF.comp x ((hp.prodMk hu').prodMk hgrad))

theorem resid_congr (hp : p =ᶠ[𝓝 x] q) (hu : u =ᶠ[𝓝 x] v) :
    W.resid p u =ᶠ[𝓝 x] W.resid q v := by
  filter_upwards [hp, hu.eventuallyEq_nhds] with y hpy huy
  unfold resid metric
  rw [wavePrincipal_congr _ huy, grad_congr huy, hpy, huy.eq_of_nhds]

theorem resid_translate (p : V 4 → P) (u : V 4 → E) (c x : V 4) :
    W.resid (fun y => p (y + c)) (fun y => u (y + c)) x = W.resid p u (x + c) := by
  unfold resid metric
  rw [wavePrincipal_translate, grad_translate]

theorem perOn_resid (hI : IsOpen I) (hp : PerOn I p) (hu : PerOn I u) :
    PerOn I (W.resid p u) := by
  refine PerOn.mk fun x hx n => ?_
  rw [← resid_translate]
  exact (W.resid_congr (hp.eventuallyEq hI hx n) (hu.eventuallyEq hI hx n)).eq_of_nhds

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Wave
