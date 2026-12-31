module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Spec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsMetricBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances

/-!
# Passing the vacuum equation to the limit
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

set_option autoImplicit false
@[expose] public section
noncomputable section
open SmoothBranching SmoothBranching.Extensions
open scoped Extensions.Matrix

open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
sb_fix_matrix

variable {z : V 4} {m : V 4 → Mat 4 4}

lemma det_physical (hx : 0 < x z) (hd : (m z).det ≠ 0) :
    (physical m z).det ≠ 0 := by
  rw [physical, Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (pow_ne_zero _ hx.ne'))) hd

lemma vacuum_limit {ι : Type*} {l : Filter ι} [l.NeBot] {g : ι → V 4 → Mat 4 4}
    (hx : x z ∈ Ioo 0 2) (hd : (m z).det ≠ 0)
    (ht : TendsCAt 2 l g m z)
    (hs : ∀ᶠ i in l, (g i z).IsSymm)
    (hv : ∀ᶠ i in l, Coord.ricci (physical (g i)) z = 0) :
    (m z).IsSymm ∧ Coord.ricci (physical m) z = 0 := by
  constructor
  · have hp := ht.tendsto_apply tendsto_const_nhds
    exact tendsto_nhds_unique
      (((continuous_id.matrix_transpose.tendsto _).comp hp).congr' hs) hp
  have hp : TendsCAt 2 l (fun i => physical (g i)) (physical m) z :=
    (((contDiffAt_x hx.2).pow 2).inv
      (pow_ne_zero _ hx.1.ne')).tendsCAt.smul ht
  have hr := hp.riemannUp (show (0:ℕ∞ω) + 2 ≤ 2 by rw [zero_add])
    (det_physical hx.1 hd)
  have hc : TendsCAt 0 l (fun i => Coord.ricci (physical (g i)))
      (Coord.ricci (physical m)) z :=
    .pi fun a => .pi fun b => .sum (s := Finset.univ) fun i _ =>
      (((hr.apply i).apply a).apply i).apply b
  exact tendsto_nhds_unique ((hc.tendsto_apply tendsto_const_nhds).congr' hv) tendsto_const_nhds

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr
