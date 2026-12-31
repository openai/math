module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Ideal.Ideal
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Filling
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Collar.Collar

/-!
# The ideal late collar viewed on a centered filling
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Ideal

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix

open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

open SmoothBranching

structure TailAt (ε : ℝ) (b : Slab) (g : Fields) (fill : Filling) (p : V 4) : Prop where
  valid : ValidAt ∞ g.a p
  static : SchwarzAt ε g.a p
  link : 0 ≤ W p → Collar.Link ∞ ε b.past.χ g.R fill.toCap g.a p

lemma Tail.beam {ε t : ℝ} {b : Slab} {g : Fields} {fill : Filling}
    (h : Tail ε t b g) (hg : g.g = fill.g) (ho : g.Ω = fill.Ω)
    {p : V 4} (ht : t < p 0) (hw : W p = 0) :
    ∀ᶠ q in 𝓝 p, TailAt ε b g fill q := by
  have e := h.collar ht hw
  rw [hg, ho] at e
  filter_upwards [e.eventually_nhds] with _ e
  obtain ⟨c, d, r, pos, l, v, s⟩ := e.self_of_nhds
  exact ⟨v, s, fun hw => ⟨⟨c, d, r, pos, fun _ => e.mono fun _ h => ⟨h.1, h.2.2.1⟩⟩,
    (l hw).1, (l hw).2⟩⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Ideal
