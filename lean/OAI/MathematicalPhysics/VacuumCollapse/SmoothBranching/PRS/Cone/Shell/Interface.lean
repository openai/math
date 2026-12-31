module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.DCloseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Weight.CenterWeight

/-!
# Solving inside: interfaces

Cf. the *inner* cap of PRS I.I.4 and the vacuum solve of V.D.
We work on the infinite cylinder (spacetime punctured at zero);
the right end is to match an imprinted periodic solution asymptotically,
while to the left we solve for a correction of high vanishing order.
Here are some of the requirements and products for that solve:

* A background operator with weight. In the region where the
  weight can differ from 1 the macro metric is taken to be constant.
  Moreover, here we use the *unweighted* gas variation; the gas will
  be inactive so far to the left.
* A wave family, as in the periodic solve, identically quiet to
  the left. There will additionally be a matching hypothesis on
  its right tail.
* The reduced equation in physical variables, and ability to
  solve along short rays of requests.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Shell

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Ultra Cyl Stat Stat.D Render
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix
open scoped Render.ModuleShortcut

local notation "N" => Freq.N

abbrev Op := Core → Ctrl → Force

/-- The operator seen at a macro datum. Metric perturbation and gauge command
in conjugated variables. Its output is normalized too. -/
structure HatchOp (d : Core) (Ω : Weight) (r : ℝ) (op : Op) : Prop where
  pos : 0 < r
  flat : ∃ v, ∀ x, x ≠ 0 → rad x ≤ 2*r → d.g x = v
  proper : Ω.Proper
  near (x : V 4) : r ≤ rad x → Ω x = 1
  equation (c : Ctrl) : (ctrlC (gasMode 2) 8).mem c →
    op d c = (Ω.val⁻¹ • (gravLin d.g (Ω.val • c.1.1) +
      gaugeZ d.block (gaugeC d.block (Ω.val • c.1.1) - Ω.val • c.2.2)) -
      Gas.dStressSeed d.1 c.1, 0)

/-- Statistical wave as function of the Picard unknown. -/
structure Surface [Freq] (l : Hy ℕ) (t : Stat.D.Tune) (d : Hy Core)
    (X : Hy (Y → Tensor)) (r : Hy ℝ) : Prop where
  polynomial : ∃ k : ℕ, Ev (LinePoly k X)
  quiet : Ev (∀ y x, rad x ≤ 2*r → X y x = 0)
  fade {y : Hy Y} : BudgetY (Calendar.one l d) t d bottomLevel y → LineFade (X y)
  yields {y : Hy Y} : BudgetY (Calendar.one l d) t d bottomLevel y →
    ∃ a a₀ : Hy Tensor,
      Yield d t.ag t.δ (cropFreq N t.beta) (crop (cropFreq N t.beta) y) (X y) a a₀

structure Snapshot (d : Core) (Ω : Weight) (f h : Tensor) (v : VField) : Prop where
  metric : (cdGauge densityLevel).mem h
  gauge : (cdGauge densityLevel).mem v
  equation : grav (d.g + Ω.val • h) + gaugeZ d.block (Ω.val • v) = Ω.val • f

/-- Solved to high order, with a secant estimate at low order. -/
structure Prospect (k : ℕ) (d : Core) (Ω : Weight) (h : Tensor) (v : VField) : Prop where
  high : (cdGauge k).mem h
  zero : Snapshot d Ω 0 h v
  secant (f : Tensor) : (cdGauge auxLevel).mem f →
    ∃ ε : ℝ, 0 < ε ∧ ∃ B : ℝ, 0 < B ∧ ∀ s ∈ Set.Ioc 0 ε,
      ∃ h' v', Snapshot d Ω (s • f) h' v' ∧
        cdGauge densityLevel (h'-h) (B*s) ∧ cdGauge densityLevel (v'-v) (B*s)

/-- Vanishing to the right. -/
def Fade0 {n : ℕ} {E : Type*} [TopologicalSpace E] [Zero E] (f : V n → E) : Prop :=
  Filter.Tendsto f (Filter.comap rad Filter.atTop) (nhds 0)

theorem one_solo {l : Hy ℕ} {d : Hy Core}
    (hc : Calendar.Good (Calendar.one l d)) : Ev (Calendar.Solo l d) := by
  rcases hc.support with hc | hc
  · exact hc.1.mono fun h => (lt_irrefl (0 : ℕ) h.hp).elim
  · filter_upwards [hc] with _ h
    obtain ⟨a,hk,ha⟩ := h.solo
    have he : d = a := Set.singleton_injective hk
    exact he.symm ▸ ha

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Shell
