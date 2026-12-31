module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Mode
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Chest
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.State.SolveSpeed

/-!
# Families of compact slabs

`Tank` records some geometric choices common to the family of slabs:
the starting time, the upper depth bound and the cuts at past null infinity.
We use stability at this same choice. In these interfaces we retain high
finite regularity jointly in the finite pulse parameters.

The start face is fixed across these parameters, even under perturbation by
an additive news offset from our open set (but can change with the offset!).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter AP AP.Scri
open scoped ContDiff Topology

structure Tank where
  a : ℝ
  W : ℝ → ℝ
  L : Tilt

structure Inlet where
  /-- ψ₄ on the incoming v-face, as a function of w and frame. -/
  left : Beam
  bill : Q → Bill

structure Inlet.Good (i : Inlet) (k : ℕ) : Prop where
  cd {p : Sky} : p.1 ∈ Icc 0 2 → p.2 ≠ 0 → ContDiffAt ℝ k i.left p
  spin : Weight 2 i.left
  cash : Cash i.bill

namespace Tank

def box (T : Tank) (Z : ℝ) : Box :=
  ⟨T.a, Z, 0, T.W⟩

variable (T : Tank) (k : ℕ) (Z : ℝ) (i : Inlet) (c : Param → Chest)

/-- Extra family regularity for a solution through a margin. -/
structure LoadAt (B : Box) (z : Param) : Prop where
  good : B.Good

  slab : (c z).OnBox k B T.L
  top_bound {v} : v ∈ Icc B.lo B.hi → B.top v < 2
  top_speed {p} : p ∈ B.set → p.w = B.top p.v →
    deriv B.top p.v < ((c z).u p).speed p.w (lapse T.L p)
  u_joint {p} : p ∈ B.set →
    ContDiffAt ℝ k (fun y : Param × Pt => (c y.1).u y.2) (z,p)
  S_joint {p : Sky} : T.a ≤ p.1 → p.2 ≠ 0 →
    ContDiffAt ℝ ∞ (fun y : Param × Sky => (c y.1).S y.2) (z,p)
  tail_joint {p : Sky} : p.1 ∈ Icc 0 1 → p.2 ≠ 0 →
    ContDiffAt ℝ ∞ (fun y : Param × Sky => tail (c y.1).S y.2) (z,p)
  left {p} : p ∈ B.axis → ((c z).u p).ψ 4 = i.left (p.w, p.u)
  bottom {p} : p ∈ B.base →
    (c z).u p = broadcast 1 T.L (c z).S T.a i.bill (p.v, p.u)

/-- A successful family, enjoying some fixed margins for stability. -/
structure Runs : Prop where
  neg : T.a < 0
  flat_start : T.L =ᶠ[𝓝 T.a] level
  flat_end : EqOn T.L level (Ioi 0)
  width {v} : v ∈ Icc 0.01 Z → 0.65 ≤ T.W v
  loads : ∃ δ > 0, ∀ r ∈ Icc 0 δ, ∀ᶠ z in 𝓝ˢ params, T.LoadAt k i c ((T.box Z).grow r) z

end Tank

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse
