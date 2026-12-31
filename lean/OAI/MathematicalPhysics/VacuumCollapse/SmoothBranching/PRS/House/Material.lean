module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Weather
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.OutwardExactCoreScribe

/-!
# Chamber coefficients at nearby rough metrics

For the varying-principal-part solver in the exact correction argument.
The metrics under consideration may vary negligibly (to the given budget)
in a single high Sobolev order. We need

* chamber coefficient fields on Cartesian coordinates which stay
  affordable, change negligibly and satisfy Lipschitz estimates;
* precise cancellation of the wave principal part at any such metric
  against the Cartesian principal part. The lower-order error in
  transforming the Hessian has to be estimated in the same spaces.

These are the additional materials for the knit argument that sums out
such lower-order changes by solving with the right principal part.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Ultra Set Function Outward.Exact Cyl
open EAlg WJ
open scoped ContDiff Matrix Matrix.Norms.Elementwise
  FastInstances FastInstances.Normed FastInstances.Elementwise

sb_fix_matrix

local notation "X4" => V 4
local notation "T" => Ten ℝ
local notation "lv" => Budget.level 1

/-- A cost-controlled coefficient and its reaction to negligible metric
perturbations in echo spaces. -/
structure Warp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : Budget) (p : Hy ℕ) (G : Hy Fabric)
    (W : Hy (Fabric → X4 → E)) : Prop where
  low (x : Hy X4) : ‖W G x‖ ≲[lv] 1
  cost (s : ℕ) : W G ≲g[B, room p univ s] 1
  shift {s : ℕ} {g : Hy Fabric} : 4 ≤ s → SmallMove B p G s g →
    W g ≲g[B, room p univ s] 1
  tiny {s : ℕ} {g : Hy Fabric} : 4 ≤ s → SmallMove B p G s g →
    W g - W G ≺₀g[B, room p univ s] 1
  lip {s : ℕ} {g h : Hy Fabric} {a : Hy ℝ} :
    4 ≤ s → SmallMove B p G s g → SmallMove B p G s h →
    g - h ≲g[B, room p univ s] a → W g - W h ≲g[B, room p univ s] a

namespace Desk

structure Material (D : Desk) (B : Budget) (G : Hy Fabric) : Prop where
  film : D.Film B G
  echo : Ev (Echo D.p G)
  warm {s : ℕ} {g : Hy Fabric} : 4 ≤ s → SmallMove B D.p G s g → D.Warm g
  L (b : Bool) : Warp B D.p G (fun g => thread b (outL b g))
  M (b : Bool) : Warp B D.p G (fun g => thread b (outM b g))
  Linv (b : Bool) : Warp B D.p G (fun g => thread b (fun y => (outL b g y)⁻¹))
  Minv (b : Bool) : Warp B D.p G (fun g => thread b (fun y => (outM b g y)⁻¹))
  A (b : Bool) : Warp B D.p G (fun g => thread b (outA b g))
  /-- Conjugate varying principal parts; discrepancy in Hessian is of order one.
  Note `(j2 ...).2` is a Hessian in chamber variables with no weights. -/
  lower (b : Bool) {j : ℕ} {h : Hy Fabric} {a : Hy ℝ} :
    8 ≤ j → h ≲g[B, room D.p (zone b 0.13) (j + 1)] a →
    ∃ r : Hy (X4 → Hess T), r ≲g[B, room D.p (zone b 0.13) j] a ∧
    Ev (∀ g : Fabric, support (bandPrin g h) ⊆ zone b 0.13 ∧
      (outSlice g → ∀ y : X4, rad (sp y) ≤ 0.138 →
        (outL b G y * (outL b g y)⁻¹ * outM b g y) *ᵥ bandPrin g h (putAt b y) =
        -boxJet (outA b g y)
          ((j2 (fun z => outL b G z *ᵥ h (putAt b z)) y).2 - r (putAt b y))))

end Desk

class MaterialAPI : Prop where
  material {D : Desk} {B : Budget} {G : Hy Fabric} :
    D.RawOK → D.Film B G → Ev (Echo D.p G) → D.Material B G

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House
