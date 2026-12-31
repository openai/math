module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.ModelPort

/-!
# Spatial-end model: results on the news side

These interfaces concern upgrading the incoming radiation realization to a
model-asymptotics realization, given results on homogeneous models. Cf.
CLK NP/NE. We take a post-hoc route: solving first with persistence, then
matching a model on the basis of the boundary charges and propagating
divided-Weyl control; also adjusting both rest frame and gauge after
evolution.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter Set
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open Cartan News Ultra

/-- The news evolution. -/
class PersistAPI : Prop where
  solve {r : Rig} {k : Reference} {f : Hy News} :
    r.Good → k.Valid r → Almost k.f f →
      ∃ (A : Hy Conn) (ε : Hy ℝ) (I : Hy (V 4 → V 6)), RecoveryIn r A ε ∧ Ev (Seal r k f A I)

/-- Recover the divided Weyl field with boundary asymptotics dictated
by the charges. -/
class CottonAPI : Prop where
  etched {r : Rig} {k : Reference} {o : Rose} {f : News} {c : Charge}
      {A : Conn} {I : V 4 → V 6} :
    Latitude r k o → Tint f c → Seal r k f A I →
    ∃ D, Division r A I D ∧ Etched o c D

/-- Remainder estimates to all orders in spatial annuli of scale d⁻¹. -/
def Stitched (b : Blueprint) (e : Data) : Prop :=
  let z := e - Plane.data b.m b.T
  ∀ (d : Hy ℝ) (x : Hy (V 3)), Ev (0 < d) → d ≺ 1 → rad x ≐ 1 →
    AllJetAt .base (d ^ (1.6 : ℝ)) (fun v => z.h (d⁻¹ • v)) x ∧
    AllJetAt .base (d ^ (2.6 : ℝ)) (fun v => z.k (d⁻¹ • v)) x

/-- Upgraded data recovery, given models of matching charges with
small boosts. -/
class MarkAPI : Prop where
  recover {r : Rig} {k : Reference} {o : Rose} {f : Hy News} {A : Hy Conn} {ε : Hy ℝ}
      {I : Hy (V 4 → V 6)} {b : Hy Blueprint} {c : Hy Charge} {j : ℕ} {u : Set Data} :
    Latitude r k o → Ev (Tint f c) → RecoveryIn r A ε → Ev (Seal r k f A I) →
    Ev (b.Valid o c) → (‖b.B - 1‖ ≺ 1) →
    WideOpen j u → r.data ∈ u →
    Ev (∃ e ∈ u, Stitched b e ∧
      ∀ ⦃N : Mfd 4⦄ ⦃g : Lor N⦄ ⦃M : Set N⦄ ⦃σ : V 3 → N⦄,
        g.MG M σ → g.data σ = e → g.Retarded M f)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt
