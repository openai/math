module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Carve.GasAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Chart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Sharp

/-!
# Exponential locality

Comparison used for stitching together statistical recipes on log-radius
windows. The retarded gas solver is not strictly local, but for this comparison
we can allow errors smaller than any inverse polynomial in the frequency.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Carve

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Ultra Cyl Set Render Render.Gas
open scoped ContDiff Topology Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open Stat

def InReef (d : Hy Seed) : Prop :=
  ∃ S : Hy (Set Seed), Std 2 S ∧ (∀ k : ℕ, Ev (Reef k S)) ∧ Ev (d ∈ S)

structure FogNear [Freq] (L R : Hy ℝ) (d d' : Hy Seed) : Prop where
  metric (x : Hy (V 4)) : Ev (x ≠ 0) → Ev (|ell x - L| ≤ R) → Tiny ‖d.1 x - d'.1 x‖
  launch (y p : Hy (V 3)) : Ev (y ≠ 0) → Ev (|ell y - L| ≤ R) → Tiny (d.2 y p - d'.2 y p)

structure FogDir [Freq] (e : Hy Seed) : Prop where
  cost : e ≲g[poly, srcG 1 8] 1
  reg : CReg e.1

class FogTheory : Prop where
  stress [Freq] [Later] {x : Hy (V 4)} (hx : Ev (x ≠ 0)) {R : Hy ℝ}
    (hp : Ev (0 < R)) (hR : Real.log Freq.N ≺[sharp] R)
    {d d' : Hy Seed} (hd : InReef d) (hd' : InReef d') (h : FogNear (ell x) R d d') :
    Tiny ‖stressSeed d x - stressSeed d' x‖
  d_stress [Freq] [Later] {x : Hy (V 4)} (hx : Ev (x ≠ 0)) {R : Hy ℝ}
    (hp : Ev (0 < R)) (hR : Real.log Freq.N ≺[sharp] R)
    {d d' : Hy Seed} (hd : InReef d) (hd' : InReef d') (h : FogNear (ell x) R d d')
    {e e' : Hy Seed} (he : FogDir e) (he' : FogDir e') (heq : FogNear (ell x) R e e') :
    Tiny ‖dStressSeed d e x - dStressSeed d' e' x‖

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Carve
