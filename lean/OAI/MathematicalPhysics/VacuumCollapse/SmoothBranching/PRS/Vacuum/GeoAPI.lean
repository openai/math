module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum.LogicGoal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum.GeoWard
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gauge.Compact

/-!
# Two-sided geometric transfer

In the raw-vacuum path construction, we need geometric information all
along the path, at uniform test accuracy (on each compact piece). For
example we may want arena geometry at both fronts. We give a criterion
in terms of *weak*, corrected bicharacteristic comparison, even though
the comparison in `Audition` concerns finite-accuracy statistical tests.
Cf. PRS I.J.1 and I.K.1.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum

set_option autoImplicit false
@[expose] public section

open Cyl Ultra

structure Imitates (p : Hy ℕ) (v : Hy Fabric) (g : Fabric) : Prop where
  target : Ev (0 < p ∧ Echo p v ∧ IsCd 5 v ∧ ∀ b, Base (face b v))
  weak (b : Bool) :
    ∃ c : Hy Bichar.Corr,
      Ev (c.shift (shift p) = c ∧ ∀ z, rad (sp z) < 0.14 → c.Regular 4 z) ∧
      ∀ k : Hy ℤ,
        Bichar.Weak uf (fun _ => Bichar.shift (shift k) (gi (face b v)))
          (fun _ => c.shift (shift k))
          (gi (face b g)) {z | rad (sp z) < 0.14}
  metric (j : Hy ℤ) : TendsCOn 0 uf (fun _ => recenter j v) g X

class GeoAPI : Prop where
  transfer :
    ∃ m : ℕ, ∀ (d : ℕ) (K : Set Fabric) (P : ℕ → Fabric → Prop),
      (cdGauge 100).Compact K →
      (∀ g ∈ K, (∀ b, Base (face b g)) ∧ Lit g ∧ Render.IsCSS g ∧ Damping.Damped d g) →
      (∀ g ∈ K, ∀ (p : Hy ℕ) (v : Hy Fabric), Imitates p v g → Ev (P p v)) →
      ∃ M : ℝ, 2 ≤ M ∧ ∀ M' ≥ M, ∀ g ∈ K, ∀ p v,
        0 < p → BaseRaw 100 p v → Audition m M' g v →
        Damping.Damped d v ∧ Hardened v ∧ P p v

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum
