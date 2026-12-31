module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Distinguish.Bridge
public import OAI.MathematicalPhysics.VacuumCollapse.VIJointInsertDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalDev

/-!
Distinguishing inserted families for VI §21 (`thm:comparison`, Part 3).
In addition to given donors, uses one reserved port (`B none`) for
a high-dimensional curvature marker. The returned smooth family
can be restricted to any open d-ball.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Distinguish

set_option autoImplicit false

open SmoothBranching
open Set Filter
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology

/-- No local conformal immersion at that slice label (C¹ via `BridgeAPI.smooth`),
regardless of markings and time orientations. -/
def Excludes (c : V 3) (d e : Data) : Prop :=
  ∀ {M N : Mfd 4} {g : Lor M} {h : Lor N} {U : Set M} {W : Set N}
    {σ : V 3 → M} {τ : V 3 → N},
    g.MG U σ → g.data σ = d → h.MG W τ → h.data τ = e →
    ∀ {S : Set M}, σ c ∈ S → S ⊆ U → ∀ f, ¬ Future.Conformal M N g.mat h.mat S W f

class API : Prop where
  select {w : Data} {K : Set (V 3)} {ι : Type} {B : Option ι → Ball} {n : ℕ} {ε : ℝ}
    (hw : w.SmoothVac) (hp : Insert.Ports w K B n ε)
    (v : ι → Data) (hv : ∀ i, Insert.Donor (B (some i)) n ε (v i)) (d : ℕ) :
    ∃ u : V d → Data,
      ContDiff ℝ ∞ (Function.uncurry u) ∧
      ∀ x, Insert.Over w K (u x) ∧
        (∀ i, EqOn (u x) (v i) (B (some i)).closed) ∧
        Excludes (B none).c (u x) w ∧
        ∀ y, x ≠ y → Excludes (B none).c (u x) (u y)

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Distinguish
