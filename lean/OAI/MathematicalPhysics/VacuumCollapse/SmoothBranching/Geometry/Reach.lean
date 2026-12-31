module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.TubeDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPath

/-!
# Flight time and trapped rays

Across Xd1.2 (I-chamber), Xg1.3 (E-chamber), Ac2.2 (the E chamber with a
closed horizon), finite bounds for ray lifetime have to give finite
bounds for causal curves. Here we treat this step, and also a
consequence of pin trapping and availability of nearby clear metrics
in the case of Xg: attraction, as needed for our treatment with escape
functions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set Filter Lor Bichar
open scoped Topology

/-- Approximation by untrapped metrics and trapping only at a designated pin. -/
structure Pinned (g : Met) (a b P : ℝ) (pin : ℝ → V 4) : Prop where
  unique : ∀ t e, (∀ u, Through g (shell a b) t e u) → tx t e.1 = pin t
  clear : ∃ m : ℕ → Met,
    (∀ x ∈ shell a b, Tendsto (fun z => Cone.ofSlice (m z.1 z.2))
      (atTop ×ˢ 𝓝 x) (𝓝 (Cone.ofSlice (g x)))) ∧
    ∀ n, Setup (m n) a b ∧ Function.Periodic (m n) (tx P 0) ∧
      ∀ t e, ¬ ∀ u, Through (m n) (shell a b) t e u

class ReachAPI : Prop where
  /-- If there is enough time behind a point, there is a past-trapped ray. -/
  past {g a b} (s : Setup g a b) {x : V 4}
      (h : ∀ D, ∃ y, (ofSlice g).Causal (shell a b) y x ∧ D ≤ x 0 - y 0) :
    ∃ p, rad p = 1 ∧ ∀ t ≤ x 0, Through g (shell a b) (x 0) (sp x, p) t

  /-- Similarly forward, assuming the center cannot be reached. -/
  future {g a b} (s : Setup g a b) {x : V 4}
      (h : ∀ D, ∃ y, (ofSlice g).Causal (shell a b) x y ∧ D ≤ y 0 - x 0)
      (hpos : ∀ y, (ofSlice g).Causal (shell a b) x y → 0 < rad (sp y)) :
    ∃ p, rad p = 1 ∧ ∀ t ≥ x 0, Through g (shell a b) (x 0) (sp x, p) t

  compactPast {g a b} (s : Setup g a b) {L : Set (V 4)} (hc : IsCompact L)
      (h : ∀ y ∈ L, ∃ D, ∀ x, (ofSlice g).Causal (shell a b) x y → y 0 - x 0 ≤ D) :
    ∃ D, ∀ y ∈ L, ∀ x, (ofSlice g).Causal (shell a b) x y → y 0 - x 0 ≤ D

  compactFuture {g a b} (s : Setup g a b) {L : Set (V 4)} (hc : IsCompact L)
      (h : ∀ x ∈ L, ∃ D, ∀ y, (ofSlice g).Causal (shell a b) x y → y 0 - x 0 ≤ D) :
    ∃ D, ∀ x ∈ L, ∀ y, (ofSlice g).Causal (shell a b) x y → y 0 - x 0 ≤ D

  /-- Uniform flight time when there is no trapped ray. -/
  flight {g a b} (s : Setup g a b) {P : ℝ} (hP : 0 < P)
      (per : Function.Periodic g (tx P 0))
      (clear : ∀ t e, ¬ ∀ u, Through g (shell a b) t e u) :
    ∃ T, ∀ x y, (ofSlice g).Causal (shell a b) x y → y 0 - x 0 ≤ T

  prompt {g a b} (s : Setup g a b) {x y : V 4}
      (h : (ofSlice g).Causal (shell a b) x y)
      (nc : ¬ (ofSlice g).Chron (shell a b) x y) :
    ∃ p, rad p = 1 ∧ Through g (shell a b) (y 0) (sp y, p) (x 0) ∧
      (ray g (y 0) (sp y, p) (x 0)).1 = sp x

  attract {g a b} (s : Setup g a b) {P : ℝ} (hP : 0 < P)
      (per : Function.Periodic g (tx P 0))
      {pin : ℝ → V 4} (hc : Continuous pin) (pp : ∀ t, pin (t + P) = pin t + tx P 0)
      (pinning : Pinned g a b P pin)
      {p : ℝ → V 4} (hp : (ofSlice g).CausalOn p univ)
      (ht : ∀ t, p t 0 = t) (mem : ∀ t, p t ∈ shell a b) :
    Tendsto (fun t => dist (p t) (pin t)) atTop (𝓝 0)

namespace Tube
export ReachAPI (past future compactPast compactFuture flight prompt attract)
end Tube

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry
