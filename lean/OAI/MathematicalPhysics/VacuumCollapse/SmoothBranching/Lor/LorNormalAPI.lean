module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPath
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorGeoDefs
public import Mathlib.LinearAlgebra.Ray

/-!
# Causality and geodesics

In a convex normal neighborhood (`Normal`), the exponential maps the future
cone onto the causal future. The world function has differential given by the
logarithm map and provides local time functions. More generally, without any
global causality assumption:

* a nonconstant causal curve with initial point and without chronological shortcuts
  is a (possibly paused) reparametrization of a null geodesic (`Regular.null_param`);
* two causal geodesic segments without a shortcut cannot form a corner
  (`Regular.no_corner`).

These are the standard local-to-global results used, in particular, to justify
that first arrivals give null geodesics.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set
open scoped ContDiff Matrix

/-- Signed half squared geodesic separation on a convex normal neighborhood;
negative for chronologically related pairs. -/
def world {M : Mfd 4} (g : Lor M) (U : Set M) (x y : M) : ℝ :=
  g.normSq (g.log U x y) / 2

class NormalAPI : Prop where
  world_comm {M : Mfd 4} {g : Lor M} {U : Set M} (hn : g.Normal U)
      {x y : M} (hx : x ∈ U) (hy : y ∈ U) :
      g.world U x y = g.world U y x
  world_cdAt {M : Mfd 4} {g : Lor M} {U : Set M} (hn : g.Normal U)
      {x y : M} (hx : x ∈ U) (hy : y ∈ U) :
      CdAt M line 1 (fun z ↦ g.world U z y) x
  world_smooth {M : Mfd 4} {g : Lor M} {U : Set M} (hn : g.Normal U)
      {k : ℕ∞ω} (hg : g.Regular (k + 1) U) (hk : 1 ≤ k) (hk' : k ≤ ∞)
      {x y : M} (hx : x ∈ U) (hy : y ∈ U) :
      CdAt M line k (fun z ↦ g.world U z y) x
  world_jac {M : Mfd 4} {g : Lor M} {U : Set M} (hn : g.Normal U)
      {x y : M} (hx : x ∈ U) (hy : y ∈ U) (v : V 4) :
      (jac M line (fun z ↦ g.world U z y) x *ᵥ v) 0 =
        -bil (g.mat x) (g.log U x y).vec v
  causal_iff {M : Mfd 4} {g : Lor M} {U : Set M} (hn : g.Normal U)
      {x y : M} (hx : x ∈ U) (hy : y ∈ U) :
      g.Causal U x y ↔ g.IsCausal (g.log U x y)
  chron_iff {M : Mfd 4} {g : Lor M} {U : Set M} (hn : g.Normal U)
      {x y : M} (hx : x ∈ U) (hy : y ∈ U) :
      g.Chron U x y ↔ g.Time (g.log U x y)
  world_neg_iff {M : Mfd 4} {g : Lor M} {U : Set M} (hn : g.Normal U)
      {x y : M} (h : g.Causal U x y) :
      g.world U x y < 0 ↔ g.Chron U x y
  world_temporal {M : Mfd 4} {g : Lor M} {U : Set M} (hn : g.Normal U)
      {x y : M} (h : g.Chron U x y) :
      g.TemporalAt (fun z ↦ g.world U z y) x
  world_strict {M : Mfd 4} {g : Lor M} {U : Set M} (hn : g.Normal U)
      {x y z : M} (hxz : g.Causal U x z) (hzy : g.Chron U z y) (hne : x ≠ z) :
      g.world U x y < g.world U z y
  log_collinear {M : Mfd 4} {g : Lor M} {U : Set M} (hn : g.Normal U)
      {x y z : M} (hxy : g.Causal U x y) (hyz : g.Causal U y z)
      (hnc : ¬ g.Chron U x z) (hne : x ≠ y) :
      ∃ r ≥ (1 : ℝ), (g.log U x z).vec = r • (g.log U x y).vec
  causal_induction {M : Mfd 4} {g : Lor M} {U : Set M} (hg : g.Regular 2 U)
      (R : M → M → Prop)
      (trans : ∀ {x y z}, R x y → R y z → R x z)
      (edge : ∀ p, g.IsCausal p → g.Lives U p 1 → R p.base (g.exp U p))
      {x y : M} (h : g.Causal U x y) : R x y
  chron_induction {M : Mfd 4} {g : Lor M} {U : Set M} (hg : g.Regular 2 U)
      (R : M → M → Prop)
      (trans : ∀ {x y z}, R x y → R y z → R x z)
      (edge : ∀ p, g.Time p → g.Lives U p 1 → R p.base (g.exp U p))
      {x y : M} (h : g.Chron U x y) : R x y
  no_corner {M : Mfd 4} {g : Lor M} {U : Set M} (hg : g.Regular 2 U)
      {p q : Tangent M} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
      (hp : g.IsCausal p) (hq : g.IsCausal q)
      (hp' : g.Lives U p a) (hq' : g.Lives U q b)
      (he : g.pos U p a = q.base)
      (h : ¬ g.Chron U p.base (g.pos U q b)) :
      SameRay ℝ (g.flow U p a).vec q.vec
  exists_null {M : Mfd 4} {g : Lor M} {U : Set M} (hg : g.Regular 2 U)
      {x y : M} (h : g.Causal U x y) (hnc : ¬ g.Chron U x y) (hne : x ≠ y) :
      ∃ v, v ≠ 0 ∧ g.causal x v ∧ bil (g.mat x) v v = 0 ∧
        g.Lives U ⟨x, v⟩ 1 ∧ g.exp U ⟨x, v⟩ = y
  null_param {M : Mfd 4} {g : Lor M} {U : Set M} (hg : g.Regular 2 U)
      {I : Set ℝ} {a : ℝ} {γ : ℝ → M}
      (hI : I.OrdConnected) (ha : IsLeast I a)
      (hc : g.CausalOn γ I) (hm : MapsTo γ I U)
      (hnc : ∀ t ∈ I, ¬ g.Chron U (γ a) (γ t))
      (hne : ∃ t ∈ I, γ a ≠ γ t) :
      ∃ (p : Tangent M) (s : ℝ → ℝ), p.base = γ a ∧
        p.vec ≠ 0 ∧ g.IsCausal p ∧ g.normSq p = 0 ∧
        s a = 0 ∧ ContinuousOn s I ∧ MonotoneOn s I ∧
        ∀ t ∈ I, g.Lives U p (s t) ∧ g.pos U p (s t) = γ t

namespace Normal
export NormalAPI (
  world_comm world_cdAt world_smooth world_jac causal_iff chron_iff world_neg_iff world_temporal
  world_strict log_collinear)
end Normal

namespace Regular
export NormalAPI (
  causal_induction chron_induction no_corner exists_null null_param)
end Regular

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor
