module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryRecentre
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tangent.Limits
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ray.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.InnerPort
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Incoming
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallStretch

/-!
# Robust lower scenes

Cf. ADj2 and the perturbative part of ADl.
A sufficient test for lower experiments (unfolded data): one exact
success, including incoming light. From it one has the open set of
regular successes, retaining the lower port. The extra margins (one
order, one unit of precision, light strip width) are convenient for
transferring the readings in a compact region.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Direct

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set ADS.Tangent
open scoped ContDiff Matrix.Norms.Elementwise

/-- Center labeled in enlarged radius `r`. -/
def relabel (X : Universe) (μ : V 3 → X.M) (r : ℝ) : Center X :=
  ⟨r, μ ∘ stretch (1/5) r 1⟩

/-- Test in a single universe. For a list of waveform targets,
with precision k and width c for the incoming experiment. -/
structure LowerScene (E : Experiment) (ts : List E.Test) (R : Scale)
    (O o : Offset) (k : ℕ) (c : ℝ) (X : Universe) (μ : V 3 → X.M) (r : ℝ) : Prop where
  pos : 0 < R.m
  width : 1 ≤ c
  fits : Fits R O o k
  reg : Reg X.M ∞
  mg : X.MG
  fixed : R.Exact X.data
  zone : R.Zone k X.data
  span : X.W.Span μ
  maps : MapsTo μ disk (X.h.chronFuture X.U X.initial)
  time : ∀ θ, 0 < (X.W.rim μ θ).1
  timing : ∀ θ, |(X.W.rim μ θ).1 - R.T| < tol k
  large : (k : ℝ) + 1 < r
  close : ∀ x, rad x ≤ k →
    JetClose k (tol (k+1)) ((relabel X μ r).data R.m) E.data x
  passes : ∀ a ∈ ts, a.Pass (wallTimes X) X.stress R.m o (k+1)
  lit : ∃ K : Set X.M, IsCompact K ∧ K ⊆ X.h.chronFuture X.U X.initial ∧
    Ray.Lit X.W.reverse K μ World.disk (Ray.strip cylRev (o .past) R.m (c-1))

class LowerAPI : Prop where
  secure {E : Experiment} {ts : List E.Test} {R : Scale} {O o : Offset} {k : ℕ} {c : ℝ}
      {X : Universe} {μ : V 3 → X.M} {r : ℝ} (h : LowerScene E ts R O o k c X μ r) :
    ∃ f : Shoe, f.Valid ∧ f.Lower X μ ∧
      ∀ (j : ℕ) (ε : ℝ), 0 < ε →
        ∃ A : Set IData, IData.Open A ∧ X.data ∈ A ∧
          ∀ d ∈ A,
            (∃ (g : Shoe) (Y : Universe) (ν : V 3 → Y.M), g.Valid ∧ f.Close g j ε ∧
              Y.data = d ∧ g.Lower Y ν ∧
              Incoming Y ν (stamp R.m .past (o .past) '' {q | |q.1| ≤ c})) ∧
            (∀ Y : Universe, Y.MG → Y.data = d → R.Comp k Y ∧ E.Hit R O Y o k ts)

open Filter
open scoped Topology

/-- Helper for transferring waveform tests. -/
class CopyStressAPI : Prop where
  stress_germ {M N : Mfd 4} {W : Wall M} {X : Wall N} {k K f U V}
    (hf : W.Copy X k K f) (hw : W.Good k U) (hx : X.Good k V)
    (sub : K ⊆ U) (maps : MapsTo f K V) (hk : 16 ≤ k) {q} (hq : q ∈ W.dom K) :
    W.stress U =ᶠ[𝓝 q] X.stress V

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Direct
