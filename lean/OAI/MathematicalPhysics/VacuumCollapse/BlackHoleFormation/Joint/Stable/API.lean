module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Split.RecutSplit
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Recut.Test
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Data.LaunchVac
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances

/-!
# Compact evolution around a fixed development

Stability tool for recutting and distinguishing developments (§21).

Given a temporal threaded splitting chart, every compact piece of the chart persists (with its
marking on the initial slice) under smooth local perturbation of the data: there are charts
on a neighborhood of the piece, embedded in the new MG, with smoothly convergent metrics.
Here are two useful forms:
* sequential, globalized diagonally;
* for a smooth family, with local Lipschitz control in parameter through every derivative
  on any prescribed compact window.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Stable

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching
open scoped Extensions.Matrix

open Set Filter
open scoped ContDiff Topology SmoothBranching.FastInstances
open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

/-- A marked chart. -/
structure Book (X : Mission) (U : Set (V 4)) (h : V 4 → Mat 4 4) (f : V 4 → X.M) : Prop where
  reg : (Lor.ofSlice h).Regular ∞ U
  iso : (Lor.ofSlice h).IsoEmb X.g ∞ U X.U f
  mark : ∀ x, tx 0 x ∈ U → f (tx 0 x) = X.σ x
  sliced : ∀ x ∈ U, Sliced (h x)

class API : Prop where
  /-- Data on an admissible slice are smooth vacuum. -/
  vac {X : Mission} (hx : X.Valid) : X.data.SmoothVac

  /-- On the base global splitting, the usual ofSlice time orientation is correct. -/
  whole {X : Mission} (hx : X.Valid) (p : Split X.g X.U X.σ) :
    Book X univ p.lor.mat p.e

  /-- Sequential stability, with charts and marking persisting through each
  fixed compact. -/
  frames {X : Mission} (hx : X.Valid) (p : Split X.g X.U X.σ)
    {Y : ℕ → Mission} (hy : ∀ᶠ n in atTop, (Y n).Valid)
    (ht : TendsCOn ∞ atTop (fun n => (Y n).data) X.data univ) :
    ∃ f k, Recut.Frames X p.e p.lor.mat Y f k (tx 0)

  /-- Stability for smooth vacuum families through the datum. -/
  family {X : Mission} (hx : X.Valid) (p : Split X.g X.U X.σ)
    {K : Set (V 4)} (hK : IsCompact K)
    {n : ℕ} {S : Set (V n)} (ho : IsOpen S)
    {d : V n → Data} (hd : ContDiffOn ℝ ∞ (Function.uncurry d) (S ×ˢ univ))
    (hv : ∀ a ∈ S, (d a).SmoothVac)
    {a₀ : V n} (ha : a₀ ∈ S) (he : d a₀ = X.data) :
    ∃ (U : Set (V 4)) (L : Set (V n)) (g : V n → V 4 → Mat 4 4),
      IsOpen U ∧ K ⊆ U ∧ IsOpen L ∧ a₀ ∈ L ∧ L ⊆ S ∧
      EqOn (g a₀) p.lor.mat U ∧
      (∀ j, LocallyLipschitzOn (L ×ˢ U) fun z => iteratedFDeriv ℝ j (g z.1) z.2) ∧
      ∀ a ∈ L, ∀ Y : Mission, Y.Valid → Y.data = d a → ∃ f, Book Y U (g a) f

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Stable
