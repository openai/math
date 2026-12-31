module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJac
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future.Conformal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorEinstein
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EmitterCurvatureDefs

/-! # Contract for counting conformally immersible members of a family -/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future

@[expose] public section
set_option autoImplicit false

open scoped ContDiff

/-!
## Charted targets

Besides `Mfd` as a target (covered by taking one global chart to
that same `Mfd`), we allow a second countable, locally connected
target space with metric given on each chart (each chart values
in a choice of `Mfd`; e.g., just Euclidean). Immersion requires the
condition in **every** such chart, over its preimage. This formulation

* does **not** require the target to be Hausdorff;
* does not depend on technical choices about global coordinates like
  a target frame (metric coefficients only required chart-locally);
* does not even require hypotheses relating different charts.

In particular, this covers conformal immersion into any smooth
second-countable Lorentzian four-manifold: one can just take its smooth
charts with the metric coefficients in those charts. As elsewhere we
use universe `Type` for manifolds.
-/

open TopologicalSpace Set

structure Target where
  carrier : Type
  [top : TopologicalSpace carrier]
  [second : SecondCountableTopology carrier]
  [lc : LocallyConnectedSpace carrier]

instance : CoeSort Target Type := ⟨Target.carrier⟩
attribute [instance] Target.top Target.second Target.lc

structure View (N : Target) where
  M : Mfd 4
  chart : OpenPartialHomeomorph N M
  metric : M → Mat 4 4

structure Views (N : Target) where
  cover : Set (View N)
  covers (x : N) : ∃ v ∈ cover, x ∈ v.chart.source

structure Projection (X : Region) (N : Target) (h : Views N) (V : Set N)
    (f : X.M → N) : Prop where
  continuous : ContinuousOn f X.U
  mapsTo : MapsTo f X.U V
  chart (v) : v ∈ h.cover →
    Conformal X.M v.M X.g.mat v.metric (X.U ∩ f ⁻¹' v.chart.source)
      univ (v.chart ∘ f)

def Projects (X : Region) (N : Target) (h : Views N) (V : Set N) : Prop :=
  ∃ f, Projection X N h V f

def Target.global (M : Mfd 4) : Target where
  carrier := M

def View.global (M : Mfd 4) (h : M → Mat 4 4) : View (.global M) :=
  ⟨M, OpenPartialHomeomorph.refl M, h⟩

def Views.global (M : Mfd 4) (h : M → Mat 4 4) : Views (.global M) where
  cover := {View.global M h}
  covers _ := ⟨_, rfl, trivial⟩

theorem projects_global {X : Region} {M : Mfd 4} {h : M → Mat 4 4} {V : Set M} :
    Projects X (.global M) (.global M h) V ↔ Immerses X M h V := by
  constructor
  · rintro ⟨f, p⟩
    have c := p.chart _ rfl
    change Conformal X.M M X.g.mat h (X.U ∩ univ) univ f at c
    rw [inter_univ] at c
    exact ⟨f, { c with mapsTo := p.mapsTo }⟩
  · rintro ⟨f, c⟩
    refine ⟨f, fun x hx => (c.cd x hx).continuousWithinAt, c.mapsTo, ?_⟩
    intro v hv
    obtain rfl : v = View.global M h := hv
    change Conformal X.M M X.g.mat h (X.U ∩ univ) univ f
    rw [inter_univ]
    exact { c with mapsTo := mapsTo_univ .. }

class CountAPI : Prop where
  of_isoEmb {X Y : Region} {N : Target} {h : Views N} {V : Set N} {f : X.M → Y.M} :
    Projects Y N h V → X.IsoEmb Y ∞ f → Projects X N h V
  /-- The immersion-count lemma of the paper. `p i` and `O i` mark a point and an
  open neighborhood; `sep` is the local homothety exclusion. No assumptions on the target
  metric or time orientation needed. -/
  einstein {ι : Type} (Λ : ι → ℝ) (X : ι → Region)
      (vac : ∀ i, (X i).Einstein (Λ i) ∞) (conn : ∀ i, IsPreconnected (X i).U)
      (hk : ∀ i, ∃ x ∈ (X i).U, (X i).g.kretsch x ≠ 8 * Λ i ^ 2 / 3)
      (O : ∀ i, Set (X i).M) (p : ∀ i, (X i).M)
      (ho : ∀ i, IsOpen (O i)) (hs : ∀ i, O i ⊆ (X i).U) (hp : ∀ i, p i ∈ O i)
      (sep : ∀ i j A f c, A ⊆ O i → p i ∈ A →
        Homothety (X i).M (X j).M (X i).g.mat (X j).g.mat A (O j) f c →
        c ^ 2 * Λ j = Λ i → i = j)
      (N : Target) (h : Views N) (V : Set N) : {i | Projects (X i) N h V}.Countable

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future
