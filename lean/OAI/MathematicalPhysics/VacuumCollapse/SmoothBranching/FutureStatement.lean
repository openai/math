module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalDev
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.CausalPassage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EmitterCurvatureDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FutureComparison

/-!
# The possible futures

Theorem A(4); also used in C, where one uses just the smooth panels of the horizon
(take the passage trimmed to such panels). See the manuscript § “Distinguishing
smooth futures of the same past”.

Clocks here use launch time 0 throughout: thus the post-crossing observation interval
is `(T, T+δ)`, where `T` is the finite future endpoint of the observer's lifetime
in the development. In particular, for observers crossing in the given passage
and in these maximal extensions, crossing time is the same there and here.
The open full-measure sets of observers may always be intersected.

Here we don't ask for the stronger parameterized Hilbert cube or joint jet
prescriptions; see `Future.Full`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
@[expose] public section
noncomputable section

open Filter Set
open scoped ContDiff Topology

variable {N : Mfd 4}

namespace Future

/-- Unit rest axis at one instant. -/
def Rest (g : Lor N) (p : Tangent N) (v : V 4) : Prop :=
  bil (g.mat p.base) p.vec v = 0 ∧ bil (g.mat p.base) v v = 1

/-- One parallel unit rest axis along an observer. -/
def Axis (X : Region) (p : Tangent X.M) (e : ℝ → V 4) : Prop :=
  X.M.ParallelOn X.g.mat (X.g.pos X.U p) e (X.g.life X.U p) ∧
    ∀ t ∈ X.g.life X.U p, Rest X.g (X.g.flow X.U p t) (e t)

/-- Scalar tidal reading W(v,e,v,e). In vacuum, Weyl is Riemann. -/
def reading (X : Region) (p : Tangent X.M) (e : ℝ → V 4) (t : ℝ) : ℝ :=
  let v := X.g.flow X.U p t
  X.M.riemannApply X.g.mat v.base v.vec (e t) v.vec (e t)

/-- Continuation (from transported launch `q`) crosses a smooth null panel bounding
the marked image of M. No global causality or no-reentry condition on X. -/
structure Crossing (g : Lor N) (M : Set N) (p : Tangent N) (T δ : ℝ)
    (X : Region) (mark : N → X.M) (q : Tangent X.M) : Prop where
  lives : Icc 0 (T + δ) ⊆ X.g.life X.U q
  unit : ∀ t ∈ X.g.life X.U q, X.g.UnitTime (X.g.flow X.U q t)
  before : ∀ t ∈ Ico 0 T, X.g.flow X.U q t = tangentMap N X.M mark (g.flow M p t)
  exit : X.g.pos X.U q T ∉ mark '' M
  panel : ∃ H ⊆ X.U, X.g.Panels (mark '' M) H ∧ X.g.pos X.U q T ∈ H
  after : ∀ t ∈ Ioc T (T + δ), X.g.pos X.U q t ∉ closure (mark '' M)
  axis : ∃ e, Axis X q e
  through : ∀ t ∈ X.g.life X.U q, ∀ v, Rest X.g (X.g.flow X.U q t) v →
    ∃ e, Axis X q e ∧ e t = v

/-- Each observer gets one common window for distinguishing all the extensions.
Even for *independently* chosen parallel axes, readings agree only on a locally
finite subset of that open interval (every point has a punctured neighborhood of
disagreement). -/
def Observation (g : Lor N) (M : Set N) (p : Tangent N)
    (X : (ℕ → Bool) → Region) (mark : ∀ i, N → (X i).M) : Prop :=
  let T := sSup (g.life M p)
  let q i := tangentMap N (X i).M (mark i) p
  0 < T ∧ Ico 0 T ⊆ g.life M p ∧ T ∉ g.life M p ∧
    ∃ δ > 0, (∀ i, Crossing g M p T δ (X i) (mark i) (q i)) ∧
      ∀ i j, i ≠ j → ∀ e e', Axis (X i) (q i) e → Axis (X j) (q j) e' →
        ∀ t ∈ Ioo T (T + δ), ∀ᶠ s in 𝓝[≠] t,
          reading (X i) (q i) e s ≠ reading (X j) (q j) e' s

end Future

open Future

/-- Continuum many pairwise conformally inequivalent maximal smooth vacuum extensions
of M, with countability for immersion and one-axis tidal distinction. -/
def FutureConclusion (g : Lor N) (M : Set N) (launch : Initial → Tangent N) : Prop :=
  ∃ (X : (ℕ → Bool) → Region) (mark : ∀ i, N → (X i).M),
    (∀ i, (X i).Vacuum ∞ ∧ (X i).IsMaximal ∧
      g.IsoEmb (X i).g ∞ M (X i).U (mark i) ∧ mark i '' M ≠ (X i).U) ∧
    Pairwise (fun i j => ¬ Mutual (X i) (X j)) ∧
    Sparse X ∧
    ∃ S, Typical S ∧ ∀ l ∈ S, Observation g M (launch l) X mark

class FutureTheorem : Prop where
  futures {N : Mfd 4} {g : Lor N} {M : Set N} {σ : V 3 → N} {P H : Set N} :
    g.Dev M σ → g.Passage ∞ M σ P H → g.Panels M H →
    (∃ x ∈ M, g.kretsch x ≠ 0) → FutureConclusion g M (g.launch σ)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
