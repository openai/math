module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalRContinuation

/-!
# Maximal continuations: definitions

For V.B(4), we work with the strongly causal extensions of B(3), with the
single-reading property, and state that a subfamily of continuum cardinality can
be retained with pairwise conformally inequivalent maximal enlargements.
Thus the strongly causal spacetimes, horizon crossings, measurements, etc.
are realized *inside* the maximal spacetimes. Strong causality and the
designation of the horizon as Cauchy horizon refer to the extensions
before maximal enlargement.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

@[expose] public section

open Set Filter Topology

namespace Enlargement

/-- Spacetime of the continuation class: connected, level-`J`, vacuum.
No causality hypothesis. -/
structure Solution (Λ : ℝ) (J : ℕ) (S : ST) : Prop where
  regular : S.Regular 40
  op : S.Open
  sc : SecondCountableTopology S.pts
  conn : IsConnected S.pts
  level : S.Level J
  vac : S.Vacuum Λ

/-- A solution with no proper extension (at this level). -/
structure MaximalSolution (Λ : ℝ) (J : ℕ) (S : ST) : Prop extends Solution Λ J S where
  maximal : ∀ (T : ST), Solution Λ J T → ∀ f, S.IsoEmb T f → SurjOn f S.pts T.pts

/-- Admits C² conformal embedding, orientation irrelevant. -/
def EmbedsConformally (S T : ST) : Prop :=
  ∃ f, S.Embedding T.toAtlas 2 f ∧
    ∀ p ∈ S.pts, ∃ c > (0 : ℝ), S.pull T.toAtlas f T.g p = c ^ 2 • S.g p

end Enlargement

open Enlargement

structure MaxEnlargement {S : ST} (Λ : ℝ) (J : ℕ) (e d : Continuation S) : Prop where
  maximal : MaximalSolution Λ J d.T
  iso : S.IsoEmb d.T d.incl
  open_image : RelOpen d.T.pts d.old
  proper : (d.T.pts \ d.old).Nonempty
  factors : ∃ f, e.T.IsoEmb d.T f ∧ d.incl = f ∘ e.incl

/-- One can retain continuum many conformally inequivalent maximal enlargements.
This also includes conformal inequivalence throughout the original family.
We even exclude mutual conformal embeddability (any such embedding for the originals).
Early tidal distinction persists. -/
def CanRetainMaximal {S : ST} (Λ : ℝ) (J : ℕ) (e : Icc (0 : ℝ) 1 → Continuation S) : Prop :=
  Pairwise (fun i j => ¬ EmbedsConformally (e i).T (e j).T) ∧
  ∃ (r : Icc (0 : ℝ) 1 ↪ Icc (0 : ℝ) 1) (d : Icc (0 : ℝ) 1 → Continuation S),
    (∀ i, MaxEnlargement Λ J (e (r i)) (d i)) ∧
    Pairwise (fun i j => ¬ (EmbedsConformally (d i).T (d j).T ∧
      EmbedsConformally (d j).T (d i).T)) ∧
    ∀ (u : S.TanPt) b, u.base ∈ S.pts → EarlyDistinction e u b → EarlyDistinction d u b

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
