module

public import OAI.NumberTheory.Langlands.AG.Higher.Ordinary
public import OAI.NumberTheory.Langlands.AG.Twist
public import OAI.NumberTheory.Langlands.AG.Gr.FreeRep
public import OAI.NumberTheory.Langlands.AG.Gr.Perfection
public import OAI.NumberTheory.Langlands.AG.OrbitSpace
public import OAI.NumberTheory.Langlands.AG.ChartedDefs

/-!
# Support on a basic locus

Spell out a property of an action using ordinary models and a free
linear approximation. Uses perfections and the same Chow groups as
the manuscript (over the ordinary model of a free quotient). Models
are part of the formulation, with existence required and all choices
allowed.

Approximation notation: `Q.U` invariant open in representation of
dimension `Q.dim`, with quotient `Q.B`. `Q.High N`: complement has
codimension at least N.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Higher
open _root_.CategoryTheory Space

open Gr

variable {k : Type} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] [IsAlgClosed k]
    {X G : Space k} [Gr G]

/-- A closed invariant subvariety. Closed subset specified topologically,
stability imposed only on k-points (over alg. closed k). -/
structure Stable (a : Ac G X) (s : Set X.Pt) : Prop where
  closed : IsClosed s
  stable (g : G.BasePts) (x : X.BasePts) :
    ratPt x ∈ s → ratPt (a.act g x) ∈ s

/-- Associated bundle of X over B with the perfected torsor U. -/
structure Twist (a : Ac (G.perfection p) X) (Q : FreeRep G) where
  T : Space k
  [zar : Zariski T]
  base : T ⟶ Q.B.perfection p
  proj : Q.U.perfection p ×ₛ X ⟶ T
  proof : (Q.a.perfection p).IsTwist a (Q.π.perfection p) base proj

attribute [instance] Twist.zar

/-- An ordinary model of z₀ ↪ z. -/
structure Pair (Y : Space k) (z₀ z : Set Y.Pt) where
  W₀ : Space k
  W : Space k
  [qp₀ : QP W₀]
  [qp : QP W]
  incl : W₀ ⟶ W
  showIn : W.perfection p ⟶ Y
  incl_closed : ClosedImm incl
  show_closed : ClosedImm showIn
  range : Set.range (ptMap showIn) = z
  range₀ : Set.range (ptMap (incl.perfection p ≫ showIn)) = z₀

attribute [instance] Pair.qp₀ Pair.qp

variable {p}

namespace Twist
variable {a : Ac (G.perfection p) X} {Q : FreeRep G} (R : Twist p a Q)

/-- The corresponding locus for a subspace. -/
def locus (s : Set X.Pt) : Set R.T.Pt := ptMap R.proj '' (ptMap prod.snd ⁻¹' s)

abbrev chart (s₀ s : Set X.Pt) := Pair p R.T (R.locus s₀) (R.locus s)

end Twist

variable (p)

/-- Support up to the indicated orbit bound, in X with basic locus b.
Write g for dimension of actor G; m for minimum orbit dimension on nonbasic. -/
structure Supports (B : Book k) (a : Ac (G.perfection p) X)
    (b : Set X.Pt) (g : ℕ) (m : ℤ) : Prop where
  actor : dim G = g
  variety : PerfectQP X
  bounded : ∃ d, dim X ≤ dimBound d
  basic : Stable a b
  approximates (N : ℤ) : ∃ Q : FreeRep G, Q.High N
  twist (Q : FreeRep G) : Nonempty (Twist p a Q)
  models {Q : FreeRep G} (R : Twist p a Q) {Z} (h : Stable a Z) :
    PerfectQP R.T ∧ IsClosed (R.locus Z) ∧
    ptMap R.proj ⁻¹' (R.locus Z) = ptMap prod.snd ⁻¹' Z ∧
    Nonempty (R.chart (Z ∩ b) Z)
  supported {Z} (h : Stable a Z) (d : ℤ) (hd : dimSet Z ≤ dimBound d)
      (i : ℤ) (t : ℕ) (ht : i+t < m)
      (Q : FreeRep G) (high : Q.High (d - i + 1))
      (R : Twist p a Q) (W : R.chart (Z ∩ b) Z) :
    B.Equi W.incl (i + Q.dim - g) t
