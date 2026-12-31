module

public import OAI.NumberTheory.Langlands.AR.Hom.HomStationary
public import OAI.NumberTheory.Langlands.PanelRule

/-!
# Passive towers

A "passive" transition adds a spectator axis supporting the Gaussian
panel algebra. Cells of this panel (restricted here to single cuts or
pairs of cuts, and complements) have prescribed densities; extension
using such a cell even respects degrees (one-sided) with this scaling.

A tower allows arbitrarily many passive transitions and the interchange of
axes in pairs. There is no requirement of coherence of interchanges beyond
what is explicitly asked below.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AR

open scoped Ac

variable {I : Type} {n : I → ℝ}

structure Passive (Ω : Type) (R S : AR n) extends Hom R S where
  op : Panel.Gen Ω → toHom.Cell toHom

variable {Ω : Type} {R S T : AR n}

namespace Passive

def rowOp (P : Passive Ω R S) : Panel.Action Ω P.row := fun g => (P.op g).row

def genOp (P : Passive Ω R S) : Panel.Action Ω P.gen := fun g => (P.op g).gen

def locOp (P : Passive Ω R S) (v : I) : Panel.Action Ω (P.loc v) :=
  fun g => (P.op g).loc v

def rect (P : Passive Ω R S) (w : Panel.Word Ω) {X} (U : Sb (R.gen X)) :
    Sb (S.gen (P.row X)) :=
  (S.gen.map ((P.rowOp.eval w).app X)).push (P.genSub U)

structure Valid (P : Passive Ω R S) (L : Panel.Law Ω) : Prop extends P.toHom.Scales 1 where
  row_alg : P.rowOp.Algebraic
  gen_alg : P.genOp.Algebraic
  loc_alg (v : I) : (P.locOp v).Algebraic
  gen_prices : P.genOp.Prices L
  loc_prices (v : I) : (P.locOp v).Prices L
  rect_le {w p} (hp : L.Prices w p) {X} (U : Sb (R.gen X)) :
    R.d X U * p ≤ S.d (P.row X) (P.rect w U)

/-- Swap compatibility for each of the three kinds of functors. -/
def Swaps {A B C : Ac} {F : AF A B} {G : AF B C}
    (p : Panel.Action Ω F) (q : Panel.Action Ω G) (s : AT (F.seq G) (F.seq G)) : Prop :=
  ∀ g X, G.map ((p g).app X) ≫ₐ s.app X = s.app X ≫ₐ (q g).app (F X)

structure IsSwap (P : Passive Ω R S) (Q : Passive Ω S T)
    (s : (P.seq Q.toHom).Cell (P.seq Q.toHom)) : Prop where
  iso : s.IsIso
  row : Swaps P.rowOp Q.rowOp s.row
  gen : Swaps P.genOp Q.genOp s.gen
  loc v : Swaps (P.locOp v) (Q.locOp v) (s.loc v)

def HasSwap (P : Passive Ω R S) (Q : Passive Ω S T) : Prop :=
  ∃ s, P.IsSwap Q s

end Passive

/-- A stationary passive tower with specified panel law. -/
structure Tower (R : ℕ → AR n) (c : ∀ i, (R i).Stationary)
    (P : ∀ i, Passive Ω (R i) (R (i+1))) (L : Panel.Law Ω) : Prop where
  valid i : (P i).Valid L
  clocks i : (P i).Clocks (c i) (c (i+1))
  swap i : (P i).HasSwap (P (i+1))

end OAI.NumberTheory.Langlands.AR
