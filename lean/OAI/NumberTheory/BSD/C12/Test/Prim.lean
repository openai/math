module
public import OAI.NumberTheory.BSD.C12.Division.Slot
public import OAI.NumberTheory.BSD.C12.Diag.Full
public import OAI.NumberTheory.BSD.C12.Gram.Defs
public import OAI.NumberTheory.BSD.C12.BLex.Tensor
public import OAI.NumberTheory.BSD.C12.BLex.BoxDefs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.Deck.Screen
open C11 C12.Division
open RankCircuits.EC (Geo)
open scoped RealInnerProductSpace

variable {G : PhaseGroup} {D : Deck G} {I : Type} {a : ℕ}

structure Prim (s : D.Screen I) (E : Geo) (v : Fin (4*a) → Multi a) where
  gen (p : Slot a true) : s.Full (widthChart E {p.i}) p.f
  line (p) (z) : ((gen p).eval z).IsLine s.k
  score (p) (z) :
    ((gen p).eval z).score p.i.sq = ‖p.vec v (z.lim s.u)‖^2
  pair (p p' : Slot a true) (hne : p.i ≠ p'.i) (z z') :
    (((gen p).eval z).box ({p.i} ∪ {p'.i}) ((gen p').eval z')).pair p.i.row p'.i.row =
      ⟪p.vec v (z.lim s.u), p'.vec v (z'.lim s.u)⟫

end OAI.NumberTheory.BSD.Deck.Screen
