module

public import OAI.NumberTheory.Langlands.AG.GD.Pixel
public import OAI.NumberTheory.Langlands.AG.GD.Floor
public import OAI.NumberTheory.Langlands.AG.GD.Trim

/-! # Availability of invariant finite-type ideals -/

public section

namespace OAI.NumberTheory.Langlands.AG.GD

class FloorAPI (k : Type) [Field k] : Prop where
  trim {X : Space k} {G : GD X} (h : G.Floor) : G.Trim
  lift {X : Space k} {G : GD X} (h : G.Floor) (s : Pixel G)
      (I : QIdeal s.space) (hI : s.gd.KeepsIdeal I) (hf : I.FG) :
      ∃ J : QIdeal X, G.KeepsIdeal J ∧ J.FG ∧ J.vanishing ⊆ s.set ∧ J.pull s.inc = I

alias Floor.trim := FloorAPI.trim
alias Floor.lift := FloorAPI.lift

end OAI.NumberTheory.Langlands.AG.GD
