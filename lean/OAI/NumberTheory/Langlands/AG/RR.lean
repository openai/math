module

public import OAI.NumberTheory.Langlands.AG.GComparison
public import OAI.NumberTheory.Langlands.AG.QPFlat
public import OAI.NumberTheory.Langlands.AG.ChowModel
public import OAI.NumberTheory.Langlands.AG.GPush

/-!
# Riemann–Roch: push and flat pull
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

variable (k : Type) [Field k] [ChowBM k]

/-- Compatibility with proper pushforward. -/
class RRPushAPI : Prop where
  rr_push {X Y : Space k} [QP X] [QP Y] {f : X ⟶ Y} (h : Proper f) (z : G.all X) :
    G.rr Y (G.push f _ _ z) = push f (G.rr X z)

variable [Biv (Space k)] [Orientation k] [ChowModelAPI k]

/-- Compatibility with flat pullback on associated graded. -/
class RRFlatAPI : Prop where
  filt_pull {X Y : Space k} [QP X] [QP Y] {f : X ⟶ Y} {d : ℕ} (h : BFlat f d) :
    FiltMap (G.grading Y) (G.grading X) (-d) (G.pull f _ _)
  rr_pull_part {X Y : Space k} [QP X] [QP Y] {f : X ⟶ Y} {d : ℕ}
      (h : BFlat f d) (z : G.all Y) :
    G.rr X (gradePart (G.grading Y) (G.grading X) (-d) (G.pull f _ _) z) =
      (flatOp f).eval (G.rr Y z)

export RRPushAPI (rr_push)
export RRFlatAPI (filt_pull rr_pull_part)

end OAI.NumberTheory.Langlands.AG
