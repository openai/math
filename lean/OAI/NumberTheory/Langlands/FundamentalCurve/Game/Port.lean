module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Bay
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Stamp
public import OAI.NumberTheory.Langlands.FundamentalCurve.OrdersCurve
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.Board
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Gap
public import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.Hue

/-!
# Stamping at the port
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game

open HeckeLFunctions Align Sites Context CompactlySupported
variable {G : Ground} {k : Type} [Field k] {g : Game G k}
variable {A : Arena G} {σ : Scores A g.R}
variable {w : Bay G}

@[expose] public section

variable (g w)

abbrev manifest (σ : Scores A g.R) (w : Bay G) :=
  g.powerOrders false σ true w.perm

abbrev raft := g.board false true w.perm.ctx

structure Port (σ : Scores A g.R) (w : Bay G) : Prop where
  law : (g.manifest σ w).Law
  loop {x} {a b p q : w.Disc} :
    g.Gate a.face b.face (p := ⊥) x → p.Inside a → b.Inside q →
    Stamp (g.manifest σ w) (g.raft w) w.support x (w.graph p) (w.graph q)
  leg {x : g.Chart w.perm.ctx} (i : Fin 2) (u : g.Rˣ)
    (he : ∀ t, g.read t x = σ.tr (t i) u)
    {p q m n : C_c(G.Pt, ℝ)} :
    Gap w.C p m → Gap w.C m n → Gap w.C n q → 0 ≤ p →
      σ.Sounds u m n →
      Stamp (g.manifest σ w) (g.raft w) w.support x (w.unary i p) (w.unary i q)

end

end OAI.NumberTheory.Langlands.FundamentalCurve.Game
