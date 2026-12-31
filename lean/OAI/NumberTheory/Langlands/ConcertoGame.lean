module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Leaf.Concerto
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Leaf.TraceCalibrated
public import OAI.NumberTheory.Langlands.Leaves
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Pseudo.PseudoDeck
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Frame.StageDeck
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Legs.Single

/-! Unary specialization of stack and curve leaves. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Leaf
open CategoryTheory FundamentalCurve Sites Forms
open scoped CompactlySupported

attribute [local instance low] InnerProductSpace.complexToReal

variable {k : Type} [Field k] [Points k]
  (G : Ground) [ContinuousConstSMul G.Z G.Pt]
  {D : Display k} (S : Deck D G.Z)
  {U : Setup D C_c(G.Pt, ℝ)} {H : Harmonic G.K}
  (l : U.Leaf (Legs 1 H)) (deg : C_c(G.Pt, ℝ) →ₗ[ℝ] ℝ)

/-- Use the one-leg leaf on H itself. -/
def unlegged : U.Leaf H :=
  l.pre (Legs.once ℂ).toContinuousLinearEquiv.toContinuousLinearMap

lemma unlegged_concerto (u : l.Unary) {X} (r : l.Ample X) (t : l.TraceLaw deg)
    (c : ∀ z, U.Compare U (S.move z) (G.turn z))
    (a : ∀ z, l.Transports l (c z) ((H.pullLegs (Context.shift _ z)).restrictScalars ℝ)) :
    (l.unlegged G).Concerto G S deg where
  good := r.good
  unary := u.pre _
  ready := ⟨_, r.toReady.pre _⟩
  trace := t.pre r.toReady _ (Legs.once ℂ).isometry
  compare := c
  moves z := (a z).pre _ _ _ (fun x => by
    change H.pullLegs (Context.shift _ z) (Legs.single ℂ 0 x) =
      Legs.single ℂ 0 (H.pull z x)
    rw [H.pullLegs_single]
    rfl)

end OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Leaf

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game
open CategoryTheory Sites Context Forms HeckeLFunctions Lift
open scoped CompactlySupported

attribute [local instance low] InnerProductSpace.complexToReal

variable {k : Type} [Field k] [Points k]
  {G : Ground} [ContinuousConstSMul G.Z G.Pt]
  {g : Game G k} {A : Arena G} {s : Scores A g.R}
  {o : G.Retained} {H : Harmonic G.K}
  {deg : C_c(G.Pt, ℝ) →ₗ[ℝ] ℝ}

lemma StackLeaves.concerto {x} (h : g.StackLeaves s o H x) (t : x.TraceLaw deg) :
    (x.unlegged G).Concerto G (g.diagram.deck (shiftHom _)) deg :=
  x.unlegged_concerto G _ _ h.unary h.ample t _ h.turn

lemma CurveLeaves.concerto {y p} (h : g.CurveLeaves s o H y p) (t : y.TraceLaw deg) :
    (y.unlegged G).Concerto G ((g.curve true).deck true (shiftHom _)) deg :=
  y.unlegged_concerto G _ _ h.unary h.ample t _ h.turn

end OAI.NumberTheory.Langlands.FundamentalCurve.Game
