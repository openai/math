module

public import OAI.ArithmeticGeometry.Langlands.Script.ULScalar
public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Frame
public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Actors
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid.GridReindex
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid.GridUL
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid.GridView

/-!
# Dial interface
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Twist

open CategoryTheory.Langlands


open Script ArithmeticGeometry.Langlands.Script


/-- Side conditions to preserve during the dial argument. -/
structure Pool (A : Anch) [Serre.Available.{0}] where
  ok {μ : Type} (C : StageCat) (g : Grid C.cat (Context A μ)) : Prop
  drop {μ : Type} {C : StageCat} {g : Grid C.cat (Context A (Option μ))} :
    ok C g → ∀ (d : ℝ) (X : C.cat),
      ok C ((g.reindex (strip d) (strip_mono d)).map (tRight X) (tRight_exact X))
  ul {μ I : Type} (U : UFrame I) (C : I → StageCat)
    (g : ∀ i, Grid (C i).cat (Context A μ)) :
    (∀ i, ok (C i) (g i)) → ∀ b,
      ok (StageCat.rank U C) (Grid.ul (U.ranked (fun i => (C i).cat)) g b)

variable [Serre.Available.{0}]

def Pool.Supply {A} (P : Pool A) (μ : Type) : Prop :=
  ∀ n, ∃ (C : StageCat) (g : Grid C.cat (Context A (More μ n))),
    P.ok C g ∧ Nonempty (Frame g 1)

/-- From frames with extra markers to actors. -/
def DialAPI : Prop :=
  ∀ {A} (P : Pool A) (μ : Type) [Finite μ], P.Supply μ →
    ∃ (C : StageCat) (g : Grid C.cat (Context A μ)),
      P.ok C g ∧ Rect g 1 ∧ Nonempty (Actors g)

end OAI.NumberTheory.Langlands.BlochKato.TP.Twist
