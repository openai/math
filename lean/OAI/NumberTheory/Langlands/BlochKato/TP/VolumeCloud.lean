module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Exhibit
public import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Rank

/-!
# Cloud inputs for the volume engine.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Visit

variable {E : Point}

/-- The ambient space supports a cloud giving the balls at positive radii. -/
def Tin.Cloud (T : Tin E) : Prop :=
  ∃ A : ACloud E T.X, ∀ r, 0 < r → T.B r = A.ball r.toNNReal

def _root_.OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.tin {X : Type} [AddCommGroup X] [Module E.R X] (A : ACloud E X) :
    Tin E where
  X := A.tame
  B r := {x | (x : X) ∈ A.ball r.toNNReal}

/-- The carrier is the tame part of an ambient finite-rank cloud. -/
def Tin.Main (T : Tin E) : Prop :=
  ∃ (X : Type) (_ : AddCommGroup X) (_ : Module E.R X) (A : ACloud E X),
    A.rank ≠ ⊤ ∧ T = A.tin

structure Exhibit.Weather {F : Flight E} (G : Exhibit F) : Prop extends G.Opening where
  x_cloud (v) : 0 < span v → (F.X.T v).Cloud
  cloud (i v) : 0 < span v → ((G.showAt i).T v).Cloud
  main : (F.S.T 0).Main

def Aviation : Prop :=
  ∀ (E : Point) (F : Flight E) (G : Exhibit F),
    G.Weather → Subsingleton (F.S.T 0).X
