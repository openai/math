module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.Warp
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.Board
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.PiTensor

/-! Tensor bundle on an active graph. -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Board

open _root_.AlgebraicGeometry CategoryTheory Surf

variable {k J ι : Type} [Field k] [Fintype ι] [DecidableEq ι]
  {d n q : ℕ} (B : Board k d q) (G : Warp J q)

/-- Frobenius or identity. -/
def warpD (n : ℕ) (j : J) : B.D n ⟶ B.D n :=
  if G.twist j then B.Q.selfD n else 𝟙 _

variable [Fintype J] [DecidableEq J]

/-- Tensor bundle for an active graph. -/
def graphBundle (E : J → (B.D n).TB ι) : (B.D n).TB (J → ι) :=
  Scheme.TB.tprod fun j => (E j).pull (B.warpD G n j)

lemma neutral_graphBundle {E : J → (B.D n).TB ι} (h : ∀ j, (E j).Neutral) :
    (B.graphBundle G E).Neutral :=
  Scheme.TB.neutral_tprod fun j => (h j).pull _

lemma dual_graphBundle (E : J → (B.D n).TB ι) :
    (B.graphBundle G E).dual = B.graphBundle G (fun j => (E j).dual) := by
  simp [graphBundle]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Board
