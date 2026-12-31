module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.HalfSpec

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Problem
open Set Filter
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.FastBox
    OAI.MathematicalPhysics.NewtonianGravity.FastVolume OAI.MathematicalPhysics.NewtonianGravity.FastCoord
set_option maxSynthPendingDepth 3

variable {P : Problem}

/-- Velocity deflection size. -/
def Query.deflection (q : P.Query) : ℝ := Real.sqrt q.w

/-- Reference arguments with an extra velocity deflection in axis 1
(second coordinate), in the local frame. -/
def Half.bent {side : Side} (h : P.Half side) (r : ℝ) (g : Gr P.D.d) : Half.Args P.D :=
  h.ref g + (0,0,r • axis P.D.d 1,0)

/-- Translation formula. -/
def Query.kick (q : P.Query) (side : Side) (ζ : ℝ) : P.D.Z :=
  let h : P.Half side := ⟨q, q.panel ζ⟩
  let g := Gr.atZeta P.D.d ζ
  h.z (h.bent q.deflection g) - h.z (h.ref g)

/-- Translation for causing a miss. Patched off points of continuity
to ensure global measurability; only used at continuity points. -/
def Query.missDelta (q : P.Query) (side : Side) (ζ : ℝ) : P.D.Z := by
  classical
  exact if ContinuousAt (q.kick side) ζ then q.kick side ζ else 0

/-- Add the translation on the arrival side. -/
def Query.shiftPast (q : P.Query) (x : Tile P.D) : Tile P.D :=
  (x.1, x.2 + q.missDelta .past x.1.gr.zeta)

/-- Subtract the translation. A miss step can ask to land at a point whose
unshift belongs to the through-going target. -/
def Query.unshift (q : P.Query) (x : Tile P.D) : Tile P.D :=
  (x.1, x.2 - q.missDelta .future x.1.gr.zeta)

open NC

/-- Miss translations are accessible when the dither is (given guard
conditions); they are tiny on scale $L^A$. -/
def CanTurn (P : Problem) : Prop :=
  ∀ ⦃α : Type⦄ ⦃S : Late P.Outer α⦄ ⦃q : α → P.Query⦄ ⦃ζ : α → ℝ⦄,
    Seen S q → Cheap S ζ →
    (∀ᶠ i in S.l, |ζ i - 1| ≤ 0.02 ∧ Predict.Clear (q i).cuts (ζ i) (q i).L⁻¹) →
    ∀ side, Cheap S (fun i => (q i).missDelta side (ζ i)) ∧
      Tiny S.l (fun i => (q i).a) (fun i => (q i).missDelta side (ζ i))

end OAI.MathematicalPhysics.NewtonianGravity.One.Problem
