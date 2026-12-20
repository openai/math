module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.UniformRankGap.Master

/-!
# Local input: push through a finite flat map

Single delayed prerequisite in this direction of the synthesis.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Synthesis

open _root_.AlgebraicGeometry CategoryTheory


open Scheme Board Function

variable {X Y : Scheme.{0}} (f : X ⟶ Y)
  {D : Type} [Fintype D]

def unbase (b : D → X.R0) (v : D → Y.R0) : X.R0 :=
  ∑ d, b d * f.r0 (v d)

/-- Raw coordinate basis. -/
def IsBase (b : D → X.R0) : Prop := Bijective (unbase f b)

class PushLaw : Prop where
  base {X Y : Scheme.{0}} [IsNoetherian Y] (f : X ⟶ Y) [IsFinite f] [Flat f]
      {D : Type} [Fintype D] (rank : ∀ y, f.finrank y = Fintype.card D) :
    ∃ b : D → X.R0, IsBase f b
  push {X Y : Scheme.{0}} [IsNoetherian Y] (f : X ⟶ Y) [IsFinite f] [Flat f]
      {D I : Type} [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]
      (rank : ∀ y, f.finrank y = Fintype.card D)
      {b : D → X.R0} (hb : IsBase f b) {E : X.TB I} (he : E.Neutral) :
    ∃ F : Y.TB (D × I), Pushed f E F ∧ ∀ (L : Y.Line) v,
      (F.twist L).Reg v ↔
        (E.twist (f.lineMap L)).Reg (fun i ↦ unbase f b (fun d ↦ v (d,i)))

end OAI.AlgebraicGeometry.FunctionFieldBSD.Synthesis
