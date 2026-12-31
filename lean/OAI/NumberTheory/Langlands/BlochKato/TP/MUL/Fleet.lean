module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Roll
public import OAI.NumberTheory.Langlands.BlochKato.TP.Rotor.PreludeRotor

/-!
# Fleet: arch movement by labels

Total assignment of operators to coefficient functions. We will only
care about moving within an admissible range.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.MUL

open Studio Studio.Twist CX

variable {I : ℕ → Type} {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {R : Type} [Ring R] {F : Fabric R (HD I K)}

structure Fleet (F : Fabric R (HD I K)) where
  move (α : TimeGroup K → ℝ) (x y : ℕ) (E : HS I K) (r : HD I K) :
    F.Op F {seam x y E} r

namespace Fleet
variable {J : Type} {p : ℕ} [Fact p.Prime] (f : Fleet F) (T : Rotor K p J)

/-- Movement matrix. -/
def roll : Roll F J where
  move x y E r := Matrix.of fun i j => f.move (fun z => T.X z i j) x y E r

theorem roll_move (x y E r i j) :
    (f.roll T).move x y E r i j = f.move (fun z => T.X z i j) x y E r := rfl

end Fleet
end OAI.NumberTheory.Langlands.BlochKato.TP.MUL
