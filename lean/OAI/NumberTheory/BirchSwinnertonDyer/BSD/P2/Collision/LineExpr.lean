module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Line
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Reference

/-! # DSL for a single line -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Collision

abbrev family : Unit → Pencil := fun _ => Pencil.line
abbrev Expr := Term (Marker family)

def JetOnly : Marker family → Prop
  | .pin _ => False
  | .jet .. => True

def LevelLe (u : Factorial) (a : ℚ) (w : ℝ) (e : Expr) (s : ℝ) (d : Expr) (t : ℝ) :=
  reference u family (fun _ => a) w (e.inf (d.shift (s-t))) s =
    reference u family (fun _ => a) w e s

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Collision
