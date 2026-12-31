module

public import OAI.NumberTheory.Langlands.MarkingBasic

/-!
# Extending markings by expressions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking

open BLine

section

variable [LMS.RevalueAPI.{0}] {B : Base}

def hull (m : Marking B) : Marking B :=
  fun p e S U _ => {x | Jensen.Expr e.system (HarmOn U) (m p e S U) x}

theorem le_hull (m : Marking B) : m ≤ hull m :=
  fun _ _ _ _ _ _ h => Rack.Word.var h

theorem hull_mono {m n : Marking B} (h : m ≤ n) : hull m ≤ hull n := by
  intro p e S U _ x hx
  change Rack.Word _ _ _ _ at hx ⊢
  exact hx.subst fun hy => .var (h p e S U _ hy)

theorem hull_hull (m : Marking B) : hull (hull m) = hull m := by
  refine le_antisymm ?_ (le_hull _)
  intro p e S U _ x hx
  change Rack.Word _ _ _ _ at hx ⊢
  exact hx.subst fun hy => hy

end

class HullAPI : Prop where
  jointAt [LMS.RevalueAPI.{0}] {B} {m : Marking B} {p} : m.JointAt p → (hull m).JointAt p

theorem Joint.hull [LMS.RevalueAPI.{0}] [HullAPI] {B} {m : Marking B} (h : m.Joint) :
    (hull m).Joint :=
  fun p => HullAPI.jointAt (h p)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking
