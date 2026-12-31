module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.BX.BX
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Disk
public import OAI.ArithmeticGeometry.Langlands.BranchAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Splice
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Shunt
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Read

/-! # Proof of the BX narrowing theorem -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

open ArithmeticGeometry.Langlands

theorem bx_of_fire [Fire] [BoxBranchAPI] : BX where
  narrow {_ _ _ _ _ _ _ _ _ _ E} hE h2 h3 _ hm := by
    let D := Dial.install hm
    have hd : D.On E := hm
    have := readTheory
    refine Dial.rescreen hd Case.Narrow (Roller.shunt_narrow hd.valid.works hE h2 h3 ?_)
    intro c hc
    exact hd.hit ⟨c,hc⟩ h2 (hc two h2).1.le

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
