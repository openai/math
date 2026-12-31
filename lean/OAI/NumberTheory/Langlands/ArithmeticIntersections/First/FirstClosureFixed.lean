module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.RealizationFixed
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.MountBridge
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.FirstClosureMount
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Fire
import OAI.Geometry.Langlands.RecognitionClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveSunClosure
import OAI.NumberTheory.Langlands.Base.HaveHome

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

open Geometry.Langlands

theorem fixed_theorem : FixedTheorem := by
  let := mounted
  let := fire
  let := Arith.haveSun
  let := recognitionAPI.{0}
  let := Base.haveRefuge
  have : LiteralAPI := by
    constructor
    intro B _
    obtain ⟨_,⟨d⟩⟩ := B.exists_refuge dockU
      ((Cardinal.mk_le_aleph0_iff.mpr inferInstance).trans Cardinal.aleph0_le_continuum)
    have := d.full
    exact ⟨_,d.relay,⟨_,_,d.lim,rfl⟩,d.trimmed,d.full,(inferInstance : d.C.R.IsDense)⟩
  exact fixed_of_mount

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
