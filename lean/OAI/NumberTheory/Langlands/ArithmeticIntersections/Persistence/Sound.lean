module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Portable
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking.Sound
import OAI.NumberTheory.Langlands.ArithmeticIntersections.MarkSound
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.StencilMono

/-! # Tameness of physical system markings -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence
open Arith

theorem System.Valid.sound [HaveSun] {B : Base} [Full B.R]
    {T : Meters.Script finiteKit} {D : System B T} {r} (h : D.Valid r)
    {d : Meters.Stencil T.samples} (hd : d.Valid T)
    (ha : ∀ p S, Antitone (d p S)) : (D.mark d).Sound :=
  fun p => Marking.soundAt_join_family (fun w =>
    Selection.Run.soundAt (h.fired w) (h.correct w) (Set.mem_univ p) hd ha)

namespace Portable

theorem sound [HaveSun] {B : Base} [Full B.R] [Digit.ShellAPI]
    {T} {P : Portable B T} (h : P.Correct) : P.marking.Sound :=
  System.Valid.sound h (Meters.Physical.stencil_valid T) Meters.Physical.stencil_weeds

end Portable
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence
