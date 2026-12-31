module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking.Sound
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.Physical.Physical
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.Ordinary.Ord
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.PhysProto
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Screen.Valid.ScreenSound
import OAI.NumberTheory.Langlands.ArithmeticIntersections.MarkSound
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.StencilMono
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Tape.TapeRun

/-! # Tameness of BX markings -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections
open Arith
variable [HaveSun] {B : Base} [Full B.R]

namespace Selection.Swatch.Valid
open Meters

theorem soundAt {K : LabelKit} {o : Loom K} {T : Script K}
    {P : Swatch B o T} {E} (h : P.Valid E)
    {d : Stencil T.samples} (hd : d.Valid T) (ha : ∀ p S, Antitone (d p S))
    {p} (hp : p ∈ E) : Marking.SoundAt (P.mark d) p :=
  Marking.soundAt_join_family (fun t =>
    Run.soundAt (h.tape.toFired.run h.stage t) (h.tape.correct t) hp hd ha)

end Selection.Swatch.Valid

namespace BX
variable {T : PlaceTower}

theorem Physical.Valid.sound [Digit.ShellAPI] {P : Physical B T} (h : P.Valid) :
    P.marking.Sound := by
  have := h.lift
  exact fun p => h.screen.soundAt one_pos P.lift
    ((Meters.Physical.stencil_valid T).multi P.atlas)
    (Meters.Physical.stencil_weeds.multi P.atlas) (Set.mem_univ p)

theorem PhysProto.Valid.sound [Digit.ShellAPI] {u} {P : PhysProto B T u} (h : P.Valid) :
    P.marking.Sound :=
  fun p => h.swatch.soundAt ((Meters.Physical.stencil_valid T).multi u.atlas)
    (Meters.Physical.stencil_weeds.multi u.atlas) (Set.mem_univ p)

theorem Ordinary.sound [Digit.API] {C o} {D : Ordinary B T C o} (h : D.Correct) :
    D.marking.Sound := by
  have := h.lift
  exact fun p => h.screen.soundAt one_pos D.lift
    (Meters.Ordinary.strong_valid o _ _) (Meters.Ordinary.strong_weeds o) (Set.mem_univ p)

end BX
end OAI.NumberTheory.Langlands.ArithmeticIntersections
