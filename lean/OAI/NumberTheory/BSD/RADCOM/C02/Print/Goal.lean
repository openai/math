module

public import OAI.NumberTheory.BSD.RADCOM.C02.Print.Test
public import OAI.NumberTheory.BSD.RADCOM.C02.Print.EA
public import OAI.NumberTheory.BSD.RADCOM.C02.MarkWindow

/-!
# Local realization: full goal

The realization theorem to be proved: `Print.Goal`.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.Print
open Stamp

/-- Full set of printer laws. -/
class Printer.Works {I : Type 1} [Nonempty I] {K τ : Type} [Field K] [CharZero K]
    {S : Setup K I} {D : Decor τ} (F : Printer S D) : Prop
    extends F.Ink, F.Core, F.Warm, F.Congruent, F.EA where
  windows : Mark.LooseWindow F.W
  fuse : Mark.FuseMix F.W

/-- Given any one shortening ribbon (belonging to a specific sample), one
can realize on local spaces as specified, with price read by that ribbon. -/
class Goal : Prop where
  realize {I : Type 1} [Nonempty I] {K τ : Type} [Field K] [CharZero K]
      {S : Setup K I} {D : Decor τ} {s : Spec S} (r : Ribbon s D) :
    ∃ F : Printer S D, F.Works ∧ F.Tested r

end OAI.NumberTheory.BSD.RADCOM.Print
