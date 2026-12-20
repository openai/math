module

public import OAI.NumberTheory.BSD.RADCOM.C02.Print.Printer
public import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Input
public import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.QRC

/-!
# Interpretation of rational boxes

The web points for rational comparison boxes are called paint.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Print.Printer
open OAI.NumberTheory.HeckeWeil G
open Stamp

variable {I : Type 1} {τ K : Type} [Field K] [CharZero K] [Nonempty I]
variable {S : Setup K I} {D : Decor τ} (F : Printer S D)

def tint (L : Layout τ) (i : Slots) (x : QBox i (D.Let L)) : F.Y (Rows.copy I i) L :=
  F.deck _ (fun _ => x.toGen K)

theorem tint_hot [F.Warm] (L : Layout τ) (i : Slots) (x : QBox i (D.Let L))
    (hx : x.Good) : F.Hot (F.tint L i x) :=
  Warm.hot (QBox.seqClose_origin S hx)

/-- Points for rational comparison boxes. -/
def paint : Enlarge.Paint F.W D.alpha :=
  fun L i x => F.pt _ _ (F.tint L i x)

def paintDist (L : Layout τ) (i : Slots) (x y : QBox i (D.Let L)) : ℝ :=
  dist (F.paint L i x) (F.paint L i y)

end OAI.NumberTheory.BSD.RADCOM.Print.Printer
