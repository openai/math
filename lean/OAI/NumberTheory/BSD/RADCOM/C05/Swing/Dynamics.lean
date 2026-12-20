module

public import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Good
public import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Pulse

/-!
# Task: construction of pulses from the dynamics
-/

namespace OAI.NumberTheory.BSD.RADCOM.Orchard
open Energy
universe uI uL

public class Dynamics : Prop where
  pulsates {B : Blocks} {v : Dims B} {O : Orchard.{uI, uL} v} {P : O.Path} (H : P.Hull) :
    O.Good → P.Reflects → Pulsates H

end OAI.NumberTheory.BSD.RADCOM.Orchard
