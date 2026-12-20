module

public import OAI.NumberTheory.BSD.C14.Detect.Spec
public import OAI.NumberTheory.BSD.C15.Correction.Correction
public import OAI.NumberTheory.BSD.C13.Change.Tab
public import OAI.NumberTheory.BSD.C07.Horiz.Packets.Spec
public import OAI.NumberTheory.BSD.C15.Mixed.Transfer
public import OAI.NumberTheory.BSD.C06.Lex.Length
import OAI.NumberTheory.BSD.C14.Detect.Assembly
import OAI.NumberTheory.BSD.C15.Mixed.Weight
import OAI.NumberTheory.BSD.C15.Mixed.ManyPacket

/-! # Supplying mixed packet properties to detection -/

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C14.Detect
open Mixed Horiz

variable [_root_.OAI.NumberTheory.BSD.C13.TabAPI] [_root_.OAI.NumberTheory.BSD.Horiz.PktAPI]
  [_root_.OAI.NumberTheory.BSD.AC.BarePlace.EvalGap]
  [_root_.OAI.NumberTheory.BSD.Mixed.Correction] [_root_.OAI.NumberTheory.BSD.Mixed.MulAPI]
  [_root_.OAI.NumberTheory.BSD.Mixed.PureAPI] [_root_.OAI.NumberTheory.BSD.Mixed.RotateAPI]
  [_root_.OAI.NumberTheory.BSD.Mixed.SplitAPI] [_root_.OAI.NumberTheory.BSD.Mixed.ShortAPI]
  [_root_.OAI.NumberTheory.BSD.Mixed.TriangleAPI] [_root_.OAI.NumberTheory.BSD.Horiz.TorsAPI]
  [_root_.OAI.NumberTheory.BSD.Horiz.PlainAPI] [_root_.OAI.NumberTheory.BSD.Horiz.OKAPI]
  [_root_.OAI.NumberTheory.BSD.LexLength]

public theorem detection : Theorem :=
  via_port fun F => {
    rat hs hv := F.J_rat hs hv
    rank hs := F.rank_zero_of_not_good hs
    tri hs hv hw P Q _ _ ho _ _ ha hb := F.j_triangle hs.toValid hv hw P Q ho.ne ha.le hb.le
    left h _ hv P a := (F.rect_J_left h hv P a).symm
    right h _ hv P a := (F.rect_J_right h hv P a).symm
    rotate h _ hv := F.rotate_J h hv
  }

end OAI.NumberTheory.BSD.C14.Detect
