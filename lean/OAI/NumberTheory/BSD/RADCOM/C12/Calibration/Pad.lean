module

public import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Specialize
public import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Refine
public import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Visible
public import OAI.NumberTheory.BSD.RADCOM.C08.Section.OptimalDefs

/-! Spectator padding after conditioning. -/

namespace OAI.NumberTheory.BSD.RADCOM.C12.CalBase
open Sheet Coh Diag
open scoped Quaternion

public class PadThm : Prop where
  pad [UPTheory] {ι : Type 1} {U : Ultrafilter ι} [FreeUl U]
    {W V D : Coh} [W.Here] [V.Here] [D.Here] [W.Scaled] [D.C.Linear KB]
    {F : W.Strong V} [F.Here] {L : Joint U V D} [Shifted L]
    {G : QGroup} {Φ : CoreAction W G} [Φ.Optimal] {R : Rig F L Φ}
    {a : ℕ} {I : Type} [Fintype I]
    {c : CalBase D a I (ZSeq G ι)} {s : ZSeq G ι → ℍ} {p : c.Packs F L}
    {l : c.FineLabel} {d : c.Condition} {g : Gauges c.S (ZSeq G ι)} :
    c.Good s → p.Valid R →
    c.FineAction l → FineWitness p l → d.Good l → Accounts l d g →
    CanPad d g (Visible R)

end OAI.NumberTheory.BSD.RADCOM.C12.CalBase
