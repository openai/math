module

public import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Condition
public import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Witness
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.NeutralTensor

/-! Producing the fine label. -/

@[expose] public section

namespace OAI.NumberTheory.BSD.RADCOM.C12.CalBase
open Sheet Coh Diag
open scoped Quaternion

section
variable [UPTheory] {ι : Type*} [Small.{1} ι] {U : Ultrafilter ι}
  {W V D : Coh} [W.Here] [V.Strict] {F : W.Strong V} {L : Joint U V D}
  {G : QGroup} {a : ℕ} {I : Type} [Fintype I]
  {c : CalBase D a I (ZSeq G ι)}

structure FineWitness (p : c.Packs F L) (l : c.FineLabel) : Prop where
  wit (J) : p.P.Wit (l.cut J)
  hor (q m J) : (p.H q m * p.P).Graph (p.H q m * p.P) (l.proj J * c.B.id)

end

class RefineThm : Prop where
  refine_label [UPTheory] {ι : Type 1} {U : Ultrafilter ι} [FreeUl U]
    {W V D : Coh} [W.Here] [V.Here] [D.Here]
    [Split.RepSplitting (UP U (fun _ => W.N))]
    {F : W.Strong V} {L : Joint U V D} {G : QGroup}
    {a : ℕ} {I : Type} [Fintype I]
    {c : CalBase D a I (ZSeq G ι)}
    {Φ : CoreAction W G} {R : Rig F L Φ} {p : c.Packs F L}
    {s : ZSeq G ι → ℍ} :
    c.Good s → p.Valid R →
    ∃ l : c.FineLabel, c.FineAction l ∧ FineWitness p l

end OAI.NumberTheory.BSD.RADCOM.C12.CalBase
