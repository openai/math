module
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Diag
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.LinearDefs
public import OAI.NumberTheory.BSD.RADCOM.C08.Extension.PadSupply
public import OAI.NumberTheory.BSD.RADCOM.C08.Section.OptimalDefs
public import OAI.NumberTheory.BSD.RADCOM.C11.Match.StageA
public import OAI.NumberTheory.BSD.RADCOM.C11.World.RigGuard
public import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Witness
public import OAI.NumberTheory.BSD.RADCOM.ST.Full

public section
namespace OAI.NumberTheory.BSD.RADCOM.C11
open Sheet Diag Filter

class Stage : Prop where
  realize [UPTheory]
      {G : QGroup} (hG : G.Full)
      {W V D : Coh} [W.Here] [V.Here] [D.Here]
      [W.Linear KB] [V.Linear KB] [D.Linear KB]
      {Φ : CoreAction W G} [Φ.Optimal] (hs : Φ.PadSupply)
      {Uj : Ultrafilter ℕ} [FreeUl Uj]
      {J : Joint Uj W V}
      (δ : J.Const) [δ.toMap.Here] [δ.toMap.Linear KB]
      {ι : Type 1} {U : Ultrafilter ι} [FreeUl U]
      {L : Joint U V D} [Shifted L] [L.Linear KB]
      (Rig₀ : Rig δ.toStrong L Φ)
      {a : ℕ} {β : Beta} (ha : 0 < a) (hb : (β : ℝ) = (a : ℝ)⁻¹)
      {A : ℕ → StageA D.G} (hA : StageA.ValidSeq β atTop A)
      (hg : ∀ n, (Rig₀.worldGuard β).Holds (A n).raw) :
    ∃ (ι' : Type 1) (U' : Ultrafilter ι'), FreeUl U' ∧
    ∃ (D' : Coh) (_ : D'.Here) (_ : D'.Linear KB),
    ∃ N : Joint U' V D', Shifted N ∧ N.Linear KB ∧
    ∃ (R : Rig δ.toStrong N Φ) (c : C12.CalBase D' a (Fin (4*a)) (ZSeq G ι')),
      c.Valid R

end OAI.NumberTheory.BSD.RADCOM.C11
