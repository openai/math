module
public import OAI.NumberTheory.BSD.RADCOM.C10.Actual.RoomGood
public import OAI.NumberTheory.BSD.RADCOM.ST.Full
public import OAI.NumberTheory.BSD.RADCOM.C08.Section.OptimalDefs
public import OAI.NumberTheory.BSD.RADCOM.C11.Match.StageA
public import OAI.NumberTheory.BSD.RADCOM.C11.World.RigGuard
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Diag
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.LinearDefs

namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet Diag Filter C11

public class Spine [UPTheory] : Prop where
  realize
      {W V : Coh} [W.Here] [W.Scaled] [V.Here] [W.Linear KB] [V.Linear KB]
      (hp : HasPerm W.N)
      {Uj : Ultrafilter ℕ} [FreeUl Uj]
      {J : Joint Uj W V} [Shifted J]
      (δ : J.Const) [δ.toMap.Here] [δ.toMap.Linear KB]
      {G : QGroup} (hG : G.Full) {a : ℕ} (r : Room W G a)
      [r.Good] [r.Φ.Optimal] :
    ∃ (ι : Type 1) (U : Ultrafilter ι), FreeUl U ∧
    ∃ (D : Coh) (_ : D.Here) (_ : D.Linear KB),
    ∃ L : Joint U V D, Shifted L ∧ L.Linear KB ∧
    ∃ (M : Rig δ.toStrong L r.Φ) (β : Beta) (A : ℕ → StageA D.G),
      (β : ℝ) = (a : ℝ)⁻¹ ∧ StageA.ValidSeq β atTop A ∧
      ∀ n, (M.worldGuard β).Holds (A n).raw

end OAI.NumberTheory.BSD.RADCOM.C10
