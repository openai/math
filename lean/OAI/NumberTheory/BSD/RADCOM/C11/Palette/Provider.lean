module
public import OAI.NumberTheory.BSD.RADCOM.C11.Pad.Defs
public import OAI.NumberTheory.BSD.RADCOM.C11.Palette.Bridge
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Sim
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Translate
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Plane
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Diag

/-!
# Provider of palette data
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C11
open Sheet Diag

class PaletteProvider : Prop where
  palette [UPTheory]
      {W V D : Coh} [W.Here] [V.Here] [D.Here] [D.Linear KB]
      {Uj : Ultrafilter ℕ} [FreeUl Uj] {J : Joint Uj W V}
      {δ : J.Const} [δ.toMap.Here]
      {ι : Type 1} {U : Ultrafilter ι} [FreeUl U]
      {L : Joint U V D} [Shifted L]
      {G : QGroup} {Φ : CoreAction W G} [Φ.Optimal]
      {M : Rig δ.toStrong L Φ}
      {β : Beta} {X : D.G.Ob} {w : Plane β X} (hw : w.Valid)
      {r : Realize G δ.toStrong L PProbe}
      (hr : r.Final w.words PProbe.translate)
      (hp : r.Padded M X (fun i _ _ _ => (w.chart i).Reg))
      (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    ∃ (b : w.PairBox I)
      (p : Ferry.Palette G δ.toStrong L (w.frameShell I) (w.frameShell (I ⊕ I))),
      w.BoxLaws b ∧ p.Valid M (w.unaryChart I) (w.pairChart I) b ∧
      p.Neutral (X.word I).familyBase

end OAI.NumberTheory.BSD.RADCOM.C11
