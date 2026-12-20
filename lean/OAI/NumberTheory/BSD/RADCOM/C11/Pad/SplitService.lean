module
public import OAI.NumberTheory.BSD.RADCOM.C08.Extension.PadSupply
public import OAI.NumberTheory.BSD.RADCOM.C08.Section.OptimalDefs
public import OAI.NumberTheory.BSD.RADCOM.C11.Pad.SplitReady

/-!
# Padding from split-readiness

The provider interface.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Realize
open Sheet Diag
universe u

class SplitService : Prop where
  padded [UPTheory] {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι} [FreeUl U]
    {W T D : Coh} [W.Here] [T.Here] [D.Here]
    {F : W.Strong T} [F.Here] {L : Joint U T D} [Shifted L]
    {G : QGroup} {Φ : CoreAction W G} [Φ.Optimal] {M : Rig F L Φ}
    {P γ : Type} [Finite γ] {s : D.G.Stack γ} {R : Distinguish s.total}
    {r : Realize G F L P}
    (hs : Φ.PadSupply) (hv : r.Valid s.total) (hr : r.Regular s.total R)
    (h : r.SplitReady M s R) :
    r.Padded M s.total R

end OAI.NumberTheory.BSD.RADCOM.Realize
