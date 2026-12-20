module
public import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Expected
public import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Main
public import OAI.NumberTheory.BSD.RADCOM.C11.Couple.Step

public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.RADCOM.C11
open Sheet

class MomentTheorem : Prop where
  expected [UPTheory] {u : Ultrafilter ℕ} {C D : Sheet}
      [C.Ab] [C.Tensor] [C.Rectangle] [C.Biexact] [C.PureRects]
      [C.Length] [C.ProductLength] [C.Complete] [C.Linear KB] [C.Compatible KB]
      [D.Ab] [D.Tensor] [D.Rectangle] [D.Biexact] [D.PureRects]
      [D.Length] [D.ProductLength] [D.Complete] [D.Linear KB] [D.Compatible KB]
      [D.Linear ℂ] [D.Compatible ℂ] [D.Tower KB ℂ]
      {F : (UP u (fun _ => C)).Map D} [F.Total] [F.PP] [F.Sym]
      [F.IsEquiv] [F.LengthPreserving] [F.Linear KB]
      {β : Beta} {S : Finset TBin} [Nonempty S] {s : ℕ → Sample C β}
      {w : Step F β} {L : Label w.l.tgt.End GVal}
      (hu : (u : Filter ℕ) ≤ Filter.atTop) (hs : Sample.ValidSeq u S s)
      (hw : w.Valid s) (hl : GradeStep S s w L)
      {A p Q} (hq : OpStep S s w L A p Q)
      {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
      {J : Label (w.l.tgt.word I).End (SVal I)}
      (ht : Spectrum.Tagged L J) (hc : Spectrum.Correct Q w.cen J)
      (hshear : Spectrum.Sheared Q w.unc J) :
      Spectrum.Expected β J.law

end OAI.NumberTheory.BSD.RADCOM.C11
