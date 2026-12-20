module
public import OAI.NumberTheory.BSD.C12.Test.DegreeAPI
public import OAI.NumberTheory.BSD.C12.Test.Rename
public import OAI.NumberTheory.BSD.C12.BLex.WidthMove
public import OAI.NumberTheory.BSD.C12.BLex.Rename

/-!
# Width change on degree forms

Use `hp.dH_fits`, `hp.dH_change`, `hp.dH_shift`, `hp.dH_shrink`.
`ChangeGood` at *some* width suffices to get formulas at every width.
-/

public noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage OAI.NumberTheory.RankCircuits.EC

namespace OAI.NumberTheory.BSD.Probes
open EP

variable [AG.stage.GradeAPI]

class DegreeSubstAPI : Prop where
  dxp {E : Geo} {A : AC} [A.Tensor] [A.Ntensor]
    {P : Probes E A.N} {k : A.KLin Kalg} (hp : P.Good k.N)
    {s s'} {F : BLex (widthChart E s') A} {c : WidthAffine s s'}
    (lin : F.IsLinear k) {V} (ch : F.ChangeGood c V)
    {T} (hT : Bunch T) (d : Disjoint s (axes T)) (d' : Disjoint s' (axes T)) :
    P.dxp k (F.change c) T = pre (c.A + projW (axes T)) (shift c.T • P.dxp k F T)

namespace Good
variable {E : Geo} {A : AC} [A.Tensor] [A.Ntensor]
  {P : Probes E A.N} {k : A.KLin Kalg} (hp : P.Good k.N)
  {s s' : Scope} {F : BLex (widthChart E s') A} {c : WidthAffine s s'}
  (lin : F.IsLinear k) {V W : Width} (ch : F.ChangeGood c V)
  [DegreeSubstAPI]

include hp lin ch

theorem dxp_change {T} (hT : Bunch T) (d : Disjoint s (axes T)) (d' : Disjoint s' (axes T)) :
    P.dxp k (F.change c) T = pre (c.A + projW (axes T)) (shift c.T • P.dxp k F T) :=
  DegreeSubstAPI.dxp hp lin ch hT d d'

variable [DegreeAPI]

theorem dH_fits_any (hw : W.In s) :
    QPair.Fits s s' c.A (P.dH (F.change c) W)
      (P.dH F (pullW c.A (projectWidth W) + c.T)) := by
  have hr : F.Regular k := ⟨lin, ch.good.hasGood⟩
  have hr' : (F.change c).Regular k := ⟨lin.over.pre (c.isLinear_pre E), ch.change_good.hasGood⟩
  apply (hp.degree.reads hr' W).fits hw c.subst.toRealSubst c.shape c.valid.2
    (hp.degree.reads hr _)
  intro t d d'
  rw [← hp.degree.dxp_singleton hr' d, ← hp.degree.dxp_singleton hr d',
    hp.dxp_change lin ch (Bunch.singleton _) (by rwa [axes_singleton]) (by rwa [axes_singleton]),
    axes_singleton]

theorem dH_fits (hw : GoodWidthIn s W) :
    QPair.Fits s s' c.A (P.dH (F.change c) W) (P.dH F (c.wt W)) := by
  simpa only [c.wt_eq hw, hw.1.toRealWidth.projectWidth_eq] using hp.dH_fits_any lin ch hw.2

theorem dH_change (hw : GoodWidthIn s W)
    {i j} (hi : i ∈ s) (hj : j ∈ s) (di : i.div = true) (dj : j.div = true) :
    (P.dH (F.change c) W).entry i j =
      P.dH F (c.wt W) (MarkRow.toQ (c.A.rf i)) (MarkRow.toQ (c.A.rf j)) :=
  (hp.dH_fits lin ch hw).entry hi hj di dj

omit ch

theorem dH_shrink (h : s ⊆ s') (hv : GoodWidthIn s V) (hf : F.Good V)
    (hw : GoodWidthIn s W) {i j} (hi : i ∈ s) (hj : j ∈ s) :
    (P.dH (F.shrink h) W).entry i j = (P.dH F W).entry i j := by
  have e := (hp.dH_fits lin (hf.changeGood_shrink h hv) hw).entry_proj hi hj
  rw [WidthAffine.incl_wt, hw.2.pullW_proj] at e
  exact e

omit lin

theorem dH_shift (hf : F.Regular k) (ht : GoodWidthIn s' V)
    (hw : GoodWidthIn s' W) :
    P.dH (F.shift ht) W = P.dH F (W + V) := by
  obtain ⟨U,hU⟩ := hf.hasGood
  have hex : F.ChangeGood (.shift ht) (U - V) :=
    BLex.Good.changeGood_shift ht (by rwa [sub_add_cancel])
  exact (hp.dH_fits hf.linear hex hw).eq

end Good
end OAI.NumberTheory.BSD.Probes

namespace OAI.NumberTheory.BSD
open EP
variable {s t : Scope} {f : Axis → Axis}
variable [AG.stage.GradeAPI]
variable {E : Geo} {A : AC} [A.Tensor] {k : A.KLin Kalg}
  {F : BLex (widthChart E s) A}

theorem BLex.Regular.rename (hf : F.Regular k) (h : RenameEq s t f) :
    (F.rename h).Regular k :=
  ⟨hf.linear.rename h, hf.hasGood.rename h⟩

namespace Probes.Good
variable [A.Ntensor] [DegreeSubstAPI] [DegreeAPI] {P : Probes E A.N}

theorem dH_fits_rename (hp : P.Good k.N) (hf : F.Regular k) (h : RenameEq s t f) (W : Width) :
    QPair.Fits t s (graphW s f).adj
      (P.dH (F.rename h) (pullW (graphW s f) W)) (P.dH F W) := by
  obtain ⟨V,hV⟩ := hf.hasGood
  have hw : (pullW (graphW s f) W).In t := h.graph_on.2.pullW
  have e := hp.dH_fits_any hf.linear (hV.changeGood_rename_pull h) hw
  rw [h.back_project, (hp.degree.reads hf _).uniq (hp.degree.reads hf W).project_restrict] at e
  exact e

theorem dH_rename (hp : P.Good k.N) (hf : F.Regular k) (h : RenameEq s t f)
    (W : Width) {i j} (hi : i ∈ s) (hj : j ∈ s) :
    (P.dH (F.rename h) (pullW (graphW s f) W)).entry (f i) (f j) =
      (P.dH F W).entry i j :=
  (hp.dH_fits_rename hf h W).entry_rename h hi hj

end Probes.Good
end OAI.NumberTheory.BSD
