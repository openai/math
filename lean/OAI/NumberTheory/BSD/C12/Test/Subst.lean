module
public import OAI.NumberTheory.BSD.C12.Test.API
public import OAI.NumberTheory.BSD.C06.Lex.WidthMove
public import OAI.NumberTheory.BSD.C12.Test.Pre

/-!
# Width change on volume forms

Use `hp.H_fits`, `hp.H_change`, `hp.H_shift`, `hp.H_shrink`.
`ChangeGood` at *some* width suffices to get formulas at every width.
-/

public noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage OAI.NumberTheory.RankCircuits.EC

namespace OAI.NumberTheory.BSD.Probes
open EP

variable [AG.stage.GradeAPI]

class SubstAPI : Prop where
  xp {E : Geo} {C : Stage} [C.Tensor] [C.TensorFlat] [C.TensorVol]
    {P : Probes E C} {k : C.KLin Kalg} (hp : P.Good k)
    {s s'} {F : LexMod (widthChart E s') C} {c : WidthAffine s s'}
    (lin : F.IsLinear k.toScalars) {V} (ch : F.ChangeGood c V)
    {T} (hT : Bunch T) (d : Disjoint s (axes T)) (d' : Disjoint s' (axes T)) :
    P.xp k (F.change c) T = pre (c.A + projW (axes T)) (shift c.T • P.xp k F T)

namespace Good
variable {E : Geo} {C : Stage} [C.Tensor] [C.TensorFlat] [C.TensorVol]
  {P : Probes E C} {k : C.KLin Kalg} (hp : P.Good k)
  {s s' : Scope} {F : LexMod (widthChart E s') C} {c : WidthAffine s s'}
  (lin : F.IsLinear k.toScalars) {V W : Width} (ch : F.ChangeGood c V)
  [SubstAPI]

include hp lin ch

theorem xp_change {T} (hT : Bunch T) (d : Disjoint s (axes T)) (d' : Disjoint s' (axes T)) :
    P.xp k (F.change c) T = pre (c.A + projW (axes T)) (shift c.T • P.xp k F T) :=
  SubstAPI.xp hp lin ch hT d d'

variable [API]

theorem H_fits_any (hw : W.In s) :
    QPair.Fits s s' c.A (P.H (F.change c) W)
      (P.H F (pullW c.A (projectWidth W) + c.T)) := by
  have hr : F.Regular k := ⟨lin, ch.good.hasGood⟩
  have hr' : (F.change c).Regular k := ⟨lin.pre (c.isLinear_pre E), ch.change_good.hasGood⟩
  apply (hp.api.reads hr' W).fits hw c.subst.toRealSubst c.shape c.valid.2
    (hp.api.reads hr _)
  intro t d d'
  rw [← hp.api.xp_singleton hr' d, ← hp.api.xp_singleton hr d',
    hp.xp_change lin ch (Bunch.singleton _) (by rwa [axes_singleton]) (by rwa [axes_singleton]),
    axes_singleton]

theorem H_fits (hw : GoodWidthIn s W) :
    QPair.Fits s s' c.A (P.H (F.change c) W) (P.H F (c.wt W)) := by
  simpa only [c.wt_eq hw, hw.1.toRealWidth.projectWidth_eq] using hp.H_fits_any lin ch hw.2

theorem H_change (hw : GoodWidthIn s W)
    {i j} (hi : i ∈ s) (hj : j ∈ s) (di : i.div = true) (dj : j.div = true) :
    (P.H (F.change c) W).entry i j =
      P.H F (c.wt W) (MarkRow.toQ (c.A.rf i)) (MarkRow.toQ (c.A.rf j)) :=
  (hp.H_fits lin ch hw).entry hi hj di dj

omit ch

theorem H_shrink (h : s ⊆ s') (hv : GoodWidthIn s V) (hf : F.Good V)
    (hw : GoodWidthIn s W) {i j} (hi : i ∈ s) (hj : j ∈ s) :
    (P.H (F.shrink h) W).entry i j = (P.H F W).entry i j := by
  have e := (hp.H_fits lin (hf.changeGood_shrink h hv) hw).entry_proj hi hj
  rw [WidthAffine.incl_wt, hw.2.pullW_proj] at e
  exact e

omit lin

theorem H_shift (hf : F.Regular k) (ht : GoodWidthIn s' V)
    (hw : GoodWidthIn s' W) :
    P.H (F.shift ht) W = P.H F (W + V) := by
  obtain ⟨U,hU⟩ := hf.hasGood
  have hex : F.ChangeGood (.shift ht) (U - V) :=
    LexMod.Good.changeGood_shift ht (by rwa [sub_add_cancel])
  exact (hp.H_fits hf.linear hex hw).eq

end Good
end OAI.NumberTheory.BSD.Probes
