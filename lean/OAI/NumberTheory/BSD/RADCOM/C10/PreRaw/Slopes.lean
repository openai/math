module
public import OAI.NumberTheory.BSD.RADCOM.C10.PreRaw.Live
public import OAI.NumberTheory.BSD.RADCOM.C10.Assembly.Grown
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Segment
import OAI.NumberTheory.BSD.RADCOM.Pressure.Sliced
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Slice
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Box
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawConv
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Twist
import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Tensor

/-!
# Horizontal slopes on slices; split-slope formula for slots
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet Diag OAI.NumberTheory.HeckeWeil.AR
open scoped Quaternion

set_option linter.unusedSectionVars false

variable [UPTheory]
namespace Engine
variable [Pack.Theory.{1}] [Coh.ChartTheory]
variable {C C' J A : Type} [Fintype C] [Fintype C'] [Fintype J] [Fintype A]

variable [Nonempty C] [Nonempty A]
open Cfg

variable {E : Engine}

theorem whole_zero (E : Engine) (y) (c : C → E.Mode) :
    E.whole y c 0 = E.r.letterObj c (E.ext y) :=
  Coh.Place.shift_zero ..

theorem wholeH (E : Engine) (y) (x : QCol C) :
    E.D.D (E.whole y (allH x) 0) = E.S.h C y x := by
  rw [E.whole_zero, E.seated.degree]

namespace Live
variable {p : E.P C} {a : A ↪ C} (h : E.Live p a)
include h

theorem sliced_h (x) (t) :
    (((E.S.read a p.y).h x).shift t).Sliced p.s (E.D.D (E.obj p (allH (pad a x)) t)) := by
  have k := h.sliced (E.atH a x) t
  have i := E.whole_h p.y a x t
  exact ⟨h.slice, h.lo.reg x, h.hi.reg x, fun u => by rw [k.reg, i.iff], fun hu => by
    rw [k.deg hu, i.eq (k.pull hu), i.eq k.lo]⟩

theorem slope (x) (t) :
    E.D.slope (E.obj p (allH (pad a x)) t) =
      (((E.S.read a p.y).h x).seg p.s.lo p.s.hi).shift t := by
  have g := ((E.law.read a p.y).full x).toGood
  have s := g.segment (h.lo.reg x) (h.hi.reg x) p.s.lo_le_hi
  refine Deg.slope_eq fun u => ?_
  rw [SLaw.call_shift, s.call, (h.sliced_h x t).H (g.closedLaw.toFeasible.shift _),
    Deg.score_shift, ← Deg.H_shift]
  rfl

end Live

private theorem sliced_slope {U V : E.D.C.Ob} {s} (h : E.D.chart.Sliced U s V) :
    (E.D.D U).seg s.lo s.hi = E.D.slope V := by
  have g := Coh.chart_closed _ h.ok_src
  have k := h.sliced (Coh.chart_law _)
  have q := g.segment k.lo k.hi s.lo_le_hi
  exact (Deg.slope_eq fun t => (k.H g.closedLaw.toFeasible t).trans (q.call t).symm).symm

private theorem moved {U V B : E.D.C.Ob} {s} (h : E.D.chart.Sliced U s V)
    {f} (i : E.D.chart.Isom B U f) :
    (E.D.D B).seg (f.comap s.lo) (f.comap s.hi) = E.D.slope V := by
  have g := Coh.chart_law E.D
  have q := sliced_slope (h.postHost g (i.inv g).toTight i.iso.inv.mono)
  rwa [Slice.lo_postHost, Slice.hi_postHost, i.iso.map_inv, i.iso.map_inv] at q

private theorem choose_slice {y x} {a : Ends E.D.G.Cut}
    (ha : a.Regular (E.S.h C y x)) :
    ∃ s V, E.D.chart.Sliced (E.whole y (allH x) 0) s V ∧ s.lo = a.lo ∧ s.hi = a.hi := by
  rw [← E.wholeH] at ha
  let X := E.D.η.ob (E.whole y (allH x) 0)
  have g := Coh.chart_law E.D
  have e : a.hi ≤ X.full := g.le ha.2.2
  have l : (X.slice a.lo a.hi).lo = a.lo := Ob.lo_slice ha.1 e
  have r : (X.slice a.lo a.hi).hi = a.hi := Ob.hi_slice e
  refine ⟨_, _, (Coh.chart_full E.D).slice g
    ⟨X.valid_slice .., rfl, ?_, ?_⟩, l, r⟩
  · rw [l]; exact ha.2.1
  · rw [r]; exact ha.2.2

private theorem allH_comp (E : Engine) (x : QCol J) (f : C → J) :
    ((allH x ∘ f) : C → E.Mode) = allH (QMat.select f * x) := by
  funext i; unfold allH; rw [QMat.select_mul_apply]; rfl

private theorem as_seg (a : Ends E.D.G.Cut) (y) (x : QCol C) :
    a.slope (E.S.h C y x) =
      (E.D.D (E.whole y (allH x) 0)).seg a.lo a.hi := by
  rw [E.wholeH]; rfl

theorem split_slope (E : Engine) : E.S.SplitSlope where
  rename e y x a := by
    dsimp only; intro ha
    obtain ⟨s,V,h,l,r⟩ := choose_slice ha
    have i := E.rename e y (allH x) 0
    rw [E.allH_comp] at i
    rw [as_seg, as_seg, ← l, ← r, sliced_slope h]
    have q := moved h i
    rw [l,r] at q
    exact q
  peel e y z x a b := by
    dsimp only; intro ha hb
    obtain ⟨s,V,h,l,r⟩ := choose_slice ha
    obtain ⟨t,W,k,l',r'⟩ := choose_slice hb
    have i := E.peel e y z (allH x) 0 0
    rw [E.allH_comp, E.allH_comp, add_zero] at i
    rw [as_seg, as_seg, as_seg, ← l, ← r, ← l', ← r', sliced_slope h, sliced_slope k,
      ← Coh.slope_mul E.D h.ok_tgt k.ok_tgt]
    have g := Coh.chart_law E.D
    have q := moved ((Coh.chart_monoidal E.D).sliced g g g h k) i
    rw [h.valid.lo_mul k.valid, Slice.hi_mul, l, r, l', r'] at q
    exact q

end Engine
end OAI.NumberTheory.BSD.RADCOM.C10
