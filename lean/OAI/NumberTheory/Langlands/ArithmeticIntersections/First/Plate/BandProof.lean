module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.RealizationScreenBands
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Plate.Run
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Machine.Invoiced.Invoice
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.BandShoot
import OAI.NumberTheory.Langlands.InkBand
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.ShowsPP
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Bin

/-! # The interval theorem on a plate -/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First
open OrdFrame EN
namespace Plate

open ArithmeticGeometry.Langlands

private lemma small {F : GField} (b : Bin F) {u : ℝ} (hw : b.h * Real.log 2 < u) :
    b.profile.mass ≤ u := by
  calc
    _ ≤ b.μ := b.mass ▸ le_mul_of_one_le_left b.profile.mass_nonneg
      (by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F))
    _ ≤ _ := (mul_le_mul_of_nonneg_left
      (b.narrow.trans (by linarith [Real.log_two_gt_d9])) b.h_pos.le).trans hw.le

variable [Fire] [BoxBranchAPI] [ReadTheory]
  {o : OrdFrame} {B : Base} {T : PlaceTower} {C : GField → ℝ}
  {N : Sky o.kit B.R} [B.Regular] [N.Good] [N.Grouped] [B.R.Grouping] [B.R.GroupingEval]
  (P : Plate N T C)
  (full : P.machine.Full) (bill : P.machine.Invoiced)
  {n : ℕ} (b : Bin (T.K n)) (m : o.Axes) (w : o.Width)
  (hw : b.h * Real.log 2 < w.w)

local notation "W" => bandWorld T N n
local notation "X" =>
  Em.state (P.console.ink (P.machine.slot (T.K n) m w b.profile))

include full hw

omit [BoxBranchAPI] [ReadTheory] [N.Grouped] [B.R.Grouping] [B.R.GroupingEval] in
lemma band_lon : lon X = m.ρ * b.μ := by
  refine (P.console.ink_rank _).trans ((full.slot_rank b.step).trans ?_)
  rw [min_eq_right (small b hw), Axes.r,mul_assoc,b.mass]

lemma band_kernel (p : Nat.Primes) (v : AbovePrime (T.K n) p)
    (t : ℝ) (ht : 0 ≤ t) (U : o.Width) (hu : Band.Precision b p t U) :
    Band.FullKernel (views T n) (cameras P.screen n) b m w p v t U X := by
  let L := P.console.disk v
  let r := bar (views T n p v) b.profile
  have h : L.Works r := ⟨P.run trivial v, bar_good b.step⟩
  have hx : r.Exact U t := ⟨hu.1, b.precise _ hu.1 hu.2⟩
  have face :
      Band.digit (views T n) (cameras P.screen n) b m p v t U =
        (L.face (L.entry r m U 0 t)).state :=
    (h.face_read ht hx).symm
  have hc : IsCut _ X := P.console.ink_cut _
  refine ⟨hx.2, ?_, ?_, ?_, P.console.reduce_segment v hc ht,
    (P.console.reduce_lon v hc ht).trans (by rw [P.band_lon full b m w hw]),?_⟩
  · exact slot_valid _ m U b.step ht
  · rw [face]
    exact L.face_segment ht _
  · rw [face,Disk.face_lon]
    refine (h.fit m (U := U) (by rwa [sub_zero]) ht).trans ?_
    rw [sub_zero, bar_size, Axes.r, mul_assoc m.ρ, b.mass]
  · intro y hy
    have e : Band.reduce W X v.1 t = (L.face (L.entry r m w 0 t)).state :=
      (P.console.reduce_ink v _ t).trans
        (congrArg (fun z => (L.face z).state) (P.strip full le_rfl v b.step (small b hw) ht))
    rw [e]
    exact (h.entry_test ht hx y).trans (and_iff_right hy.low) |>.symm

include bill

lemma solution :
    Band.Solution (views T n) (cameras P.screen n) b m w
      (P.screen.shot ⟨⟨_,b,m,w⟩,hw⟩) := by
  have cost : N.height X = Band.price b m w :=
    (P.console.ink_height _).trans (bill.band_of_active m w b hw)
  have key (y) (hy : Band.Candidate (views T n) (cameras P.screen n) b m w y) :
      X = y := by
    obtain ⟨p,v,h⟩ := hy.passes
    apply P.console.unique v (P.console.ink_cut _) hy.cut
      (cost.trans_lt (EReal.coe_lt_top _)) hy.finite
      ((P.band_lon full b m w hw).trans hy.codim.symm)
    intro t
    obtain ⟨s,hs,U,hu,u⟩ := h (max t 0)
    obtain ⟨lt,pos⟩ := max_lt_iff.mp hs
    exact ⟨s,lt,((P.band_kernel full b m w hw p v s pos.le U hu).kernel
      (P.console.reduce_segment v hy.cut pos.le)).mp u⟩
  have hc := P.candidate b m w hw
  refine ⟨hc,?_,?_,?_,fun y hy => (key y hy).symm.trans (key _ hc)⟩
  · rw [← key _ hc]
    exact cost
  · rw [← key _ hc]
    exact (P.console.ink_height _).trans_le (bill.band_upper m w b)
  · rw [← key _ hc]
    exact fun p v t ht => P.band_kernel full b m w hw p v t ht.le

omit hw

public theorem screenBands : ScreenBands P.screen where
  pp _ _ v := showsPP (P.run trivial v)
  intervals _ := {
    rate := P.console.rated
    weight _ := Base.Regular.weight ..
    model _ v := P.run trivial v
    precisions b p t :=
      ⟨_,(Case.mk _ b o.stdAxes (o.width 0)).gauge_precision p t⟩
    interval b m w hw := ⟨_,P.solution full bill b m w hw⟩
  }
  shot _ b m w hw := P.solution full bill b m w hw

end Plate
end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
