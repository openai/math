module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Functorial
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Segment
public import OAI.NumberTheory.BSD.RADCOM.C03.Slice.Defs
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Interval
import OAI.NumberTheory.BSD.RADCOM.Pressure.Slice
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.IntMul
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Optimizer
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawConv

/-! Slicing and tensor compatibility of canonical cuts. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet

variable {W : Coh} [W.Metric] {A B : W.C.Ob} {X Y : W.G.Cut} {s t : ℝ}

lemma Reg.segment (hx : W.Reg A X) (hy : W.Reg A Y) (le : X ≤ Y) :
    (W.D A).Segment X Y :=
  hx.bundle.good.segment hx hy le

lemma Reg.leftSeg (hx : W.Reg A X) : (W.D A).Segment ⊥ X :=
  hx.bundle.good.left hx

lemma Reg.rightSeg (hx : W.Reg A X) : (W.D A).Segment X (W.η.ob A).full :=
  hx.bundle.fullOn.right hx

variable {z : W.C.Slice}

lemma Sat.segment (h : W.Sat z) :
    (W.D z.host).Segment (W.η.slice z).lo (W.η.slice z).hi :=
  h.reg_lo.segment h.reg_hi (W.η.slice z).lo_le_hi

lemma Sat.slope_eq (h : W.Sat z) :
    W.slope z.obj = (W.D z.host).seg (W.η.slice z).lo (W.η.slice z).hi :=
  Deg.slope_congr fun t => (h.H t).trans (h.segment.H_interval t).symm

namespace Reg
variable (hx : W.Reg A X)
include hx

lemma slope_cell (hy : W.Reg A Y) (le : X ≤ Y) :
    W.slope (W.cell A X Y) = (W.D A).seg X Y :=
  Deg.slope_congr fun t => (hx.H_cell hy le t).trans
    ((hx.segment hy le).H_interval t).symm

lemma slope_pre :
    W.slope (W.pre A X) = (W.D A).seg ⊥ X := by
  have h := hx.preSlice.slope_eq
  rwa [hx.eta_lo_preSlice, hx.eta_hi_preSlice] at h

lemma slope_post :
    W.slope (W.post A X) = (W.D A).seg X (W.η.ob A).full := by
  have h := hx.postSlice.slope_eq
  rwa [hx.eta_lo_postSlice, hx.eta_hi_postSlice] at h

lemma opt_iff :
    (W.D A).Opt t X ↔
      (W.slope (W.pre A X)).Lower t ∧ (W.slope (W.post A X)).Upper t := by
  rw [hx.slope_pre, hx.slope_post, hx.bundle.fullOn.split_iff hx]

lemma call_subadd (t) :
    (W.slope A).call t ≤
      (W.slope (W.pre A X)).call t + (W.slope (W.post A X)).call t := by
  rw [hx.slope_pre, hx.slope_post, slope, ← hx.bundle.fullOn.seg]
  exact hx.leftSeg.call_subadd hx.rightSeg t

lemma put_subadd (t) :
    (W.slope A).put t ≤
      (W.slope (W.pre A X)).put t + (W.slope (W.post A X)).put t := by
  rw [hx.slope_pre, hx.slope_post, slope, ← hx.bundle.fullOn.seg]
  exact hx.leftSeg.put_subadd hx.rightSeg t

lemma call_post_le_iff {b} :
    (W.slope (W.post A X)).call t ≤ b ↔
      ∀ Y, W.Reg A Y → X ≤ Y → (W.D A).score t Y - (W.D A).score t X ≤ b := by
  rw [hx.slope_post, hx.rightSeg.call, sub_le_iff_le_add, hx.rightSeg.H_le_iff]
  constructor
  · exact fun h Y y le => sub_le_iff_le_add.mpr (h Y ⟨y,le,y.le⟩)
  · exact fun h Y y => sub_le_iff_le_add.mp (h Y y.1 y.2.1)

lemma le_hi (h : (W.slope (W.pre A X)).Lower t) : X ≤ W.hi A t := by
  rw [hx.slope_pre, hx.leftSeg.lower_iff] at h
  exact hx.bundle.good.le_hi_of_score hx (fun y hy le => h y hy ⟨bot_le,le⟩)

lemma lo_le (h : (W.slope (W.post A X)).Upper t) : W.lo A t ≤ X := by
  rw [hx.slope_post, hx.rightSeg.upper_iff] at h
  exact hx.bundle.good.lo_le_of_score hx (fun y hy le => h y hy ⟨le,hx.bundle.fullOn.le hy⟩)

end Reg

lemma split (o : (W.D A).Opt t X) :
    W.slope A = W.slope (W.pre A X) + W.slope (W.post A X) := by
  have x : W.Reg A X := o.1
  rw [x.slope_pre, x.slope_post]
  exact x.bundle.fullOn.split o

namespace Bundle
variable (a : W.Bundle A)
include a

lemma lower_hi (t) : (W.slope (W.pre A (W.hi A t))).Lower t :=
  ((a.reg_hi t).opt_iff.mp (a.good.hi_opt t)).1

lemma upper_hi (t) : (W.slope (W.post A (W.hi A t))).Upper t :=
  ((a.reg_hi t).opt_iff.mp (a.good.hi_opt t)).2

lemma lower_lo (t) : (W.slope (W.pre A (W.lo A t))).Lower t :=
  ((a.reg_lo t).opt_iff.mp (a.good.lo_opt t)).1

lemma upper_lo (t) : (W.slope (W.post A (W.lo A t))).Upper t :=
  ((a.reg_lo t).opt_iff.mp (a.good.lo_opt t)).2

end Bundle

lemma Integral.im_le_hi {f} (i : W.Integral A B f) (l : (W.slope A).Lower t) :
    f.im ≤ W.hi B t := by
  have e := i.map_hi t
  rwa [i.left.lower_iff_hi.mp l, f.map_full i.on.src] at e

lemma Integral.lo_le_ker {f} (i : W.Integral A B f) (h : (W.slope B).Upper t) :
    W.lo A t ≤ f.ker := by
  have e := i.lo_le_comap t
  rwa [i.right.upper_iff_lo.mp h, Arr.comap_bot] at e

variable [W.Strict] [W.TensorCompat]

lemma Reg.mul_le_hi (x : W.Reg A X) (y : W.Reg B Y)
    (hx : (W.slope (W.pre A X)).Lower s) (hy : (W.slope (W.pre B Y)).Lower t) :
    X * Y ≤ W.hi (A*B) (s+t) := by
  have ix := W.integral x.bundle_pre x.bundle (W.inc_on A X) x.eta_inc
  have iy := W.integral y.bundle_pre y.bundle (W.inc_on B Y) y.eta_inc
  rw [← Ob.im_incl x.le, ← Ob.im_incl y.le, ← Arr.im_mul]
  apply (ix.mul iy).im_le_hi
  rw [W.slope_mul x.bundle_pre y.bundle_pre]
  exact hx.mul hy

lemma TensorCompat.hi_mul (ha : W.Bundle A) (hb : W.Bundle B) (s t) :
    W.hi A s * W.hi B t ≤ W.hi (A*B) (s+t) :=
  (ha.reg_hi s).mul_le_hi (hb.reg_hi t) (ha.lower_hi s) (hb.lower_hi t)

end OAI.NumberTheory.BSD.RADCOM.Coh
