module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleSplit
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Attainment
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawConv
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Interval
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.IntMul
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Cross
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.ProductTopology

/-!
# Tensor cuts

Given compatibility of bundle slopes with tensor, we have lower
(`hi_mul`) and upper (`lo_cross`) triangle bounds for tensor cuts. All
versions with one input or the other taking strict inequality follow by
one-sided continuity. In particular tensor by semistable objects just
shifts both cut systems.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet Filter Topology

variable {W : Coh} [W.Metric] [W.Strict] [W.TensorCompat]
  {A B : W.C.Ob} {X Y : W.G.Cut} {s t : ℝ}

lemma Reg.lo_le_cross (x : W.Reg A X) (y : W.Reg B Y)
    (hx : (W.slope (W.post A X)).Upper s) (hy : (W.slope (W.post B Y)).Upper t) :
    W.lo (A*B) (s+t) ≤ (W.η.ob A).cross (W.η.ob B) X Y := by
  have ix := W.integral x.bundle x.bundle_post (W.proj_on A X) x.eta_proj
  have iy := W.integral y.bundle y.bundle_post (W.proj_on B Y) y.eta_proj
  have h := (ix.mul iy).lo_le_ker
    (by rw [W.slope_mul x.bundle_post y.bundle_post]; exact hx.mul hy)
    (t := s+t)
  rwa [(Ob.epi_proj ..).ker_mul (Ob.epi_proj ..), Ob.ker_proj x.le, Ob.ker_proj y.le,
    Ob.src_proj, Ob.src_proj] at h

namespace TensorCompat

variable (a : W.Bundle A) (b : W.Bundle B) (s t : ℝ)
include a b

lemma lo_cross :
    W.lo (A*B) (s+t) ≤ (W.η.ob A).cross (W.η.ob B) (W.lo A s) (W.lo B t) :=
  (a.reg_lo s).lo_le_cross (b.reg_lo t) (a.upper_lo s) (b.upper_lo t)

lemma hi_cross_hi_lo :
    W.hi (A*B) (s+t) ≤ (W.η.ob A).cross (W.η.ob B) (W.hi A s) (W.lo B t) := by
  unfold Ob.cross
  apply ge_of_tendsto (((a.good.lo_left s).mul tendsto_const_nhds).sup_nhds tendsto_const_nhds)
  filter_upwards [self_mem_nhdsWithin] with u (hu : u < s)
  exact ((a.mul b).good.lo_hi (show u+t < s+t by gcongr)).trans (lo_cross a b u t)

lemma hi_cross_lo_hi :
    W.hi (A*B) (s+t) ≤ (W.η.ob A).cross (W.η.ob B) (W.lo A s) (W.hi B t) := by
  unfold Ob.cross
  apply ge_of_tendsto (tendsto_const_nhds.sup_nhds (tendsto_const_nhds.mul (b.good.lo_left t)))
  filter_upwards [self_mem_nhdsWithin] with u (hu : u < t)
  exact ((a.mul b).good.lo_hi (show s+u < s+t by gcongr)).trans (lo_cross a b s u)

lemma hi_cross :
    W.hi (A*B) (s+t) ≤ (W.η.ob A).cross (W.η.ob B) (W.hi A s) (W.hi B t) :=
  (hi_cross_lo_hi a b s t).trans (Ob.cross_mono _ _ (a.good.lo_le_hi s) le_rfl)

lemma lo_mul_hi : W.lo A s * W.hi B t ≤ W.lo (A*B) (s+t) := by
  apply le_of_tendsto ((a.good.hi_right s).mul tendsto_const_nhds)
  filter_upwards [self_mem_nhdsWithin] with u (hu : s < u)
  exact (hi_mul a b u t).trans ((a.mul b).good.lo_hi (show s+t < u+t by gcongr))

lemma hi_mul_lo : W.hi A s * W.lo B t ≤ W.lo (A*B) (s+t) := by
  apply le_of_tendsto (tendsto_const_nhds.mul (b.good.hi_right t))
  filter_upwards [self_mem_nhdsWithin] with u (hu : t < u)
  exact (hi_mul a b s u).trans ((a.mul b).good.lo_hi (show s+t < s+u by gcongr))

lemma lo_mul : W.lo A s * W.lo B t ≤ W.lo (A*B) (s+t) :=
  (mul_le_mul' (a.good.lo_le_hi s) le_rfl).trans (hi_mul_lo a b s t)

end TensorCompat

namespace Semi
open TensorCompat

omit [W.Strict] [W.TensorCompat] in
lemma lo_eq (a : W.Semi A s) : W.lo A s = ⊥ := a.bundle.upper_iff_lo.mp a.upper

omit [W.Strict] [W.TensorCompat] in
lemma hi_eq (a : W.Semi A s) : W.hi A s = (W.η.ob A).full := a.bundle.lower_iff_hi.mp a.lower

lemma hi_left (a : W.Semi A s) (b : W.Bundle B) (t) :
    W.hi (A*B) (s+t) = (W.η.ob A).full * W.hi B t := by
  apply le_antisymm
  · simpa only [a.lo_eq, Ob.cross_bot_left] using hi_cross_lo_hi a.bundle b s t
  · rw [← a.hi_eq]; exact hi_mul a.bundle b s t

lemma lo_left (a : W.Semi A s) (b : W.Bundle B) (t) :
    W.lo (A*B) (s+t) = (W.η.ob A).full * W.lo B t := by
  apply le_antisymm
  · simpa only [a.lo_eq, Ob.cross_bot_left] using lo_cross a.bundle b s t
  · rw [← a.hi_eq]; exact hi_mul_lo a.bundle b s t

lemma hi_right (b : W.Semi B t) (a : W.Bundle A) (s) :
    W.hi (A*B) (s+t) = W.hi A s * (W.η.ob B).full := by
  apply le_antisymm
  · simpa only [b.lo_eq, Ob.cross_bot_right] using hi_cross_hi_lo a b.bundle s t
  · rw [← b.hi_eq]; exact hi_mul a b.bundle s t

lemma lo_right (b : W.Semi B t) (a : W.Bundle A) (s) :
    W.lo (A*B) (s+t) = W.lo A s * (W.η.ob B).full := by
  apply le_antisymm
  · simpa only [b.lo_eq, Ob.cross_bot_right] using lo_cross a b.bundle s t
  · rw [← b.hi_eq]; exact lo_mul_hi a b.bundle s t

end Semi
end OAI.NumberTheory.BSD.RADCOM.Coh
