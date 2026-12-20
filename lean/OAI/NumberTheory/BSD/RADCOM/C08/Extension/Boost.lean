module
public import OAI.NumberTheory.BSD.RADCOM.C08.Renew.Spool
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleSplit
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawConv
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Functorial
import OAI.NumberTheory.BSD.RADCOM.C03.Slice.Tensor

/-!
# Boost condition

Preserved under sums and tensoring with a sequence of neutrals of converging rank.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Renew
open Sheet Coh Filter Topology

variable {W : Coh} [W.Here]
variable {A B : W.C.Ob} {X Y : W.G.Cut}

theorem slope_box (x : W.Reg A X) (y : W.Reg B Y) :
    W.slope (W.pre (A ⊞ B) ((W.η.ob A).box (W.η.ob B) X Y)) =
    W.slope (W.pre A X) + W.slope (W.pre B Y) := by
  have p := x.preSlice
  have q := y.preSlice
  rw [(x.box y).slope_pre, ← W.slope_plus x.bundle_pre y.bundle_pre]
  refine Eq.trans ?_ (p.plus q).slope_eq.symm
  rw [p.eta_plus q, p.eta.lo_plus q.eta, p.eta.hi_plus q.eta,
    x.eta_preSlice, y.eta_preSlice, Ob.hi_subSlice x.le, Ob.hi_subSlice y.le,
    Ob.lo_subSlice, Ob.lo_subSlice, Ob.box_bot_bot]
  rfl

theorem slope_mul_full (x : W.Reg A X) (b : W.Bundle B) :
    W.slope (W.pre (A*B) (X * (W.η.ob B).full)) =
    W.slope (W.pre A X) * W.slope B := by
  have p := x.preSlice
  have q := b.whole
  rw [(x.mul b.reg_full).slope_pre, ← W.slope_mul x.bundle_pre b]
  refine Eq.trans ?_ (p.mul q).slope_eq.symm
  rw [p.eta_mul q, W.eta_whole, p.eta.lo_mul_whole, Slice.hi_mul,
    x.eta_preSlice, Ob.hi_subSlice x.le, Ob.lo_subSlice, Ob.hi_whole, Cut.bot_mul_cut]
  rfl

theorem put_mul_full (x : W.Reg A X) (b : W.Neutral B) (t) :
    (W.slope (W.pre (A*B) (X * (W.η.ob B).full))).put t =
    W.r B * (W.slope (W.pre A X)).put t := by
  rw [slope_mul_full x b.bundle, b.slope_eq]
  have one (z : SLaw) : z.scale 1 = z := SLaw.ext (by simp [SLaw.μ_scale])
  conv_lhs => rw [← one (W.slope (W.pre A X))]
  rw [SLaw.scale_mul_scale _ _ zero_le_one, one_mul, mul_one, SLaw.put_scale _ (W.r_nonneg _)]

namespace Boosted
variable {ι : Type*} {U : Ultrafilter ι} {c : ι → ℝ}
variable {s t : ι → W.C.Slice} {b : ι → W.C.Ob} {r : ℝ}

theorem plus (hs : Boosted U c s) (ht : Boosted U c t)
    (x : ∀ᶠ i in U, W.Sat (s i)) (y : ∀ᶠ i in U, W.Sat (t i)) :
    Boosted U c (fun i => s i ⊞ t i) := by
  intro r
  have h := (hs r).add (ht r)
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [x,y] with i x y
  rw [x.eta_plus y, x.eta.lo_plus y.eta,
    Slice.host_plus, Map.host_slice, Map.host_slice,
    slope_box x.reg_lo y.reg_lo, SLaw.put_add]

theorem right (hs : Boosted U c s) (x : ∀ᶠ i in U, W.Sat (s i))
    (y : ∀ᶠ i in U, W.Neutral (b i)) (rk : Tendsto (fun i => W.r (b i)) U (𝓝 r)) :
    Boosted U c (fun i => s i * (b i).whole) := by
  intro a
  have h := rk.mul (hs a)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [x,y] with i x y
  rw [x.eta_mul y.bundle.whole, W.eta_whole, x.eta.lo_mul_whole]
  exact (put_mul_full x.reg_lo y _).symm

end Boosted
end OAI.NumberTheory.BSD.RADCOM.Renew
