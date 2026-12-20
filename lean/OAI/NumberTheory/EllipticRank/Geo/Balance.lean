module

public import OAI.NumberTheory.EllipticRank.Geo.Expose

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open FW Housing
open scoped Stage Layer Shape Rise Classical

variable {p : Stage}

open Rise Finset
open scoped BigOperators

theorem atlas (s : Board p) : Atlas p s.gridN where
  fine := by unfold Fine; rises
  cap := by rises

theorem close_av {ι : Type} [Fintype ι] [Nonempty ι] {x : ι → ℝ} {a y : ℝ}
    (h : ∀ i, Close a (x i) y) : Close a (𝔼 i, x i) y := by
  rw [← Fintype.expect_const (ι:=ι) y,Fintype.expect_eq_sum_div_card,
    Fintype.expect_eq_sum_div_card]
  exact (Close.sum (fun i _ => h i)).div_right (Nat.cast_nonneg _)

theorem close_share {X Y : Mask p} {a} (h : Close a (stake X) (stake Y)) :
    Close a (shareCount X) (shareCount Y) := by
  have hp : 0 < 2 * (Fintype.card (Share p):ℝ) := by rises
  simpa only [stake, div_mul_cancel₀ _ hp.ne'] using h.mul_right hp.le

namespace Step

variable (f : Step p)

theorem lost_stake {S} (hs : f.r.Regular f.s.gridN S) :
    stake (f.lost S) ≤ 1/(p.A:ℝ)^100 := by
  rw [lost,f.flag_stake f.source f.r.C_fit]
  have e : (𝔼 a, freq fun g : Grid f.s => ¬ f.r.Good S a (knots 1 g)) ≤ 1/(p.A:ℝ)^120 :=
    expect_le univ_nonempty fun a _ => f.r.loss (atlas f.s).fine hs a
  exact (mul_le_mul_of_nonneg_left e (by rises)).trans (by rises)

/-- Share counts after retention match to high precision. Combine palette
and volume ratios with calibration to prices. -/
theorem balanced (σ : Design p) :
    Close (p.e.s^10) (shareCount (f.testX σ)) (shareCount (f.testZ σ)) := by
  apply close_share
  rw [testX, testZ, f.flag_stake f.source f.r.C_fit, f.flag_stake f.target f.r.R_fit,
    Nat.cast_mul,Nat.cast_ofNat]
  have x := ((valuation f.s).mul
    (f.r.C_close.div_right (Nat.cast_nonneg f.r.I))).mul
    (close_av (fun a => f.r.x_retention (atlas f.s).fine σ a))
  have z := ((valuation f.t).mul_right (by rises : 0 ≤ f.r.R / (2*(f.r.I:ℝ)))).mul
    (close_av (fun _ : f.r.Pass => f.r.z_retention (atlas f.t).fine σ))
  have price : f.t.price = f.s.price * (2*f.r.alpha / (1+f.r.t)^8) := by
    rw [← f.r.price_ratio]
    exact (mul_div_cancel₀ _ f.s.price_pos.ne').symm
  have e : p.scale*f.s.price * (f.r.R/(1+f.r.t)^8/f.r.I) * (p.retained*f.r.alpha) =
      p.scale*f.t.price * (f.r.R / (2*(f.r.I:ℝ))) * p.retained := by
    rw [price]
    ring
  rw [e] at x
  exact (x.trans z.symm).widen (by rises)

/-- Chosen test suite. -/
def suite := (f.r.regular (atlas f.s)).choose

theorem suite_ok : f.r.Regular f.s.gridN f.suite :=
  (f.r.regular (atlas f.s)).choose_spec

theorem lost_bound : stake (f.lost f.suite) ≤ 1/(p.A:ℝ)^100 :=
  f.lost_stake f.suite_ok

end Step
end OAI.NumberTheory.EllipticRank.Geo
