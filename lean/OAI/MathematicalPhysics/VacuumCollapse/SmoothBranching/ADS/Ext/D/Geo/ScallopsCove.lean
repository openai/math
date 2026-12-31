module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Chord
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.ScallopsLap
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Shore

/-!
# Pocket and launch preliminaries

Little domain and extent checks in preparation for reading chords
and making estimates in pocket units.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

/-!
## Lap and Price

If the error has strictly better price than the chosen unit, one
has a lap-equality.
-/

section

open ZoomCalc

variable [Zoom] {x y d : K} {p : ℝ}

theorem LapEq.of_high (h : High p (x-y)) (g : Low p d) :
    LapEq d x y := by
  intro r hr
  have hpos : 0 < K.real r := map_zero K.real ▸ K.real_strictMono hr
  have a := (ExactPrice.real hr.ne').low.mul g
  rw [zero_add] at a
  simpa only [abs_mul, abs_of_pos hpos] using (h.abs_lt a).le

theorem lap_zero (h : High p x) (g : Low p d) :
    LapEq d x 0 :=
  .of_high (by rwa [sub_zero]) g

theorem lap_unit (h : High 0 x) : LapEq 1 x 0 :=
  lap_zero h ExactPrice.one.low

theorem LapEq.price (h : LapEq d x y) (g : Price p d) : Price p (x-y) :=
  g.of_abs_le (by simpa only [map_one, one_mul] using h 1 one_pos)

end

open scoped Shore

open ZoomCalc

open T.Glide

variable [Zoom]

namespace Cove

theorem pos_low {w : ℝ} {x : K} (h : Pos w x) : Low w x := by
  have u := h.inv.inv (inv_ne_zero h.pos.ne')
  rwa [neg_neg, inv_inv] at u

variable {w : ℝ} {a : Ann K} {X u : Vec K} {x : K}

theorem wide (h : a.Regular w) (hx : High w x) : a.Wide (a.atDepth x) := by
  have high : High 0 (x / a.a) :=
    (hx.div (pos_low h.a)).mono (sub_self w).ge
  unfold Spine.Wide Ann.atDepth
  kshore [lap_zero high (pos_low h.wide), h.wide.pos, h.pdag, h.quiet_small, h.near_small]

theorem band (h : a.Regular w) (hu : High w (u 2)) : u ∈ a.pocketBand :=
  wide h hu

theorem tube (h : a.Regular w) (hX : High w (a.level X)) : X ∈ a.tube := by
  have g := wide h hX
  rw [Ann.level, a.atDepth_x h.a.pos.ne'] at g
  exact g

theorem level (h : a.Regular w) (hu : u ∈ a.pocketBand) :
    a.level (a.pocketChart u) = u 2 :=
  (congrArg a.x (h.pitch_chart (q := a.pocket u) hu)).trans (a.x_atDepth h.a.pos.ne' _)

theorem mink_eq : Meridian.mink = keta 4 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem close (h : a.Regular w) (hu : u ∈ a.pocketBand) : Meridian.Close (a.gPocket u) where
  symm := h.pocket_symm hu
  bound i j := by rw [mink_eq]; exact (h.close hu i j).trans (by norm_num)

end Cove

namespace Pattern.Valid

variable {p : Pattern} (h : p.Valid)
include h

theorem cost_lt_broad : p.cost < p.broad := by
  unfold broad
  linarith only [h.buffer_ge, h.cost_pos]

theorem band_region {u y} (hu : u ∈ p.region y) : u ∈ p.b.pocketBand :=
  Cove.band h.regular (hu.1.mono h.cost_lt_broad.le)

theorem close_center (y) : Meridian.Close (p.centerMetric y) :=
  Cove.close h.regular (Cove.band h.regular (High.zero))

theorem isDirection_center [MeridianTheory] (y : K) {k : K} (hk : k ∈ Set.Icc 0 5) :
    Meridian.IsDirection (p.centerMetric y) false (k * p.d.pi) :=
  MeridianTheory.isDirection (h.close_center y) _ (by
    kshore [lap_unit (h.pi.price.high h.pitch_pos) * k, hk])

theorem start_speed [MeridianTheory] (y : K) {k : K} (hk : k ∈ Set.Icc 0 5) :
    p.start y k 3 ∈ Set.Icc 0.99 1.01 := by
  have g := (h.isDirection_center y hk).forward_bound 3
  change |p.start y k 3 - 1| ≤ _ at g
  kshore [g]

end Pattern.Valid

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo
