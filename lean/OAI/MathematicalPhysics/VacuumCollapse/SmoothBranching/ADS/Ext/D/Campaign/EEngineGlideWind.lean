module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DEEngineGlideTour
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Legacy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.GRatesRaised
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DScopeRates

/-!
# Trips in the earlier-layer dynamics

Each ride in the legacy can be heard via trips, and in fact via
price-restricted trips when the ride scale is expensive. Compare
ADS (support along histories; locality after
elimination on nonempty labels). Here it's a rule on a primitive
operation; no label interpretation needed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign

set_option autoImplicit false

noncomputable section

open ZoomCalc T.Glide E.Place E.Engine Geo
open Silo Silo.Tabs

variable [Request] [Design] [Forecast] [Zoom]

variable {i : G.Issue} {z : Slip} {l : Load} {t : Skein} {wing : Air → Wing K}
  {m : DSL.Move} {band σ : ℝ}

private theorem caps (h : Ride i z l t wing m band σ) (b : Book) (hy : b.yr = i.y) :
    2 * t.diam ≤ b.capDepth l ∧ 2 * t.diam ≤ b.capDepth .full := by
  have s := i.y.nextScale
  have LO : i.y.nextDial.Ldiam ≤ i.y.nextDial.Odiam :=
    mul_le_of_le_one_left s.Odiam_pos.le (by norm_num)
  have price : i.y.nextDialPrices.W < 2 * i.y.nextDialPrices.δ := by
    linarith only [i.y.nextLadder.W_pos, i.y.nextLadder.W_δ]
  have OH : i.y.nextDial.Odiam ≤ i.y.nextDial.Hdiam :=
    ((le_abs_self _).trans ((s.Odiam.price.high price).abs_lt s.Hdiam.low).le).trans
      (abs_of_pos s.Hdiam_pos).le
  have full : 2 * t.diam ≤ b.capDepth .full := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [Book.dial, hy]
    rcases h.earlier.shapes with l | o | d
    · exact l.1.le.trans (LO.trans OH)
    · exact o.1.le.trans OH
    · exact d.1.le
  refine ⟨?_, full⟩
  cases l with
  | bare => exact (h.loaded rfl).elim
  | first =>
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [Book.dial, hy]
    rcases h.earlier.shapes with l | o | d
    · exact l.1.le
    · exact (absurd (o.2.2.symm.trans (h.first rfl)) (by norm_num))
    · exact (absurd (d.2.2.symm.trans (h.first rfl)) (by norm_num))
  | second =>
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [Book.dial, hy]
    rcases h.earlier.shapes with l | o | d
    · exact l.1.le.trans LO
    · exact o.1.le
    · exact (h.second rfl d.2.2).elim
  | full => exact full

private theorem trip [G.Fares] (h : Ride i z l t wing m band σ)
    (b : Book) (hy : b.yr = i.y) (ha : b.ann = i.ann)
    {x y} (e : G.Wx.follows t x y) : Trip b l x y := by
  have s := h.earlier.hops.step e
  obtain ⟨cap, full⟩ := caps h b hy
  constructor
  · intro t _ _
    rw [Book.dial, hy, ha]
    exact s.admit t
  · exact h.loaded
  · rw [ha]; exact .of_le (s.root_le.trans cap)
  · rw [ha]; exact .of_le (s.child_le.trans cap)
  · rw [ha]; exact .of_le (s.root_le.trans full)
  · rw [ha]; exact .of_le (s.child_le.trans full)
  · rw [ha]; exact fun _ => s.fuzzy

private theorem span_le (h : Ride i z l t wing m band σ) : band ≤ t.ζ / 10 := by
  linarith only [h.span, h.funded.yaw, h.funded.limit]

private theorem charge_le (b : Book) : 101 * b.d ≤ b.d * c 7 := by
  have hp : 0 < b.d := b.yr.nextLadder.δ_pos
  eprice [hp]

variable [G.Fares] [G.Restricted]

/-- To match the outputs of a ride in the legacy, it suffices to match
the inputs along trips. If the ride scale is sufficiently expensive,
one may restrict further to short-range dependencies. -/
public theorem Ride.congr_trip (h : Ride i z l t wing m band σ)
    (b : Book) (hy : b.yr = i.y) (ha : b.ann = i.ann)
    (a a' : Air) {f g} (hf : Lifts f) (hg : Lifts g) {x}
    (eq : ∀ y, Trip b l x y →
      (High (b.d * c 7) m.scale → Price (101 * b.d) (y - x)) → f y = g y) :
    Echo.rideOp (fun a => ruling (wing a)) m a f x =
      Echo.rideOp (fun a => ruling (wing a)) m a' g x := by
  by_cases high : High (b.d * c 7) m.scale
  · exact G.Restricted.congr h.earlier.spun h.funded.holds h.made h.legal
      h.quality.band (span_le h) (high.price.mono (charge_le b)) a a' hf hg
      (fun y e p => eq y (trip h b hy ha e) (fun _ => p))
  · have edge : G.Wx.Edge t (Echo.rideOp (fun a => ruling (wing a)) m) :=
      ⟨_, _, _, rfl, h.legal, h.quality.band, span_le h, h.funded.holds, h.made⟩
    exact (h.earlier.hops.hears edge).congr a a' hf hg
      (fun y e => eq y (trip h b hy ha e) (fun p => (high p).elim))

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign
