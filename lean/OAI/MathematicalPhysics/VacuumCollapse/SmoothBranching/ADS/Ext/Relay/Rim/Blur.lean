module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim.Ground.Slope
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Tolerance for blurring the cap scores

Over a year, and between years.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

open scoped KSolve
open Ultra ZoomCalc Geod Silo
open ZoomCalc.Cart (size)
open scoped Matrix Short

variable [Zoom]

/-! ## Blur algebra -/

section
variable {x y a b : K}

theorem high_min (h : High 0 (x-y)) (k : High 0 (a-b)) :
    High 0 (min x a - min y b) := by
  apply (h.abs.add k.abs).of_abs_le
  ksolve []

theorem high_max (h : High 0 (x-y)) (k : High 0 (a-b)) :
    High 0 (max x a - max y b) := by
  apply (h.abs.add k.abs).of_abs_le
  ksolve []

theorem high_self (a : K) : High 0 (a-a) := by rw [sub_self]; exact .zero

theorem high_rev (h : High 0 (x-y)) : High 0 (y-x) := by rw [← neg_sub]; exact h.neg

theorem high_clip (h : High 0 (x-y)) : High 0 (clip x - clip y) :=
  high_min (high_self _) (high_max (high_self _) h)

private theorem clip_ignore (x y z : K) (hz : 30 ≤ z) :
    clip (min x (min y z)) = clip (min x y) := by rw [← min_assoc, clip_min hz]

end

variable [Request] [Design] [Forecast] [Block]

namespace Ground
variable [Desk] [Calendar] [Observatory]

namespace Live
variable {p : Ground} {b w} (h : p.Live b w)
include h

/-- Copy the value to the raw renderer on a given pane. -/
theorem link_value (i k) {v} {g : Hy (Cloth ℝ)} (hg : Models (b.nom v) g) :
    Models (p.value b i k v) ((issue b.print).rawPiece i k g).value := by
  unfold value Piece.value
  exact fun _ _ _ hx => .min (.ofNat 30) (.max (.neg (.ofNat 70))
    ((h.copy i k hg).score (h.fitted i v) (h.ok i v) trivial hx))

/-- The whole valuation lifts. -/
theorem lifts (i k) : Lifts (Function.uncurry (p.value b i k)) := by
  obtain ⟨g,u⟩ := h.models
  exact ⟨fun z => ((issue b.print).rawPiece i k (fun x => g (z.1,x))).value z.2, fun z _ Z hz =>
    h.link_value i k (v := z.1) (g := fun x => g (Z.1,x)) (fun _ _ _ hx => u trivial (hz.fst.pair hx)) trivial hz.snd⟩

variable {x y : Room.Pin} {i : Seat}

open ZoomCalc.Cart Calendar

section
variable (d : Price (2*b.slip.dialPrices.Δ) (y-x))
include d

theorem small : size (y.2 - x.2) ≤ p.ε 614 :=
  have r : Price _ (y.2 - x.2) := d.snd
  have t := (((price_size.mpr r).high
    (by price [h.gap,h.gap_pos,dw_nonneg])).abs_lt (h.stamp 614).low).le
  (le_abs_self _).trans (t.trans_eq (abs_of_pos (p.park.pos _)))

theorem price_m {u} (g : p.Here i x.2 u) :
    Price (1.5*b.slip.dialPrices.Δ) (p.m b i y.1 y.2 - p.m b i x.1 x.2) := by
  have dx : Price _ (y.2 - x.2) := d.snd
  have dv : Price _ (y.1 - x.1) := d.fst
  rw [← sub_add_sub_cancel _ (p.m b i y.1 x.2)]
  refine Price.add ?_ ?_
  · have f := (h.stamp 613).inv.price.mul (price_size.mpr dx)
    have s := h.m_lip g ((h.small d).trans (by ks p.park [])) y.1
    exact (f.of_abs_le (s.trans (le_abs_self _))).mono (by price [h.gap,h.gap_pos,dw_nonneg])
  · exact (dv.of_abs_le (h.spectator g.grid ..)).mono (by price [h.gap_pos])

theorem high_U {u} (g : p.Here i x.2 u) :
    High 0 (p.U b i y.1 y.2 - p.U b i x.1 x.2) := by
  rw [U,U,sub_sub_sub_cancel_right, ← sub_div,D,D,sub_sub_sub_cancel_left]
  rw [← neg_sub]
  exact ((h.price_m d g).neg.div (Lives.gap_stamp b).low).high (by price [h.gap_pos])

end

private theorem high_tide {u} (g : p.Here i x.2 u)
    (dx : Price (2*b.slip.dialPrices.W) (y.2 - x.2))
    (hy : size (y.2 - x.2) ≤ p.ε 613) :
    High 0 (p.ratio b .full y.2 - p.ratio b .full x.2) := by
  rw [ratio,ratio,← sub_div]
  have f := (h.stamp 602).inv.price.mul (price_size.mpr dx)
  exact ((f.of_abs_le ((g.level_lip h.coast hy).trans (le_abs_self _))).div
    (Lives.Hdiam_stamp b).low).high (by price [h.gap,h.gap_pos,h.W,dw_nonneg])

private theorem stable_active (d : Price (2*b.slip.dialPrices.Δ) (y-x))
    (e : Price (2*b.slip.dialPrices.W) (y.2-x.2) ∨
      (0.47 ≤ p.ratio b .full x.2 ∧ 0.47 ≤ p.ratio b .full y.2))
    (t : -70 < p.value b i .full x.1 x.2) :
    High 0 (p.value b i .full y.1 y.2 - p.value b i .full x.1 x.2) := by
  obtain ⟨u,f⟩ := (h.access t).tight h
  have g := f.here h
  obtain ⟨_,k,-⟩ := f.move h h (h.small d) y.1
  rw [h.simple (f.inlet h),h.simple k,raw,raw]
  have r := h.high_U d g
  have s : High 0 (1e6*(p.m b i y.1 y.2 - 0.003) - 1e6*(p.m b i x.1 x.2 - 0.003)) := by
    rw [← mul_sub,sub_sub_sub_cancel_right]
    have hm := (h.price_m d g).high (show 0 < _ by price [h.gap_pos])
    norm_num
    simpa using (Price.ofNat 1000000).mul_high hm
  rcases e with e | ⟨x,y⟩
  · refine high_clip (high_min r (high_min s ?_))
    rw [← mul_sub,sub_sub_sub_cancel_right]
    have hr := h.high_tide g e ((h.small d).trans (by ks p.park []))
    norm_num
    simpa using (Price.ofNat 10000).mul_high hr
  · rw [clip_ignore _ _ _ (by ksolve [y]),clip_ignore _ _ _ (by ksolve [x])]
    exact high_clip (high_min r s)

/-- Stability on the whole arena. For the larger blur widths, both
points have to be away from the very edge (avoiding the annual
cutoff). -/
theorem stable_value (i) (d : Price (2*b.slip.dialPrices.Δ) (y-x))
    (e : Price (2*b.slip.dialPrices.W) (y.2-x.2) ∨
      (0.47 ≤ p.ratio b .full x.2 ∧ 0.47 ≤ p.ratio b .full y.2)) :
    High 0 (p.value b i .full y.1 y.2 - p.value b i .full x.1 x.2) := by
  rcases (p.range b i .full x.1 x.2).1.lt_or_eq with a|a
  · exact h.stable_active d e a
  rcases (p.range b i .full y.1 y.2).1.lt_or_eq with c|c
  · exact high_rev (h.stable_active (by rw [← neg_sub]; exact d.neg)
      (e.imp (fun f => by rw [← neg_sub]; exact f.neg) And.symm) c)
  rw [← a,← c]
  exact high_self _

theorem tiny_blur (i) (d : Price (2*b.slip.dialPrices.W) (y-x)) :
    High 0 (p.value b i .full y.1 y.2 - p.value b i .full x.1 x.2) :=
  h.stable_value i (d.mono (by price [h.W,h.gap_pos])) (.inl d.snd)

end Live

end Ground

namespace Budget
variable {y : Slip}

omit [Block] in
theorem W_first (a : y.age = 0) : y.dialPrices.W = y.x / y.oldPage.v 244.55 := by
  rw [Slip.dialPrices, a]
  exact mul_one_div ..

omit [Block] in
theorem W_after (a : y.age ≠ 0) : y.dialPrices.W = 2 * (y.old * c 63) := by
  rw [Slip.dialPrices, show (y.age == 0) = false by simpa using a]; rfl

omit [Block] in
theorem Δ_price (y : Slip) : y.dialPrices.Δ = y.x / y.oldPage.v 244.8 :=
  mul_one_div ..

omit [Block] in
theorem W_x (h : y.Cut) : y.dialPrices.W < y.x := by
  by_cases a : y.age = 0
  · rw [W_first a]
    eprice [y.pos]
  rw [W_after a,h.rate]
  eprice [h.old_pos]

omit [Block] in
theorem awl (h : y.Cut) :
    2*y.dialPrices.Δ ≤ if y.age = 0 then y.x * c 75 else y.old * c 77.5 := by
  rw [Δ_price]
  split
  · eprice [y.pos]
  rw [h.rate]
  eprice [h.old_pos]

variable [Desk] [Calendar]

theorem dawn (h : y.Patterns Calendar.dw) (a : y.age = 0) :
    2*y.dialPrices.W ≤ y.x / y.page.v 244.25 := by
  obtain ⟨_,e,f⟩ := h.d_cases.resolve_left (by rw [a]; simp)
  rw [W_first a,e,f]
  eprice [y.pos]

end Budget

namespace Ground
variable [Desk] [Calendar]

/-- Consecutive years in the same gallery. -/
structure Turns (p : Ground) (y z : Brochure) (w₀ w₁ : ℝ) : Prop where
  first : p.Live y w₀
  next : p.Live z w₁
  cost : y.slip.Cut
  move : Move y z
  jet (i v) {u} : p.park.Sea u →
    ((p.ride y i v).jet u).Diff ((p.ride z i v).jet u) (y.slip.dial.Δ ^ 5)

namespace Turns
variable {p : Ground} {y z w₀ w₁} (r : p.Turns y z w₀ w₁)
include r

theorem W : y.slip.dialPrices.W < z.slip.dialPrices.W := by
  rw [Budget.W_after r.move.interlace.age_ne_zero,r.move.interlace.old]
  price [Budget.W_x r.cost,y.slip.pos]

theorem tide : p.tide z .full ≤ p.tide y .full := by
  have s := (((Lives.Hdiam_stamp z).price.high r.W).abs_lt (Lives.Hdiam_stamp y).low).le
  exact (le_abs_self _).trans (s.trans_eq (abs_of_pos r.first.Hdiam.1))

theorem Δ : z.slip.dial.Δ ≤ y.slip.dial.Δ := by
  refine (le_abs_self _).trans ((High.abs_lt ((Lives.gap_stamp z).price.high ?_)
    (Lives.gap_stamp y).low).le.trans_eq (abs_of_pos r.first.Δ.1))
  price [r.move.Δ,r.first.gap_pos]

theorem shrink : High 0 (z.slip.dial.Δ / y.slip.dial.Δ) :=
  ((Lives.gap_stamp z).price.div (Lives.gap_stamp y).low).high
    (by price [r.move.Δ,r.first.gap_pos])

variable [Observatory]

omit [Observatory] in
/-- Pitch increment retained. -/
theorem pitch (i v) :
    |(p.ride z i v).t - (p.ride y i v).t| ≤ y.slip.dial.Δ^2 := by
  change |_ ^ 2 - _ ^ 2| ≤ _
  ksolve [r.Δ,r.next.Δ.1]

theorem alike (i v) : (p.ride z i v).Alike (p.ride y i v) 0 (2*y.slip.dial.Δ^2) where
  left := (r.next.safe i v).toSails
  right := (r.first.safe i v).toSails
  radial := rfl
  lat := rfl
  y := rfl
  aim := ((r.next.safe i v).setup.diff (r.first.safe i v).setup).trans
    (by ksolve [r.pitch i v])
  jet hx := by
    rw [add_zero]
    exact (r.jet i v hx).symm.mono ((pow_le_pow_of_le_one r.first.Δ.1.le
      (by ks p.park [r.first.Δ]) (by decide : 2 ≤ 5)).trans (by ksolve []))

/-- Displacement of the dose is small even at gap scale. -/
theorem drift {i x u} (g : p.Grid i x u) (v) :
    High 0 ((p.D z i v x - p.D y i v x) / y.slip.dial.Δ) := by
  rw [D,D,sub_sub_sub_cancel_left,r.next.read g,r.first.read g]
  have t := (r.alike i v).level g.patch g.patch (add_zero _).symm
  rw [abs_sub_comm] at t
  have d := Lives.gap_stamp y
  have f := (r.first.stamp 612).inv.price.mul ((Price.ofNat 2).mul (d.pow 2).price)
  exact ((f.of_abs_le (t.trans (le_abs_self _))).div d.low).high
    (by price [r.first.gap,r.first.gap_pos,Calendar.dw_nonneg])

end Turns

end Ground

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim
