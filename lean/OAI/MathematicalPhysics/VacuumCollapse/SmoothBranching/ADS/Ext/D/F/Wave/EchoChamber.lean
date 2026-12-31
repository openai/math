module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave.EchoSeance
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.WaveEchoBoxTools
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Chamber and station calibration

Width and neighborhood facts for transporting station waves. Used
in ADS demit.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide Spool
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom]

open J Geo Geo.Meridian Filter

open scoped XPay
open Clip Geo.Echo

namespace Step

variable {c : Chance} {s : Slip} (S : Step c s) (v : c.Valid) {u : KV 4}
include S

theorem dial : s.dial = c.d := by rw [Slip.dial, S.prices]; rfl

theorem span : Clip.span s = c.db := by rw [Clip.span, S.prices]; rfl

theorem ζ_le : ζ s ≤ 2 * c.η := by
  rw [ζ, S.fee, S.menu]
  xpay c.y.pos []

theorem ζ_zeta : ζ s ≤ c.zeta := by
  rw [ζ, S.fee, S.menu]
  xpay c.y.pos []

theorem ζ_span : ζ s ≤ Clip.span s := by
  rw [S.span, ζ, S.fee, S.menu]
  xpay c.y.pos []

theorem box_range (hu : u ∈ c.box) : InRange s (u 2) :=
  (inRange_zero s).perturb (by
    rw [sub_zero, S.span]
    exact hu.2.high (by xpay c.y.pos []))

theorem box_atrium (hu : u ∈ c.box) : c.b.pocketChart u ∈ Atrium c.b s :=
  ⟨u, S.box_range hu, rfl⟩

include v

theorem range_band (hu : InRange s (u 2)) : u ∈ c.b.pocketBand :=
  v.band_depth (hu.price.high (by rw [S.span]; xpay c.y.pos []))

theorem floor_outer {y} (h : ¬ s.dial.Ap c.b 500 y) :
    c.emitFloor y = c.emit.lip := by
  rw [S.dial] at h
  exact c.emit.floor_outer v (fun he => h (he.mono c.Δ_pos.le (by norm_num)))

theorem X_le_taper {x y} (h : ¬ s.dial.Ap c.b 500 y) :
    X s x ≤ c.taperPrice x y := by
  apply Price.le _ (v.taper_exact x y).low
  rw [S.floor_outer v h]
  rcases max_choice x c.emit.lip with e|e <;> rw [e]
  · exact price_X ..
  · exact c.emit.lip_exact.price.mono ((X_le s x).trans (by rw [S.prices]; exact le_rfl))

/-- The stationary packet width is inside the echo-coefficient width. -/
theorem box_alcove (x₀ w) (u : KV 4) :
    (c.width x₀ w (u 2) (u 3)).cart u ⊆ box (alcove c.b s (u 2) (u 3)).fee u := by
  have a : (alcove c.b s (u 2) (u 3)).r ≤ (c.width x₀ w (u 2) (u 3)).radial := by
    simp only [alcove]
    split
    · refine le_trans ?_ (v.radial_ge ..)
      rw [S.span, ζ, S.fee, S.menu]
      xpay c.y.pos []
    · exact (add_le_add (S.X_le_taper v ‹_›) S.ζ_zeta).trans (le_max_right ..)
  have b : Clip.span s + ζ s ≤ c.yWidth x₀ (u 2) := by
    rw [S.span, ζ, S.fee, S.menu]
    exact le_trans (by xpay c.y.pos []) (v.angular_ge ..)
  intro _ h i
  fin_cases i
  exacts [High.mono h.1 S.ζ_le, High.mono h.2.1 S.ζ_le,
    High.mono h.2.2.1 a, High.mono h.2.2.2 b]

variable {u' : KV 4}

theorem legA_box (g : legA c.b s u u') (x : u' 2 = u 2) (hu : u ∈ c.box) :
    u' ∈ c.box := by
  have e : c.emitFloor (u' 3) = c.emitFloor (u 3) := by
    rw [S.floor_outer v g.2.1, S.floor_outer v g.1]
  simpa only [Chance.box, Chance.window, Set.mem_ofPred_eq, x, e] using hu

theorem legA_width (g : legA c.b s u u') (x : u' 2 = u 2) (x₀ w) :
    c.width x₀ w (u' 2) (u' 3) = c.width x₀ w (u 2) (u 3) := by
  have e : c.emitFloor (u' 3) = c.emitFloor (u 3) := by
    rw [S.floor_outer v g.2.1, S.floor_outer v g.1]
  unfold Chance.emitFloor at e
  unfold Chance.width Chance.floorPrice
  rw [x, e]

end Step

theorem active_cart {f : Gateway} (g : f.Won) (v : f.c.Valid)
    {n} (hn : n ≤ f.c.wall) {ℓ a u} (h : f.road.Active n ℓ a u)
    (hu : u ∈ f.c.box) (hne : ℓ ≠ 0) (w) :
    disc (0.61 * f.c.ω) u ⊆ (f.road.width w u).cart u :=
  ApertWidth.disc_sub_cart (show 2 * f.c.η ≤ _ by xpay f.c.y.pos [])
    (by rw [g.radial_live v hn h hne]; exact (v.normal_le ..).trans (by xpay f.c.y.pos []))
    ((v.angular_le f.center270 hu.2).trans (by xpay f.c.y.pos []))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave
