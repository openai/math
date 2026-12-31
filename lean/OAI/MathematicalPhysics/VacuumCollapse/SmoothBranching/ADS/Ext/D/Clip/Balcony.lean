module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BRawRules
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Clip.Air
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DClipGrip
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.FareDoor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Skein
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Face
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.GlideTide
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Facing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWidths
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill.Venue

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Rel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Slip.DGeoMeasure
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Jac
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.RateTools

/-!
# Chamber pose estimates

Lemmas fulfilling the width obligations used to fund the chamber of
the low studio (ADS dann/dstations). Given an annulus of low width
cost, we show:

* quantitative chart room on the chamber (`Benches`);
* every post probe meets pose tests for short chords (`Sees`) and
  connecting arcs (`post`); similarly the momentum probes;
* the position-sensitive depth width suffices to test a long move
  (`Window`).

Finally we check that in a scenario this applies indeed, and
that the associated nominal medium is quiet and vacuum on
the chamber, also for the moving observer family.

The point about the depth width: resolution relative to depth is
needed only where one might encounter the moving connectors. Thus
**on the aperture** we can use the widths for short chords.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Clip

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open ZoomCalc T.Glide Geo.Echo

variable [Request] [Design] [Forecast] [Zoom]
variable (g : Ann K) (s : Slip)

/-- Baseline fee for annular coordinates. -/
def upkeep : ℝ := ζL s / 1e8

structure Balcony : Prop where
  age : s.age ≠ 0
  prev : 0 < s.old
  slide : s.x = s.old * s.oldPage.ratio
  regular : g.Regular (upkeep s)

/-- Width/overhead ordering. Refer also to `Arcade`. -/
theorem upkeep_pos : 0 < upkeep s := div_pos (ζL_pos s) (by norm_num)

theorem upkeep_lt : upkeep s < ζL s :=
  div_lt_self (ζL_pos s) (by norm_num)

variable {g s}
namespace Balcony

variable (h : Balcony g s)
include h

theorem fees : s.dialPrices = Dial.fees false s.oldPage s.old s.x := by
  rw [Slip.dialPrices, show (s.age == 0) = false from beq_eq_false_iff_ne.mpr h.age]

theorem ζ_pit : ζ s < pit s := by
  rw [ζ, pit, h.fees, h.slide]
  change _ < Depth.pitch _
  eprice [h.prev]

theorem pit_pos : 0 < pit s := (ζ_pos s).trans h.ζ_pit

theorem W_span : s.dialPrices.W < span s := by
  rw [span, h.fees, h.slide]
  change Depth.W _ < s.old * s.oldPage.ratio * db s.oldPage
  eprice [h.prev]

theorem pit_W : pit s < s.dialPrices.W :=
  lt_of_lt_of_le (lt_mul_of_one_lt_left h.pit_pos (by norm_num)) s.pitch_W

theorem pit_span : pit s < span s :=
  h.pit_W.trans h.W_span

theorem funds : 1000 * upkeep s < pit s :=
  lt_trans (b := ζL s) (by unfold upkeep; linarith [ζL_pos s])
    <| (ζL_lt_ζA s).trans <| (ζA_lt_ζ s).trans h.ζ_pit

end Balcony

variable (s)
theorem Δ_ζA : 10000 * s.dialPrices.Δ < ζA s := by
  change 10000 * (s.x * Dial.room s.oldPage) < s.x / s.oldPage.v 244.68
  eprice [s.pos]

theorem ζL_ζA : 100 * ζL s < ζA s := by
  unfold ζL ζA
  eprice [s.pos]

theorem ζA_ζ : 100 * ζA s < ζ s := by
  unfold ζA ζ
  eprice [s.pos]

variable {s}

theorem InRange.bound {x : K} (hx : InRange s x) : |x| ≤ 3 * s.dial.Ldiam := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · refine le_trans ?_ (hx 1 one_pos).1
    rw [← neg_mul]
    apply mul_le_mul_of_nonneg_right _ (ld_pos s).le
    have e : -(3 : K) = K.real (-3) := by rw [map_neg, map_ofNat]
    rw [e]
    exact K.real_strictMono.monotone (by norm_num)
  · have e := (hx 1 one_pos).2
    rwa [show (2:ℝ) + 1 = 3 by norm_num, map_ofNat] at e

namespace Balcony

variable (h : Balcony g s)
include h

theorem floor : 100 * s.dial.Ldiam < s.dial.Hdiam := by
  have hW : 100 * s.dial.Ldiam < s.dial.W := by
    have hi := ((Price.ofNat 100).mul (ld_price s).price).high
      (q := s.dialPrices.W) (by linarith [h.W_span, span_pos s])
    exact (le_abs_self _).trans_lt hi.abs_lt_mon
  exact hW.trans_le s.W_le_H

/-- Comfortable quiet room, also over the wider discs needed by
the optical probes (whose support need not respect the chamber). -/
theorem shelf {x : K} (hx : Price (pit s / 2) x) : |x| ≤ g.a * g.quiet / 2 := by
  have ha := h.regular.a
  have hq := h.regular.quiet
  have la : Low (upkeep s) g.a := by simpa using ha.inv.inv (inv_ne_zero ha.pos.ne')
  have lq : Low (upkeep s) g.quiet := by simpa using hq.inv.inv (inv_ne_zero hq.pos.ne')
  have k : upkeep s + upkeep s < pit s / 2 + 0 := by linarith [h.funds, upkeep_pos s]
  have hb := ((hx.abs.mul (Price.ofNat 2)).high k).abs_lt (la.mul lq)
  rw [abs_of_pos (mul_pos ha.pos hq.pos)] at hb
  exact (le_div_iff₀ (by norm_num)).mpr ((le_abs_self _).trans hb.le)

variable {x : K}

theorem shelf_H (hx : |x| ≤ 1e8 * s.dial.Hdiam) : |x| ≤ g.a * g.quiet / 2 := by
  norm_num at hx
  exact h.shelf <| ((((Price.ofNat 100000000).mul s.H_price.price).mono (by
    linarith [h.pit_W, h.pit_pos])).of_abs_le (hx.trans (le_abs_self _)))

theorem shelf_dl (hx : |x| ≤ 10 * s.dial.Ldiam) : |x| ≤ g.a * g.quiet / 2 := by
  apply h.shelf
  exact ((((Price.ofNat 10).mul (ld_price s).price).mono (by
    linarith [h.pit_span, h.pit_pos])).of_abs_le (hx.trans (le_abs_self _)))

theorem sleeve (hx : InRange s x) : |x| ≤ g.a * g.quiet / 2 :=
  h.shelf_dl <| (InRange.bound hx).trans <|
    mul_le_mul_of_nonneg_right (by norm_num) (ld_pos s).le

theorem band {u : K4} (hu : InRange s (u 2)) : u ∈ g.pocketBand :=
  Door.band h.regular (h.sleeve hu)

theorem level {u : K4} (hu : InRange s (u 2)) : g.level (g.pocketChart u) = u 2 :=
  Door.level_chart h.regular (h.band hu)

theorem mem_atrium {a : K4} : a ∈ Atrium g s ↔ InRange s (g.level a) := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    rwa [h.level hu]
  intro ha
  obtain ⟨u, hu, rfl⟩ := Door.exists_pocket h.regular (Door.tube h.regular (h.sleeve ha))
  rw [Door.level_chart h.regular hu] at ha
  exact ⟨_, ha, rfl⟩

end Balcony

/-! ## Short pose test -/

theorem plausible_short (s : Slip) (x y : K) :
    Plausible (span s) (2 * span s) (ζL s) (short s x y) :=
  .of_normal le_rfl (rates_short s x y).r (rates_short s x y).s

namespace Balcony

variable (h : Balcony g s)
include h

theorem band_short {x y} (hx : InRange s x) :
    (short s x y).rows ⊆ g.pocketBand :=
  fun _ hu => h.band (short_range hx hu)

theorem four : ζ s ≤ 4 * pit s := by
  linarith [h.ζ_pit, h.pit_pos]

private theorem pose {u : K → K4} {ω e : ℝ} (hp : Post g s u)
    (ht : ∀ t ∈ delta, High e (u t - u 0)) (he : ω ≤ e - 2 * upkeep s) :
    Pose g (span s) (2*span s) (ζL s) ω u where
  arc := hp.obs
  band _ hi := h.band (hp.range hi)
  width := by
    obtain ⟨_, _, hx, hr⟩ := hp.pose
    exact ⟨_, plausible_short .., fun _ hi => alcove_rows_subset hx (hr hi)⟩
  angle t hi := high_az h.regular ((ht t hi).apply _) (by linarith)

theorem pose_post {u : K → K4} (hp : Post g s u) :
    Pose g (span s) (2*span s) (ζL s) (ζL s) u :=
  h.pose hp hp.ht (by linarith [upkeep_lt s, ζA_ζ s, ζL_lt_ζA s, ζL_pos s])

theorem pose_ray {x e} {u p : K → K4} (hr : Ray s x e u p) :
    Pose g (span s) (2*span s) (ζL s) (3.5 * pit s) u :=
  h.pose (hr.post h.four) hr.ht (by linarith [h.funds, h.pit_pos])

end Balcony

/-! ## Depth width and aperture -/

section
variable {x y x' : K} {u v : K4}

theorem alcove_ap {j : K} (ha : s.dial.Ap g j y) (hu : u ∈ (alcove g s x y).rows) :
    s.dial.Ap g j (u 3) := by
  have hp : ExactPrice s.dialPrices.Δ s.dial.Δ := .mon _
  have hv : High (span s + ζ s) (u 3 - y) := (Stool.mem_rows.mp hu).2
  apply ha.perturb (mon_pos _).le hp.low (hv.mono _)
  linarith [Δ_ζA s, ζA_lt_ζ s, ζA_pos s, span_pos s]

theorem deep_X_eq (hu : u ∈ (deep s x y).rows) : X s (u 2) = X s x :=
  X_congr s x <|
    (Stool.mem_rows.mp hu).1.mono (le_add_of_nonneg_right (ζ_pos s).le)

theorem deep_rel (hu : u ∈ (deep s x y).rows) (hv : v ∈ (deep s x y).rows) :
    High (ζ s) ((u 2 - v 2) / max |v 2| s.dial.a) := by
  have hi : High (X s (v 2) + ζ s) (u 2 - v 2) := by
    rw [deep_X_eq hv]
    exact (Stool.mem_rows.mp hu).1.sub_trans (Stool.mem_rows.mp hv).1.sub_symm
  rw [div_eq_mul_inv]
  exact (hi.mul_price (exact_X s (v 2)).low.inv).mono (by linarith)

/-- Once above half the lip, the depth has exactly the clipped price. -/
theorem low_lip (hx : s.dial.a / 2 ≤ x) : Low (X s x) x := by
  have hm := (exact_X s x).low
  rintro hi
  change High (X s x) x at hi
  have h2 : High (X s x) (x + x) := hi.add hi
  apply hm
  refine h2.of_abs_le ?_
  have ha : 0 < s.dial.a := mon_pos _
  have h0 : 0 ≤ x := (half_pos ha).le.trans hx
  rw [abs_of_nonneg h0, abs_of_nonneg (le_max_of_le_left h0)]
  exact (max_le (le_add_of_nonneg_right h0) (by linarith)).trans (le_abs_self _)
end

namespace Balcony
variable (h : Balcony g s)
include h

theorem in_ap_band {x} (hx : InRange s x) :
    |x| ≤ 0.2 * s.dial.Hdiam :=
  hx.bound.trans <| by linarith [h.floor, ld_pos s]

theorem inland_depth {x y} (hx : InRange s x)
    {a} (ha : a ∈ (alcove g s x y).rows)
    (hl : 0.9 * s.dial.a ≤ a 2)
    (hap : a 2 ≤ 0.2 * s.dial.Hdiam → ¬ s.dial.Ap g 450 (a 3)) :
    Low ((alcove g s x y).r - ζA s) (a 2) := by
  have hn : ¬ s.dial.Ap g 500 y := fun h0 =>
    hap ((le_abs_self _).trans (h.in_ap_band (alcove_range hx ha))) <|
      (alcove_ap h0 ha).mono (mon_pos _).le (by norm_num)
  have low : Low (X s (a 2)) (a 2) :=
    low_lip (by linarith [show 0 < s.dial.a from mon_pos _])
  rw [alcove_eq_deep hn] at ha ⊢
  rw [deep_X_eq ha] at low
  exact low.mono (le_sub_iff_add_le.mpr (add_le_add_right (ζA_lt_ζ s).le _))

open Relay.Fly

/-- Room to ask for the long ping, given quiet nomination. -/
theorem window {B : Type} {m : B → K4 → KMat 4 4} {x y} (hx : InRange s x)
    (hm : ∀ i a, |g.level a| ≤ 6 * s.dial.Ldiam → m i a = g.gCart a) :
    Window g s.dial m (ζA s) (alcove g s x y) where
  pocket := fun _ ha => h.band (alcove_range hx ha)
  quiet ht a ha i := hm i a (ha.trans (by linarith only [(alcove_range hx ht).bound]))
  angle := (ζA_lt_ζ s).le.trans (le_add_of_nonneg_left (span_pos s).le)
  depth := h.inland_depth hx

end Balcony

open Relay.Fly

/-- Post dichotomy for the connecting arcs. Either we have good
depth-relative precision, or even at perturbed points we are
in the low aperture (where we will not need long-arc markers). -/
theorem Balcony.post {u} (h : Balcony g s) (hp : Post g s u) :
    (∀ t ∈ delta, High (ζ s) ((u t 2 - u 0 2) / max |u 0 2| s.dial.a)) ∨
      (∀ t ∈ delta, ∀ z : K4,
        High (2 * span s + upkeep s) (z - g.pocketChart (u t)) →
        |g.level z| ≤ 0.2 * s.dial.Hdiam ∧ s.dial.Admit g 450 z) := by
  obtain ⟨x, y, _, hr⟩ := hp.pose
  by_cases ha : s.dial.Ap g 500 y
  · right
    intro t ht z hz
    have hb := hp.range ht
    have h' : InRange s (g.level (g.pocketChart (u t))) := by rwa [h.level hb]
    have hy := h'.perturb (Door.high_level h.regular hz)
    have he : s.dial.Admit g 450 (g.pocketChart (u t)) :=
      (Dial.admit_pocket h.regular (h.band hb)).mpr <|
        (alcove_ap ha (hr ht)).mono (mon_pos _).le (by norm_num)
    have hlow : Low (2*span s) s.dial.Δ :=
      (ExactPrice.mon _).low.mono (by
        linarith [Δ_ζA s, ζA_lt_ζ s, h.ζ_pit, h.pit_span, span_pos s])
    exact ⟨h.in_ap_band hy, he.perturb h.regular
      (by linarith [span_pos s]) (mon_pos _).le hlow hz
      (Door.tube h.regular (h.sleeve hy))⟩
  left
  rw [alcove_eq_deep ha] at hr
  exact fun _ ht => deep_rel (hr ht) (hr zero_mem_delta)

/-! ## Wider chart room -/

namespace Balcony

section

omit [Request] [Design] [Forecast]
variable {S : Set K4} {x y : K4}

private theorem hol_pocket (g : Ann K) : Hol g.pocket S := by
  rw [hol_pi_iff]
  intro i
  have hv (i : Fin 4) : Hol (fun q => q i) S := Hol.id.apply i
  simp only [Ann.pocket, Ann.atDepth, div_eq_mul_inv]
  fin_cases i
  · exact ((hv 0).mul (.const _)).mul (.const _)
  · exact ((hv 1).mul (.const _)).mul (.const _)
  · exact (Hol.const _).add ((hv 2).mul (.const _))
  · exact (hv 3).mul (.const _)

private theorem hol_unpocket (g : Ann K) : Hol g.unpocket S := by
  rw [hol_pi_iff]
  intro i
  have hv (i : Fin 4) : Hol (fun q => q i) S := Hol.id.apply i
  simp only [Ann.unpocket, Ann.x, div_eq_mul_inv]
  fin_cases i
  · exact ((hv 0).mul (.const _)).mul (.const _)
  · exact ((hv 1).mul (.const _)).mul (.const _)
  · exact (Hol.const _).mul ((hv 2).sub (.const _))
  · exact (hv 3).mul (.const _)

private theorem pocket_high {w r : ℝ} (h : g.Regular w) (hy : High r (y-x)) :
    High (r - 2*w) (g.pocket y - g.pocket x) := by
  have hu : Price (-(2*w)) g.pocketUnit := by
    rw [Spine.pocketUnit, div_eq_mul_inv]
    exact (h.len.val.mul h.a.inv).mono (by linarith)
  have a (i : Fin 4) : High (r - 2*w) (y i / g.a - x i / g.a) := by
    rw [← sub_div, div_eq_mul_inv]
    exact ((hy.apply i).mul_price h.a.inv).mono (by linarith [h.width])
  refine high_pi_iff.mpr ?_
  intro i
  fin_cases i
  · change High _ (y 0 * g.pocketUnit * g.red - x 0 * g.pocketUnit * g.red)
    have hr : Price 0 g.red := by
      rw [h.red]
      exact (Price.ofNat 2).of_le (K.sqrt_nonneg _) ((K.sqrt_le_left (by norm_num)).mpr (by norm_num))
    rw [← sub_mul, ← sub_mul]
    exact (((hy.apply 0).mul_price hu).mul_price hr).mono (by linarith)
  · change High _ (y 1 * g.pocketUnit / 3 - x 1 * g.pocketUnit / 3)
    rw [← sub_div, ← sub_mul]
    apply (((hy.apply 1).mul_price hu).mono (by linarith)).of_abs_le
    rw [abs_div]
    exact div_le_self (abs_nonneg _) (by norm_num)
  · change High _ (g.atDepth (y 2) - g.atDepth (x 2))
    rw [Ann.atDepth, Ann.atDepth, add_sub_add_left_eq_sub]
    exact a _
  · exact a _

private theorem vel_hol {w} (h : g.Regular w) (h₀ : x ∈ g.band) :
    Hol g.vel (disc w x) :=
  (h.k_reg.hol (x 2, x 3) h₀).comp (f := fun z : K4 => (z 2, z 3)) ((Hol.id.apply 2).pair (Hol.id.apply 3))
    (fun _ hy => ((mem_disc.mp hy).apply 2).pair ((mem_disc.mp hy).apply 3))

private theorem pocket_mul {w r} (h : g.Regular w) (hr : 3*w ≤ r) :
    Set.MapsTo g.pocket (disc r x) (disc w (g.pocket x)) :=
  fun _ hy => (pocket_high h (mem_disc.mp hy)).mono (by linarith)

private theorem chart_pocket_hol {w r} (h : g.Regular w) (h₀ : x ∈ g.pocketBand)
    (hr : 3*w ≤ r) :
    Hol g.pocketChart (disc r x) :=
  (h.chart_reg.hol (g.pocket x) h₀).comp (hol_pocket _) (pocket_mul h hr)

private theorem map_chart [ArcTheory] {w r} (h : g.Regular w) (h₀ : x ∈ g.pocketBand)
    (hr : 3*w ≤ r) :
    Set.MapsTo g.pocketChart (disc r x) (disc (r-3*w) (g.pocketChart x)) :=
  fun _ hz => (h.chart_reg.high_diff h₀ (pocket_high h (mem_disc.mp hz)) (by linarith)).mono
    (by linarith)

/-- Choose a branch centered on the given chart point. -/
private def undo (g : Ann K) (x : K4) : K4 → K4 :=
  g.unchart (x 1,x 3)

private theorem undo_chart {w} (h : g.Regular w) (hb : y ∈ g.band)
    (hy : High 0 (y-x)) :
    undo g x (g.chart y) = y := by
  have hcoord (i : Fin 4) : |y i-x i| < 2 :=
    ((hy.apply i).abs_lt ExactPrice.one.low).trans (by norm_num)
  exact h.unchart_chart hb (hcoord _) (hcoord _)

private theorem undo_hol {w} (h : g.Regular w) (hb : x ∈ g.band) :
    Hol (undo g x) (disc w (g.chart x)) :=
  (h.unchart_reg.hol ((x 1,x 3),g.chart x)
    ⟨x,hb,by simp,by simp,rfl⟩).comp ((Hol.const _).pair Hol.id)
    (fun _ hz => High.pair (by rw [sub_self]; exact High.zero) (mem_disc.mp hz))

end

variable (h : Balcony g s)
include h

private theorem band_halo {x y : K4} (hx : InRange s (x 2))
    (hy : y ∈ disc (pit s) x) :
    y ∈ g.pocketBand := by
  apply Door.band h.regular
  apply h.shelf
  have hp : Price (pit s / 2) (x 2) := hx.price.mono (by linarith [h.pit_span, h.pit_pos])
  have hd : High (pit s) (y 2 - x 2) := (mem_disc.mp hy).apply _
  simpa using (hd.price.mono (half_le_self h.pit_pos.le)).add hp

private theorem tube_halo {x y : K4} (hx : InRange s (g.level x)) (hy : y ∈ disc (pit s) x) :
    y ∈ g.tube := by
  apply Door.tube h.regular
  apply h.shelf
  have hp : Price (pit s/2) (g.level x) := hx.price.mono (by linarith [h.pit_span, h.pit_pos])
  have hd : High (pit s/2) (g.level y - g.level x) :=
    Door.high_level h.regular ((mem_disc.mp hy).mono (by linarith [h.funds, upkeep_pos s]))
  simpa using hd.price.add hp

private theorem undo_works {x y : K4} (hx : InRange s (x 2))
    (hy : y ∈ disc (pit s) (g.pocketChart x)) :
    g.chart (undo g (g.pocket x) y) = y ∧ undo g (g.pocket x) y ∈ disc (upkeep s) (g.pocket x) := by
  have h₁ : InRange s (g.level (g.pocketChart x)) := by rwa [h.level hx]
  have h₂ : g.pocket x ∈ g.band := h.band hx
  obtain ⟨z,hz,rfl,hd⟩ := Door.chart_near h.regular (upkeep_pos s).le h₂ (h.tube_halo h₁ hy)
    ((mem_disc.mp hy).mono (by linarith [h.funds, upkeep_pos s]))
  rw [undo_chart h.regular hz (hd.mono (upkeep_pos s).le)]
  exact ⟨rfl,hd⟩

variable [ArcTheory]

theorem benches : Benches g s := by
  intro x hx
  let b := g.pocket x
  let d := disc (pit s) (g.pocketChart x)
  have hb : b ∈ g.band := h.band hx
  have hfee : 3 * upkeep s ≤ pit s := by linarith [h.funds, upkeep_pos s]
  have hs : upkeep s ≤ pit s := by linarith [upkeep_pos s]
  have hp : pit s ≤ 4 * pit s := by linarith [h.pit_pos]
  have hk : Hol (undo g b) d := (undo_hol h.regular hb).mono (disc_anti hs)
  let F := g.unpocket ∘ undo g b
  have hf (y) : g.pocket (F y) = undo g b y := h.regular.pocket_unpocket _
  have hid : Set.LeftInvOn g.pocketChart F d := by
    intro y hy
    change g.chart (g.pocket (F y)) = y
    rw [hf]
    exact (h.undo_works hx hy).1
  refine ⟨F, {
    hol := chart_pocket_hol h.regular (h.band hx) (hfee.trans hp)
    maps := fun _ hy => disc_anti (by linarith) <|
      map_chart h.regular (h.band hx) (hfee.trans hp) hy
    out := ?_
    center := hid
    inv := (hol_unpocket (S := Set.univ) g).comp hk (fun _ _ => Set.mem_univ _)
    metric := ?_
    vel := ?_
  }⟩
  · intro y hy
    change g.unpocket (undo g b (g.chart (g.pocket y))) = y
    have bd : g.pocket y ∈ g.band := h.band_halo hx (disc_anti hp hy)
    have hi : High 0 (g.pocket y - b) :=
      (pocket_high h.regular (mem_disc.mp hy)).mono (by linarith [upkeep_pos s])
    rw [undo_chart h.regular bd hi, h.regular.unpocket_pocket]
  · have bd : g.pocketChart x ∈ g.tube :=
      h.tube_halo (by rwa [h.level hx]) mem_disc_self
    apply ((h.regular.cart_inv_reg.hol _ bd).mono (disc_anti hs)).congr
    intro y hy
    simp only [hid hy]
  · have hv := (vel_hol h.regular hb).comp hk (fun _ hy => (h.undo_works hx hy).2)
    have hg := (h.regular.chart_reg.hol _ hb).hol_difZ (.disc ..)
    apply (hg.comp (hk.pair hv) (fun _ hy => ⟨(h.undo_works hx hy).2, Set.mem_univ _⟩)).congr
    intro y _
    rw [Function.comp_apply, kc, hf]

omit h [ArcTheory] in
private theorem post_fee (s : Slip) : 4 * upkeep s ≤ ζ s :=
  calc
    _ ≤ ζL s := by unfold upkeep; linarith [ζL_pos s]
    _ ≤ ζ s := (ζL_lt_ζ s).le

omit [ArcTheory] in
/-- Pocket-to-Cartesian analytic room. -/
theorem hol {x : K4} (hx : InRange s (x 2)) : Hol g.pocketChart (disc (ζ s) x) :=
  chart_pocket_hol h.regular (h.band hx) (by linarith [post_fee s, upkeep_pos s])

/-- Nominal fields agreeing with the annulus metric along an entire
post can thus pass that post. -/
theorem metric_hol {x : K4} (hx : InRange s (x 2)) :
    Hol (g.gCart ∘ g.pocketChart) (disc (ζ s) x) := by
  have hb := h.band hx
  have ht : g.pocketChart x ∈ g.tube := by
    apply Door.tube h.regular
    rw [h.level hx]
    exact h.sleeve hx
  exact (h.regular.cart_reg.hol _ ht).comp (h.hol hx) (fun _ hy =>
    disc_anti (by linarith [post_fee s]) <|
      map_chart h.regular hb (by linarith [post_fee s, upkeep_pos s]) hy)

theorem metric_post {u} (hu : Post g s u) :
    Arc (fun t => g.gCart (g.pocketChart (u t))) :=
  (h.metric_hol (hu.range zero_mem_delta)).arc hu.obs (fun _ ht => hu.ht _ ht)

omit [ArcTheory] in
theorem cart_post {u} (hu : Post g s u) :
    Arc (g.pocketChart ∘ u) :=
  (h.hol (hu.range zero_mem_delta)).arc hu.obs (fun _ ht => hu.ht _ ht)

end Balcony

/-! ## Support of moves

A nonzero output uses an effective edge. For spatial support
purposes we just need the underlying swoop between lit points.
-/

section

open ChirpPair

omit [Request] [Design] [Forecast]

private theorem pos_of_flare {n} {x} (h : DSL.flare n x ≠ 0) : 0 < x := by
  by_contra! hx
  apply h
  rw [DSL.flare, KC.ofK_eq_zero]
  apply K.smoothTransition.zero_of_nonpos
  exact sub_nonpos.mpr <|
    (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (by norm_num) _) hx).trans zero_le_one

private theorem root_of_push {c : DSL.Chart K} (hc : c.Legal) {n Y X}
    (h : c.push n Y X ≠ 0) :
    ∃ a, 0 < c.light a ∧ c.pos a = X ∧ Y a ≠ 0 := by
  rw [DSL.Chart.push, mul_ne_zero_iff] at h
  have hp := pos_of_flare h.1
  obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.2
  rw [mul_ne_zero_iff, Ne, KC.ofK_eq_zero] at hj
  have hs := (hc.share j X).1.lt_of_ne (Ne.symm hj.1)
  exact ⟨_, (hc.light_back hp hs).symm ▸ hp, hc.pos_back hp hs, hj.2⟩

private theorem node_of_edge {g χ d x f} (h : edge g χ d x f ≠ 0) :
    ∃ y, kernel g χ d x y ≠ 0 ∧ f y ≠ 0 := by
  by_contra! hz
  have hc := edge_congr (f' := fun _ => 0) hz
  exact h (hc.trans (by simp [edge]))

theorem swoop_of_op {w : Wing K} {m : DSL.Move} {b f Y}
    (hw : Made (rulingOf w)) (hm : m.Legal b) (h : m.op (rulingOf w) f Y ≠ 0) :
    ∃ X, Geo.Swoop w X Y ∧ f X ≠ 0 := by
  obtain ⟨⟨l,t⟩,ht,hp,h₁⟩ := root_of_push hw.chart h
  obtain ⟨y,hk,hy⟩ := node_of_edge h₁
  rw [mul_ne_zero_iff, DSL.Ruling.weight, mul_ne_zero_iff] at hy
  let s := w.warp.aff (l,y)
  have hs : 0 < w.chart.light (l,s) := pos_of_flare hy.1.1
  refine ⟨_, ⟨l,s,t,hs,ht,rfl,hp,?_⟩, hy.2⟩
  have hs' : w.warp.slope (l,s) = y := hw.warp.slope_aff l y
  have hb : w.warp.bend (l,s) = (l,y) := Prod.ext rfl hs'
  have hg : 0 < w.warp.limit m.side (w.warp.bend (l,s)) := by
    rw [hb]; exact pos_of_flare hy.1.2
  have sign : 0 ≤ m.side.sign * (y - w.warp.slope (l,t)) :=
    (half_pos hm.scale).le.trans (hm.kernel.lower hm.scale hk)
  have mono : StrictMono (fun r => w.warp.slope (l,r)) := hw.warp.strictMono_slope l
  rw [← hs'] at sign
  generalize m.side = side at sign hg
  cases side
  · right
    exact ⟨mono.le_iff_le.mp (by simpa using sign),hg⟩
  · left
    exact ⟨mono.le_iff_le.mp (by simpa using sign),hg⟩

end

theorem shutter_of_swoop {B : Type} {w : B → Wing K} {b} {m : DSL.Move}
    (hm : m.Legal b) (hw : ∀ i, Made (rulingOf (w i)))
    (hs : ∀ i X Y, Geo.Swoop (w i) X Y → X ∈ Atrium g s → Y ∈ Atrium g s) :
    Shutter g s (rideOp (rulingOf ∘ w) m) := by
  intro i f _ hf Y hy
  obtain ⟨X,hxy,hx⟩ := swoop_of_op (hw i) hm hy
  exact hs i X Y hxy (hf hx)

/-! ## Connector motion -/

namespace Balcony

variable {B : Type} {w : B → Wing K} {b} {m : DSL.Move}

theorem shutter (h : Balcony g s) (hm : m.Legal b)
    (hw : ∀ i, Made (rulingOf (w i))) (ht : ∀ i, Tide g s.dial (w i)) :
    Shutter g s (rideOp (rulingOf ∘ w) m) := by
  apply shutter_of_swoop hm hw
  intro i X Y hs
  rw [h.mem_atrium, h.mem_atrium]
  rcases (ht i).level hs with he | he
  · rw [he]; exact id
  intro hx
  have hh := (le_abs_self _).trans (h.in_ap_band hx)
  exact (not_lt.mpr hh (lt_of_lt_of_le (by linarith [h.floor, ld_pos s]) he.1)).elim

variable [Block] {c : Hall K}

theorem connector (h : Balcony c.ann s) {nom : B → K4 → KMat 4 4}
    (hn : ∀ i a, |c.level a| ≤ 6 * s.dial.Ldiam → nom i a = c.ann.gCart a)
    (he : Echoes c s nom w) (hw : ∀ i, Made (rulingOf (w i)))
    (hm : m.Legal b) (hb : 0 ≤ b) (hu : b ≤ ζL s) :
    AGood c.ann s (rideOp (rulingOf ∘ w) m) := by
  have hfee : b + 1000 * s.dialPrices.Δ ≤ ζA s := by
    linarith [Δ_ζA s, ζL_ζA s, ζA_pos s]
  obtain ⟨H,hH⟩ := he hw b _ hb hfee m hm
  refine ⟨H, fun x y hx => ?_⟩
  refine (hH _ (h.window hx hn)).weaken ?_ le_rfl
  intro u hu v hv
  have hr := alcove_range hx hu
  have h₁ := hv.shortened ((le_abs_self _).trans (h.in_ap_band hr))
  have h₂ : ¬s.dial.Ap c.ann 500 (u 3) := fun he => h₁ (he.mono (mon_pos _).le (by norm_num))
  exact ⟨h₂, hv.turns 500 (by norm_num) (by norm_num) h₂,
    hv.turns 240 (by norm_num) (by norm_num)⟩

end Balcony
end

/-! ## Chamber nominal in a scenario -/

section
open ZoomCalc Silo Stage

section Vacuum

variable [Zoom]

open Filter Cal EE.Spot
local notation "uC" => algebraMap K KC

/-- Raw vacuum when a real medium agrees with a vacuum one. -/
private theorem raw_eq_zero [Cal.ZoomTheory] {g : Cloth K} {x : K4} {l : K} {G : MF}
    (hg : HolAt g x) (hv : EE.IsMetric (g x))
    (hr : ricci g x = l • g x)
    (he : G =ᶠ[nhdsZ x] fun y => (g y).map uC) :
    Raw.E (uC l) G x = 0 := by
  have hn := niceM_zoom.mpr hg
  let G₀ := fun y => (g y).map uC
  have hG : niceM G₀ x := fun j k => nice_map (hn j k)
  have hdm : dm G x = fun i => (dm g x i).map uC := by
    rw [← dm_congr hG he.symm]
    funext i
    ext j k : 1
    exact D_map (E := KC) (hn j k) i
  have hddm : ddm G x = fun i j => (ddm g x i j).map uC := by
    rw [← ddm_congr hG he.symm]
    funext i j
    ext k l : 1
    have h0 := hn k l
    exact (D_congr ((hG k l).diff j) (h0.eventually.mono fun _ h => D_map h j) i).trans
      (D_map (h0.diff j) i)
  have hx : G x = (g x).map uC := hood_self (x := x) he
  have hu : (G x)⁻¹ = ((g x)⁻¹).map uC := by
    rw [hx]
    apply Matrix.inv_eq_left_inv
    rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ hv.isUnit_det]
    exact map_one ((algebraMap K KC).mapMatrix (m := Fin 4))
  have hv' : EE.einstein l (g x) (g x)⁻¹ (dm g x) (ddm g x) = 0 :=
    (hv.einstein_zero_iff (by decide) ..).mpr hr
  rw [Raw.E, density, EE.density]
  have hz : EE.einstein (uC l) (G x) (G x)⁻¹ (dm G x) (ddm G x) = 0 := by
    rw [hu, hx, hdm, hddm, ← EE.map_einstein, hv']
    ext : 1
    exact map_zero uC
  rw [hz, EE.raise_zero, smul_zero]

open T.Glide in
private theorem raw_ann [Cal.ZoomTheory] {g : Ann K} {x : K4} {l : K} {G : MF} {w : ℝ}
    (hg : g.Regular w)
    (hv : ∀ x, g.Quiet (g.pitch x) → ricci g.gCart x = l • g.gCart x)
    (hx : |g.level x| ≤ g.a * g.quiet / 2)
    (he : G =ᶠ[nhdsZ x] fun y => (g.gCart y).map uC) :
    Raw.E (uC l) G x = 0 :=
  let t := Door.tube hg hx
  raw_eq_zero ⟨_,hg.cart_reg.hol _ t⟩ ⟨hg.cart_symm t,(hg.cart_det t).ne.isUnit⟩
    (hv _ (Door.quiet hg hx)) he

end Vacuum

variable [Zoom]

open T.Glide

variable [Request] [Design] [Forecast]

/-- Quiet credentials for a low station. -/
structure Backplate (c : Hall K) (s : Slip) (f : Sky → Cloth K) : Prop extends Balcony c.ann s where
  healthy (a x) : Healthy (f a x)
  agree (a) {x} : |c.level x| ≤ 9 * s.dial.Ldiam → f a x = c.ann.gCart x
  vacuum (x) : c.ann.Quiet (c.ann.pitch x) →
    EE.Spot.ricci c.ann.gCart x = c.lam • c.ann.gCart x

namespace Backplate

variable {c : Hall K} {s : Slip} {f : Sky → Cloth K} (h : Backplate c s f)
include h

theorem near (a x) (hx : |c.level x| ≤ 6 * s.dial.Ldiam) : f a x = c.ann.gCart x :=
  h.agree a (hx.trans (mul_le_mul_of_nonneg_right (by norm_num) (ld_pos s).le))

theorem near_range (a) {u : K4} (hu : InRange s (u 2)) :
    f a (c.ann.pocketChart u) = c.ann.gCart (c.ann.pocketChart u) := by
  apply h.agree
  change |c.ann.level _| ≤ _
  rw [h.toBalcony.level hu]
  exact hu.bound.trans <| mul_le_mul_of_nonneg_right (by norm_num) (ld_pos s).le

theorem arc [ArcTheory] {u} (hp : Post c.ann s u) (a : K → Sky) :
    Arc (fun t => f (a t) (c.ann.pocketChart (u t))) :=
  (h.toBalcony.metric_post hp).congr (fun _ ht => (h.near_range _ (hp.range ht)).symm)

theorem raw [Cal.ZoomTheory] (a) {x} (hx : |c.level x| ≤ 6 * s.dial.Ldiam) :
    Raw.E c.lam (fun y i j => f a y i j) x = 0 := by
  have d := ld_pos s
  have hq := h.toBalcony.shelf_dl <| hx.trans <|
    mul_le_mul_of_nonneg_right (by norm_num) d.le
  refine raw_ann h.regular h.vacuum hq ?_
  filter_upwards [disc_mem_nhdsZ (2 * span s + upkeep s)] with y hy
  have hlt := (Door.high_level h.regular (mem_disc.mp hy)).abs_lt (ld_price s).low
  rw [abs_of_pos d] at hlt
  have he : |c.level y| ≤ 9 * s.dial.Ldiam := by
    rw [← sub_add_cancel (c.level y) (c.level x)]
    refine (abs_add_le ..).trans ?_
    change |c.level y - c.level x| < _ at hlt
    linarith
  exact congrArg (fun v : Rotate.RM => v.map (algebraMap K KC)) (h.agree a he)

end Backplate

private theorem upkeep_of_slide {s t : Slip} (hs : s.SendsTo t) :
    fee s.x s.page ≤ upkeep t := by
  rw [upkeep, ζL, hs.page, hs.x]
  eprice [s.pos]

variable [Block] [Aperture] [Vista] [Bell] [AlmanacTables]
variable [Script] [Desk] [Desk.Compact] [Scenario]

open Stage.Scenario
attribute [local instance] Scenario.calendar
local notation "y₀" => Calendar.slip 0
local notation "y₁" => Calendar.slip 1

theorem balcony_next [T.Fill.Entry] {i : ℤ} (hi : Calendar.Run i) :
    Balcony hall.ann (Calendar.slip (i+1)) :=
  let hd := Calendar.sendsTo hi
  let hc := Calendar.cut hi.next
  ⟨hd.age_ne_zero, hc.old_pos, hc.rate,
   T.Fill.Entry.holds.regular.mono <|
     (T.Fill.Entry.budget i hi).trans (upkeep_of_slide hd)⟩

theorem balcony [T.Fill.Entry] : Balcony hall.ann y₁ :=
  balcony_next Calendar.today

/-- The annular nominal itself is vacuum well beyond even the high diameter. -/
theorem nominal_vacuum [T.Fill.Entry] [Cal.ZoomTheory] {i : ℤ} (hi : Calendar.Run i)
    {x : K4} (hx : |hall.level x| ≤ 1e8 * (Calendar.slip i).nextDial.Hdiam) :
    Raw.E hall.lam (fun y i j => hall.ann.gCart y i j) x = 0 := by
  have b := balcony_next hi
  have h := Calendar.sendsTo hi
  have hd : (Calendar.slip (i+1)).dial = (Calendar.slip i).nextDial :=
    congrArg Dial.atPrices (Slip.dialPrices_step _ _ h.age_ne_zero h.page h.old h.x)
  rw [← hd] at hx
  exact raw_ann b.regular T.Fill.Entry.holds.vacuum (b.shelf_H hx)
    (Filter.Eventually.of_forall fun _ => rfl)

end

/-! ## Applying the short wing coupons

The short chord booths here have exactly the following scales and
pitch. And the swoops, even both ways, will stay in the chamber.
We use this also on motion legs, which describe swoops.
-/

section
open ZoomCalc T.Glide Geo Geo.Echo Relay.Fly

variable [Request] [Design] [Forecast] [Zoom]

structure Latch (g : Ann K) (s : Slip) (r : Skein) : Prop where
  ann : r.b = g
  spun : r.Spun
  pitch : r.pitch = pit s
  fee : r.fee = span s
  cut : r.cut = 2 * span s
  ζ : r.ζ = ζL s
  diam : r.diam = s.dial.Ldiam
  axial : r.k = 0

namespace Latch

variable {g : Ann K} {s : Slip} {r : Skein}

theorem fair (h : Latch g s r) (b : Balcony g s) (w : Sky → Wing K)
    (d : ℝ) {e} (he : e ≤ ζL s) :
    r.Fair w (weather g s (1000 * d)) e d := by
  intro q hq _
  obtain ⟨a,⟨u, hp, hz⟩,rfl⟩ := extra_of hq
  refine ⟨a,rfl,?_⟩
  rw [Skein.Sees, h.ann, h.fee, h.cut, h.ζ]

  exact ⟨u, (b.pose_post hp).mono le_rfl le_rfl le_rfl he, fun _ ht => hz _ ht⟩

open Pen

theorem probe [Geo.Pair] {r : Bool → Skein} (h : ∀ j, Latch g s (r j))
    (b : Balcony g s) {w : Sky → Stave K} {v : Sky → K4 → K} {d}
    (hf : ∀ t, (w t).sail.flag = 0) (hv : ∀ t, v t = fun _ => d)
    (hd : ExactPrice (3 * pit s) d)
    (hw : ∀ a j, (r j).Holds ((w a).wing j))
    (hl : ∀ a j, ((w a).wing j).chart.Legal)
    {x e u p} (hr : Ray s x e u p)
    (a : K → Sky) (τ) (f : Sky → Cloth K) :
    Glass.Probe e τ (f ∘ a) (w ∘ a) (v ∘ a) (g.pocketChart ∘ u) p := by
  rw [funext hv]
  refine Geo.Pair.glass_probe (fun _ => hf _) (fun j => (h j).spun)
    (fun _ => hw _) (fun _ => hl _) (fun j => (h j).pitch) ?_ hd
    hr.mom (hr.pe _ zero_mem_delta) ?_ τ _
  · intro j _
    rw [Skein.Sees, (h j).ann, (h j).fee, (h j).cut, (h j).ζ]
    exact (b.pose_ray hr).sees
  · intro t ht
    exact (hr.hp _ ht).mono (by linarith [b.pit_pos])

private theorem tangent (h : Latch g s r) :
    r.Tangent ≤ CheckL g s := by
  intro u v ht
  unfold CheckL
  rw [← h.ann, ← h.fee]
  exact ⟨ht.y, ht.future, ht.axial h.axial, ht.null, ht.radial⟩

private theorem leg (h : Latch g s r)
    (hc : ∀ X Y, r.Leg X Y → InRange s (Y 2))
    {u v} (hi : r.Leg u v) :
    legL s u v := by
  exact ⟨hc _ _ hi, fun hv' => (hi.shallow (le_trans (min_le_right ..)
    (h.diam.symm ▸ hv'))).le⟩

theorem motion [Geo.Echo] (h : Latch g s r) (b : Balcony g s)
    {w : Sky → Wing K} {m : DSL.Move} {d}
    (hh : ∀ i, r.Holds (w i)) (hw : ∀ i, Made (rulingOf (w i)))
    (hf : ∀ i a, 0 < (w i).chart.light a → (w i).chart.pos a ∈ Atrium g s)
    (hc : ∀ X Y, r.Leg X Y → InRange s (Y 2))
    (hm : m.Legal d) (hd : 0 ≤ d) (he : d ≤ ζL s / 10) :
    Shutter g s (rideOp (rulingOf ∘ w) m) ∧ LGood g s (rideOp (rulingOf ∘ w) m) := by
  constructor
  · apply shutter_of_swoop hm hw
    rintro i X Y ⟨_,_,_,_,ht,_,rfl,_⟩ _
    exact hf _ _ ht
  refine ⟨_, le_gapCost _ m, fun x y hx => ?_⟩
  have hp : r.Plausible (short s x y) := by
    rw [Skein.Plausible, h.fee, h.cut, h.ζ]
    exact plausible_short ..
  have hs := Geo.Echo.short h.spun hh hw hp
    (h.ann.symm ▸ b.band_short hx) hm hd (h.ζ.symm ▸ he)
  rw [h.fee, h.ζ, h.diam, h.ann] at hs
  exact hs.weaken (fun _ _ _ => h.leg hc) h.tangent

end Latch
end

open ZoomCalc T.Glide Pen
open scoped Matrix

variable [Zoom] [ArcTheory]

/-! ## Angular test background -/

variable {g : Ann K} {w : ℝ} (h : g.Regular w) {u : K4}
include h

theorem kc_null (hu : u ∈ g.pocketBand) :
    kc g u ⬝ᵥ (g.gCart (g.pocketChart u) *ᵥ kc g u) = 0 := by
  let q := g.pocket u
  have hq : q ∈ g.band := hu
  have hol : HolAt g.chart q := ⟨_, h.chart_reg.hol _ hq⟩
  change pair _ (difZ _ q _) (difZ _ q _) = _
  rw [← jac_mulVec hol, ← Jacobian.pair_conj]
  have hn := h.null hq
  rw [Spine.g, pair, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hn
  exact (mul_eq_zero.mp hn).resolve_left (inv_ne_zero <| pow_ne_zero _ h.len.pos.ne')

theorem kc_price (hu : u ∈ g.pocketBand) : Price (-w-w) (kc g u) :=
  h.chart_reg.price_difZ hu <| h.k_reg.val ((g.pocket u) 2, (g.pocket u) 3) hu _ mem_disc_self

theorem kc_time (hu : u ∈ g.pocketBand) :
    kc g u 0 = g.vel (g.pocket u) 0 := by
  let q := g.pocket u
  have hq : q ∈ g.band := hu
  have hol : HolAt g.chart q := ⟨_, h.chart_reg.hol _ hq⟩
  rw [kc, ← hol.difZ_apply, difZ_congr (g := fun x => x 0)]
  · exact (HasDifZ.id.apply 0).difZ
  have hpos : 0 < g.wide - |q 2 - g.p₀| := sub_pos.mpr hq

  obtain ⟨r, hr⟩ := exists_exact hpos.ne'
  filter_upwards [disc_mem_nhdsZ r] with y hy
  apply h.time
  rw [show y ∈ g.band ↔ |y 2 - g.p₀| < g.wide from Iff.rfl,
    ← sub_add_sub_cancel (y 2) (q 2) g.p₀]
  apply (abs_add_le ..).trans_lt
  exact lt_sub_iff_add_lt.mp ((mem_disc.mp hy).apply 2 |>.abs_lt hr.low |>.trans_eq
    (abs_of_pos hpos))

theorem kc_low (hu : u ∈ g.pocketBand) : Low w (kc g u) := by
  intro hz
  have ht := hz.apply 0
  rw [kc_time h hu] at ht
  change g.pocket u ∈ g.band at hu
  have ht' := ht.mul_price (h.vel_t hu).inv
  rw [mul_inv_cancel₀ (h.vel_t hu).pos.ne', add_neg_cancel] at ht'
  exact ExactPrice.one.low ht'

omit h

variable [Request] [Design] [Forecast] {s : Slip} {c : Hall K} {f : Sky → Cloth K}

theorem Backplate.shadow (b : Backplate c s f) (hu : InRange s (u 2)) :
    Shadow c.ann s.dialPrices.Δ u := by
  have hf : 200 * upkeep s ≤ s.dialPrices.Δ := by
    rw [upkeep, ζL, b.toBalcony.fees]
    change _ ≤ s.x * Dial.room _
    eprice [s.pos]
  have hp := b.toBalcony.band hu
  have := upkeep_pos s
  exact
    { pos := by linarith
      healthy := b.near_range 0 hu ▸ b.healthy 0 _
      null := kc_null b.regular hp
      price := (kc_price b.regular hp).mono (by linarith)
      low := (kc_low b.regular hp).mono (by linarith) }

theorem Backplate.probe (b : Backplate c s f) {τ : K} {g : K → K4 → Wing.M4}
    {w : K → Stave K} {B : K → K4 → K}
    {x e u p} (hr : Ray s x e u p) (ha : AGap c.ann s x e u p)
    (h : Grips c.ann (X s x) s.dialPrices.Δ u τ g w B) :
    Glass.Probe e τ g w B (c.ann.pocketChart ∘ u) p := by
  have hz := b.toBalcony.ζ_pit
  have hp := b.toBalcony.pit_pos
  have post : Post c.ann s u := hr.post (by linarith)
  refine h.probe hr ha (fun _ ht => b.shadow (post.range ht)) (le_trans ?_ hr.depth.le_X)
  linarith [b.toBalcony.pit_span, Δ_ζA s, ζA_lt_ζ s]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Clip
