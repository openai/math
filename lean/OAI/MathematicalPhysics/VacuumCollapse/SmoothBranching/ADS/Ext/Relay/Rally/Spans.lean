module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rally.Foyer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wax.RangeVein
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Opening and polar movements

* `opening`: venue through the cap and along the upper
  part of the collar.
* `Layout`: positions of the polar entry lane; activity
  region through the waist.

We need the ease of pacing through these regions (in the
active waist there'll additionally be a depth test).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rally

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc DSL Room Room.Zones Wax Heel Stave Silo
open Zinc (Iron)

open Room.CapStage AxK

variable [Zoom]

/-! ## Moving in a belt -/

private theorem pace_R (h : Hall K) {t} {x y : Pin}
    (g : Zones.Frame.pace ⟨h.s, t⟩ x y) :
    High t (h.R y.2 - h.R x.2) := by
  rw [Hall.R, Hall.R, ← sub_div, sub_sub_sub_cancel_right]
  exact g.2

private theorem ratio_high {a b c d : K} {p : ℝ}
    (ba : High p (a - c)) (bd : High p (b - d))
    (b0 : Low 0 b) (d0 : Low 0 d)
    (pr : Price 0 (c/d)) :
    High p (a/b - c/d) := by
  have eq : a/b - c/d = ((a-c) - (c/d) * (b-d)) / b := by
    rw [eq_div_iff b0.ne_zero, sub_mul, div_mul_cancel₀ _ b0.ne_zero,
        mul_sub, div_mul_cancel₀ _ d0.ne_zero]
    abel
  rw [eq]
  simpa using (ba.sub (by simpa using pr.mul_high bd)).div b0

section

private theorem srad_low {x} (h : belt 0.385 x) : Low 0 (srad x) := by
  apply bright_one.low.of_abs_le
  apply le_trans _ (le_abs_self _)
  rw [abs_one]
  linarith only [abs_le.mp (thin_shell h)]

variable [AxK.Theory]

private theorem sdir_high {x y : KV 4} {p : ℝ} (hx : belt 0.385 x) (hy : belt 0.385 y)
    (h : High p (y - x)) :
    High p (sdir y 2 - sdir x 2) := by
  have eq z : sdir z 2 = z 3 / srad z := (div_eq_inv_mul ..).symm
  rw [eq, eq]
  refine ratio_high (h.apply 3) (high_srad_sub h) (srad_low hy) (srad_low hx) ?_
  rw [← eq]
  exact (price_dr x).apply 3

private theorem u_high {x y : KV 4} {p : ℝ} (hx : belt 0.385 x) (hy : belt 0.385 y)
    (h : High p (y - x)) :
    High p (Polaris.u y - Polaris.u x) := by
  unfold Polaris.u
  refine ratio_high ?_ (high_srad_sub h) (srad_low hy) (srad_low hx) ?_
  · obtain ⟨_, hp, pr⟩ := h
    exact ⟨_, hp, price_cylrad_sub pr⟩
  · have pos := (srad_nonneg x).lt_of_ne' (srad_low hx).ne_zero
    refine Price.one.of_abs_le ?_
    rw [abs_div, abs_one, abs_of_nonneg (cylrad_nonneg _), abs_of_pos pos]
    exact (div_le_one pos).mpr (cylrad_le x)

end

/-! ## The collar -/

variable [Request] [Design] [Forecast] [Block] [Grain]

section
variable [Peaks]

omit [Request] [Design] [Forecast] [Block] in
private theorem peak_height (x : K) : 0.116 ≤ Peaks.peakK x := by
  apply le_max_of_le_right
  refine le_trans ?_ (K.real_strictMono.monotone (le_add_of_nonneg_right
    (mul_nonneg (by norm_num) Grain.ep_pos.le)))
  exact le_of_eq (by norm_num [map_ofNat])

/-- Motion test for peaks. -/
def SmoothPeak : Prop :=
  ∀ ⦃t : ℝ⦄ ⦃x y⦄, High t (x-y) → High t (Peaks.peakK x - Peaks.peakK y)

variable {c : Coupon} {μ : K} {z : KV 4 → K}
variable (b : Budget c μ) (age : c.y.slip.age = 0)
include b age

omit [Grain] [Peaks] in
private theorem tiny : c.y.hall.d ^ s 264 ≤ (0.01 : K) := by
  have hi := ((b.scale age).price.pow (s 264)).high (q := 0) (by eprice [])
  have lo : Low 0 (0.01 : K) := by
    have g := (ExactPrice.real (by norm_num : (0.01 : ℝ) ≠ 0)).low
    norm_num [map_ofNat] at g ⊢
    exact g
  have h := hi.abs_lt lo
  rw [abs_of_pos (by norm_num : (0 : K) < 0.01)] at h
  exact (abs_lt.mp h).2.le

variable (top : IsTop c.y.hall z)
include top

private theorem fit {x} (hx : belt 0.385 x) :
    High (s 265) (z x - c.y.hall.R x + Peaks.peakK (sdir x 2)) := by
  have g := b.scale age
  have radius := shell_of_belt (by norm_num) hx
  have p7 : Price 0 (7 : K) := by simpa only [map_ofNat] using Price.real 7
  have hi := p7.mul (g.price.pow (s 270))
  refine (hi.high (by eprice [])).of_abs_le ?_
  rw [abs_of_nonneg (le_trans (mul_nonneg (by norm_num) (pow_nonneg g.pos.le _))
    (top x radius).1)]
  exact (top x radius).2.trans (le_abs_self _)

private abbrev dome (c : Coupon) (z : KV 4 → K) : Chamber :=
  upperAt c.y.hall.s (K.real Grain.p) z

variable [AxK.Theory]

private theorem z_high (peaks : SmoothPeak)
    {x y : Pin} (hx : belt 0.385 x.2) (hy : belt 0.385 y.2)
    (pace : (dome c z).frame.pace x y) :
    High (s 265) (z y.2 - z x.2) := by
  have le : (s 265 : ℝ) ≤ Wage.dome := by eprice []
  have dr := (pace_R _ pace).mono le
  have dp := (peaks (sdir_high hx hy pace.1.snd)).mono le
  have dz := (fit b age top hy).sub (fit b age top hx)
  rw [add_sub_add_comm, sub_sub_sub_comm] at dz
  simpa using (dz.sub dp).add dr

private theorem dome_stable (peaks : SmoothPeak)
    {x y : Pin} (hx : x.2 ∈ (dome c z).region)
    (pace : (dome c z).frame.pace x y) :
    y.2 ∈ (dome c z).region := by
  have h := pace.1.snd.mono (show 0 ≤ Wage.dome by eprice [])
  have hy := hx.1.high h
  refine ⟨hy, ?_⟩
  rcases hx.2 with l|p
  · exact .inl (l.high seed_low (thin_shell hx.1) h)
  · right
    have m : High (s 265) (max (-z y.2) 0 - max (-z x.2) 0) := by
      apply (z_high b age top peaks hx.1 hy pace).of_abs_le
      refine (abs_max_sub_max_le_abs ..).trans ?_
      rw [neg_sub_neg, abs_sub_comm]
    simpa using m.price.add p

variable [PiecerAll] [Iron] [Press] [Head] [Harmony] [Loom] [Facia] [Keel]

omit age in
theorem opening (peaks : SmoothPeak)
    (fresh : c.Fresh) (w : Wallet.Sealed c) :
    Covered c μ .opening (VenueLane.opening.probes c μ z) := by
  have roof v := w.roof v fresh.age top
  have seat (x : Pin) (hx : x.2 ∈ (dome c z).region) : Seated c x := by
    rcases (roof x.1).height hx with l|r
    · exact .inr (cap_axis hx.1 l)
    · exact .inl (le_trans (by
        linarith only [tiny b fresh.age, peak_height (sdir x.2 2)]) r)
  exact Calm.covered (i := .opening) (C := dome c z) b {
    earned := fresh
    crop := rfl
    chooses := fun r => by cases r <;> decide
    plain := rfl
    grid := rfl
    charge := by
      intro x hx
      refine ⟨hx.1, ?_⟩
      exact ((roof x.1).height hx).imp_right sub_le_comm.mp
    seat := seat _
    paid := ⟨rfl, b.pays fresh.age (show Wage.dome ≤ _ by eprice [])⟩
    hol := fun d _ hx =>
      fresh_hol b fresh d (show 0 ≤ Wage.dome by eprice [])
        (Or.imp_left (fun r => ⟨r, show _ ≤ Wage.dome by eprice []⟩) (seat _ hx))
    stable := dome_stable b fresh.age top peaks
    secure := fun scope _ _ ⦃v _ _ _⦄ leg =>
      (roof v).upper.secure _ _ (leg.sways scope) }

end

/-! ## Waist -/

open Room.Polaris

/-- Positions and frame through the waist. -/
structure Layout (c : Coupon) (P : Pier) : Prop where
  frame : P.lines.frame = ⟨c.y.hall.s, s 302⟩
  region : P.lines.region = Wallet.cap 0.385 0.625
  active : P.lines.active = {x ∈ Wallet.cap 0.385 0.625 |
    LEstd (0.225 * K.real Grain.p) (u x) ∧
    LEstd |c.y.hall.R x - 0.116| (0.605 * K.real Grain.ep)}

namespace Layout

variable {c : Coupon} {P : Pier} (l : Layout c P)
variable {x y : Pin}
include l

theorem polar [AxK.Theory] (hx : x ∈ polarPocket) (pace : P.lines.frame.pace x y) :
    y ∈ polarPocket := by
  rw [l.frame] at pace
  exact polarAt_disk (σ := c.y.hall.s) seed_low hx
    (pace.1.snd.mono (show 0 ≤ (s 302 : ℝ) by eprice []))

omit l [Request] [Design] [Forecast] [Block] [Grain] in
private theorem translate {a b d e : K} (h : LEstd a b)
    (g : High 0 ((d - e) - (a - b))) : LEstd d e := by
  rintro ⟨r, pos, le⟩
  have lo := (ExactPrice.real (half_pos pos).ne').low
  have w := (abs_lt.mp (g.abs_lt lo)).2
  apply h
  refine ⟨r/2, half_pos pos, ?_⟩

  have pos' : 0 < K.real (r/2) := by simpa using K.real_strictMono (half_pos pos)
  rw [abs_of_pos pos'] at w
  have sum : K.real (r/2) + K.real (r/2) = K.real r := by rw [← map_add, add_halves]
  linarith only [sum, w, le]

variable [AxK.Theory]

theorem active_of (hx : x.2 ∈ P.lines.active) (pace : P.lines.frame.pace x y) :
    y.2 ∈ P.lines.active := by
  rw [l.active] at hx ⊢
  have hy := l.polar hx.1 pace
  rw [l.frame] at pace
  have pos : 0 ≤ (s 302 : ℝ) := by eprice []
  refine ⟨hy, translate hx.2.1 ?_, translate hx.2.2 ?_⟩
  · have g := u_high hx.1.1 hy.1 (pace.1.snd.mono pos)
    simpa using g.neg
  · rw [sub_sub_sub_cancel_right]
    exact ((pace_R _ pace).mono pos).of_abs_le (by
      simpa using abs_abs_sub_abs_le_abs_sub (c.y.hall.R y.2 - 0.116) (c.y.hall.R x.2 - 0.116))

variable {μ : K} (b : Budget c μ)
include b

theorem pace_of (h : High ((s 302 : ℝ) + Wage.sp c.dw) (y - x)) :
    P.lines.frame.pace x y := by
  rw [l.frame]
  exact b.pace le_rfl h

/-- The fine chamber price also fits the *relative* test of these
poses, even right at a coincidence. -/
theorem near [ArcTheory] (age : c.y.slip.age = 0)
    (mark : VeinMark P) (h : High c.y.slip.x (y - x)) :
    P.lines.near x y := by
  let r := (s 302 : ℝ) + Wage.sp c.dw
  have dy : y ∈ disc r x := h.mono (b.pays age (by eprice []))
  refine ⟨l.pace_of b dy, ?_⟩
  intro act i _
  have hol : Hol (fun w : Pin => P.lines.z i w.2) (disc r x) :=
    (mark.hol i x act).mono (fun _ => l.pace_of b)
  have bound (w : Pin) (hw : w ∈ disc r x) : Price 0 (P.lines.z i w.2) := by
    have pair := mark.pair i _ (l.active_of act (l.pace_of b hw))
    apply Price.one.of_abs_le
    exact sq_le_sq.mp (by linarith only [pair, sq_nonneg (P.lines.dot i w.2)])
  have dz := hol.high_sub_disc bound dy mem_disc_self h
  have low : Low (Wage.sp c.dw) (P.lines.frame.σ + |P.lines.z i x.2|) := by
    rw [l.frame]
    apply b.spin.low.of_abs_le
    rw [abs_of_pos b.spin.pos]
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans (le_abs_self _)
  refine (dz.div low).mono ?_
  unfold r
  eprice [b.funds age]

omit b in
theorem hot_of (mark : VeinMark P)
    (act : x.2 ∈ P.lines.active) (pace : P.lines.frame.pace x y) {i} (hot : P.Hot i x.2) :
    y.2 ∈ P.lines.active ∧ P.Hot i y.2 := by
  refine ⟨l.active_of act pace, ?_⟩
  obtain ⟨dz, dd⟩ := mark.move i x y act pace
  have lo : Low 0 (P.lines.dot i x.2) := by
    by_contra n
    have d : High 0 (P.lines.dot i x.2) := not_not.mp n
    have pair := mark.pair i _ act
    rw [pow_two, pow_two] at pair
    exact bright_one.low (by rw [← pair]; simpa using (d.mul d).add (hot.2.mul hot.2))
  have dd := dd.abs_lt lo
  rw [abs_of_nonneg hot.1] at dd
  refine ⟨by linarith only [(abs_lt.mp dd).1], ?_⟩
  simpa using (dz.mono (show 0 ≤ (s 302 : ℝ) by eprice [])).add hot.2

end Layout

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rally
