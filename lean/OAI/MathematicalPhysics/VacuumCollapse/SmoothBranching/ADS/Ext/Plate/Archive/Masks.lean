module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Archive.Layout
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Archive.Calibration
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Analytic estimates for the masks

Two radial transitions, and one to either side of the singular level;
the latter is used to suppress the mixed phase on a small region
near that level. Regularity to the needed width:
the radius is holomorphic away from zero, and level is holomorphic
in a tube around its zero. These suffice since the transitions
are constant steps in the remaining regions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Archive

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Ultra

variable [Zoom]

theorem small {a : K} (h : High 0 a) : |a| < 1 := by
  simpa only [abs_one] using h.abs_lt ExactPrice.one.low

theorem high_square {a b : K} {p} (ha : Price p a) (d : High p (b-a)) :
    High (p+p) (b^2 - a^2) := by
  have hb := d.price.add ha
  rw [sub_add_cancel] at hb
  rw [sq_sub_sq]
  exact (hb.add ha).mul_high d

theorem radius_sq (x : Fin 4 → K) :
    Hall.radius x ^ 2 = (Hall.spatialPart x ⬝ᵥ Hall.spatialPart x) :=
  K.sq_sqrt (Finset.sum_nonneg (fun _ _ => mul_self_nonneg _))

theorem radius_hol [ElemTheory] {z : Pt K} (hz : 1 ≤ Hall.radius z.1) :
    Hol (fun u => Hall.radius u.1) (disc 0 z) := by
  obtain ⟨p, h⟩ := exists_exact (zero_lt_one.trans_le hz).ne'
  have hp : p ≤ 0 := by
    by_contra! e
    exact (small (h.price.high e)).not_ge (hz.trans (le_abs_self _))
  have hr := (h.pow 2).low
  rw [radius_sq, Nat.cast_ofNat, two_mul] at hr
  have hx := Hol.id (U := disc 0 z)
  refine (hol_sqrt hr).comp (.sum (fun i _ =>
    (hx.fst.apply i.succ).mul (hx.fst.apply i.succ))) ?_
  intro u hu
  rw [mem_disc]
  simpa only [radius_sq] using high_square h.price (radius_high ((mem_disc.mp hu).fst.mono hp))

variable [Request] [Design] [Forecast]

theorem wide_lower (y : Slip) : 2*y.x ≤ gauge y ∧ 10*y.x ≤ width y 80 := by
  unfold gauge width
  constructor <;> price [y.pos]

/-- Extra geometry to decode the masks. Holomorphy of level
is needed only very close to zero. -/
structure Weather [Block] [Rules] (d : Date) (a : Hall K) (y : Slip) : Prop
    extends Season d a y where
  s_read : Reads a.s d.hall.s
  s_pos : 0 < a.s
  s_low : Low y.x a.s
  level_hol {z} : Price 0 (a.level z / hem y.X) →
    Hol a.level (disc (gauge y) z)

namespace Weather
variable [Block] [Rules] {d : Date} {a : Hall K} {y : Slip} (h : Weather d a y)
include h

/-! All three masks are of the form rise(f). -/

def rimArg {R : Type} [Field R] [Hall.Scalar R] (X : R) : Fn R :=
  fun z => (radius X - Hall.radius z.1) * X

def lipArg {R : Type} [Field R] [Hall.Scalar R] (a : Hall R) (X : R) : Fn R :=
  fun z => (a.R z.1 - line X) * X

def test {R : Type} [Field R] [Hall.Scalar R] (a : Hall R) (X : R) : Fn R :=
  fun z => a.level z.1 / hem X

def notchArg {R : Type} [Field R] [Hall.Scalar R] (a : Hall R) (X : R) : Fn R :=
  fun z => test a X z ^ 2 - 200 ^ 2

theorem rimArg_models : ModelsOn (rimArg y.X) (rimArg d.slip.X) band :=
  fun _ _ _ r => (((Reads.ofNat 6).sub (h.X.inv h.pos.ne')).sub (radius_read r.fst)).mul h.X

theorem lipArg_models : ModelsOn (lipArg a y.X) (lipArg d.hall d.slip.X) band := by
  intro _ _ _ r
  have rr := ((radius_read r.fst).sub (.ofNat 3)).div h.s_read h.s_pos.ne'
  have u := (Reads.ofNat 103 (A := K)).div (.ofNat 1000) (by norm_num)
  exact (rr.sub (u.add (h.X.inv h.pos.ne'))).mul h.X

theorem notchArg_models : ModelsOn (notchArg a y.X) (notchArg d.hall d.slip.X) band := by
  intro _ _ _ r
  have e := (h.X.pow 10).inv (pow_pos h.pos 10).ne'
  exact (( (h.level (Set.mem_univ _) r.fst).div e (hem_pos h.pos).ne').pow 2).sub
    ((Reads.ofNat 200).pow 2)

theorem rim_models : ModelsOn (rim y.X) (rim d.slip.X) band :=
  fun _ b _ r => (h.rimArg_models b r).smoothTransition

theorem lip_models : ModelsOn (lip a y.X) (lip d.hall d.slip.X) band :=
  fun _ b _ r => (h.lipArg_models b r).smoothTransition

theorem notch_models : ModelsOn (notch a y.X) (notch d.hall d.slip.X) band :=
  fun _ b _ r => (h.notchArg_models b r).smoothTransition

/-! Even through the regions of possibly poor regularity of radius
or level, the key arguments vary slowly. -/

variable {z u : Pt K}

theorem rim_slow (e : u ∈ disc (gauge y) z) :
    rimArg y.X u ∈ disc 0 (rimArg y.X z) := by
  rw [mem_disc, rimArg, rimArg, ← sub_mul, sub_sub_sub_cancel_left]
  have f := (radius_high (mem_disc.mp e).fst).neg
  rw [neg_sub] at f
  exact (f.mul_price h.exact.price).mono (by linarith only [(wide_lower y).1, y.pos])

theorem lip_slow (e : u ∈ disc (gauge y) z) :
    lipArg a y.X u ∈ disc 0 (lipArg a y.X z) := by
  rw [mem_disc, lipArg, lipArg, ← sub_mul, sub_sub_sub_cancel_right,
    Hall.R, Hall.R, ← sub_div, sub_sub_sub_cancel_right]
  have f := radius_high (mem_disc.mp e).fst
  exact ((f.div h.s_low).mul_price h.exact.price).mono (by linarith only [(wide_lower y).1])

theorem test_slow (e : u ∈ disc (gauge y) z) :
    High 0 (test a y.X u - test a y.X z) := by
  rw [test, test, ← sub_div]
  have f := h.lip (mem_disc.mpr (mem_disc.mp e).fst)
  exact (f.div (h.exact.pow 10).inv.low).mono (by
    rw [Nat.cast_ofNat]
    linarith only [(wide_lower y).2])

theorem small_radius (r : Hall.radius z.1 < 1) (e : u ∈ disc (gauge y) z) :
    rim y.X u = 1 ∧ lip a y.X u = 0 := by
  have lt : Hall.radius u.1 < 2 := by
    have hd := radius_high (mem_disc.mp e).fst
    linarith only [r, (abs_lt.mp (small (hd.mono (gauge_nn y)))).2]
  constructor
  · refine rim_on h.pos ?_
    have t := small (h.exact.inv.price.high (by simpa using y.pos))
    linarith only [lt, (abs_lt.mp t).2]
  · refine lip_off h.pos (le_trans (b := 0) ?_ ?_)
    · exact div_nonpos_of_nonpos_of_nonneg (by linarith only [lt]) h.s_pos.le
    · exact add_nonneg (by norm_num) (inv_pos.mpr h.pos).le

theorem far_level (big : ¬ Price 0 (test a y.X z)) (e : u ∈ disc (gauge y) z) :
    notch a y.X u = 1 := by
  refine notch_on h.pos ?_
  rw [← le_div_iff₀ (hem_pos h.pos), ← abs_of_pos (hem_pos h.pos), ← abs_div]
  change 10^7 ≤ |test a y.X u|
  by_contra! r
  have pu := ((Price.ofNat 10).pow 7).of_abs_le (r.le.trans (le_abs_self _))
  rw [mul_zero] at pu
  exact big (by simpa using pu.sub (h.test_slow e).price)

variable [ElemTheory]

theorem rim_hol (z : Pt K) : Hol (rim y.X) (disc (gauge y) z) := by
  rcases lt_or_ge (Hall.radius z.1) 1 with r | r
  · exact (Hol.const 1).congr fun _ e => (h.small_radius r e).1.symm
  · have f := (radius_hol r).mono (disc_anti (gauge_nn y))
    have a : Hol (rimArg y.X) (disc (gauge y) z) := ((Hol.const _).sub f).mul (.const _)
    exact (hol_smoothTransition _).comp a fun _ => h.rim_slow

theorem lip_hol (z : Pt K) : Hol (lip a y.X) (disc (gauge y) z) := by
  rcases lt_or_ge (Hall.radius z.1) 1 with r | r
  · exact (Hol.const 0).congr fun _ e => (h.small_radius r e).2.symm
  · have f := (radius_hol r).mono (disc_anti (gauge_nn y))
    have g : Hol (lipArg a y.X) (disc (gauge y) z) := by
      unfold lipArg Hall.R
      simp_rw [div_eq_mul_inv]
      exact (((f.sub (.const _)).mul (.const _)).sub (.const _)).mul (.const _)
    exact (hol_smoothTransition _).comp g fun _ => h.lip_slow

theorem notch_hol (z : Pt K) : Hol (notch a y.X) (disc (gauge y) z) := by
  by_cases b : Price 0 (test a y.X z)
  · refine (hol_smoothTransition (notchArg a y.X z)).comp
      (f := notchArg a y.X) ?_ ?_
    · have f : Hol (test a y.X) (disc (gauge y) z) := by
        have g : Hol (fun u => a.level u.1) (disc (gauge y) z) :=
          (h.level_hol b).comp Hol.id.fst fun _ e => (mem_disc.mp e).fst
        unfold test
        simp_rw [div_eq_mul_inv]
        exact g.mul (.const _)
      exact (f.pow 2).sub (.const _)
    · intro u e
      rw [mem_disc, notchArg, notchArg, sub_sub_sub_cancel_right]
      simpa using high_square b (h.test_slow e)
  · exact (Hol.const 1).congr fun _ e => (h.far_level b e).symm

theorem masks : Masks a y where
  rim := by
    refine Cut.rise (gauge_nn y) h.rimArg_models.lifts (fun _ _ _ => rfl)
      ?_ ?_ (fun z _ => h.rim_hol z)
    · intro _ _ z _; simp only [radius_shift]
    · intro _ _ z _; simp only [radius_rot]
  lip := by
    refine Cut.rise (gauge_nn y) h.lipArg_models.lifts (fun _ _ _ => rfl)
      ?_ ?_ (fun z _ => h.lip_hol z)
    · intro _ _ z _; simp only [R_shift]
    · intro _ _ z _; simp only [R_rot]
  notch := by
    refine Cut.rise (gauge_nn y) h.notchArg_models.lifts (fun _ _ _ => rfl)
      ?_ ?_ (fun z _ => h.notch_hol z)
    · intro _ _ z _; simp only [h.shift_level]
    · intro _ _ z _; simp only [h.rot_level]

end Weather

/-! ## Rendering

Given the masks, a simultaneous reading of all five brick fields,
and a successful reading of the patchwork, we can read both
the combined plate and the marker values. We keep the plate
as a parameter: when rendering an outgoing plate we only have
agreement with the decoded plate on slit.
-/

structure Fired (u : Grounds K) (r : Hy (Grounds ℝ)) : Prop where
  far : ModelsOn u.far r.far band
  sky : ModelsOn u.sky r.sky band
  phase : ModelsOn u.phase r.phase band
  graph : ModelsOn u.graph r.graph band
  axis : ModelsOn u.axis r.axis band

omit [Request] [Design] [Forecast] in
theorem flags_models {f : Fn K} {r : Hy (Fn ℝ)} (h : ModelsOn f r band) :
    ModelsOn (flags f) (flags r) band :=
  fun _ b _ e => (((Reads.ofNat 2).mul (h b e)).sub .one).smoothTransition

/-- Width allowed for incoming and outgoing plates. -/
abbrev W (y : Slip) := width y 94

theorem gauge_small (y : Slip) : 3 * gauge y ≤ W y := by
  unfold W gauge width
  price [y.pos]

theorem W_pin (y : Slip) : W y < width y 96 := by
  unfold W width
  price [y.pos]

theorem pinWide (y : Slip) : gauge y < width y 96 :=
  lt_of_le_of_lt (by linarith only [gauge_small y, gauge_nn y]) (W_pin y)

theorem pinPositive (y : Slip) : 0 < width y 96 :=
  (gauge_nn y).trans_lt (pinWide y)

variable [Block] {d : Date} {a : Hall K} {y : Slip}

abbrev paper (d : Date) (c : Hy Cache) : Hy (Grounds ℝ) :=
  fields d.slip.X c.draft

/-- A cache that reads the plate, up to the target (not yet asserting
the checkpoint tests). -/
structure Photograph (d : Date) (c : Hy Cache) (p : Plate K) (far sky : Fn K) : Prop where
  plate : Plate.Models p (showPlate d.hall d.slip.X c)
  target : ModelsOn p.target (showTarget d.hall d.slip.X c) band
  far_link : ModelsOn far (paper d c).far band
  sky_link : ModelsOn sky (paper d c).sky band

namespace Weather

variable [Rules] (h : Weather d a y)
include h

theorem pin_read : Reads (pin y.X) (pin d.slip.X) :=
  (h.X.pow _).inv (pow_pos h.pos _).ne'

theorem pin_exact : ExactPrice (width y 96) (pin y.X) := by
  have e := (h.toSeason.power 96).inv
  rwa [neg_neg] at e

theorem fine : Fine y (pin d.slip.X) :=
  ⟨_, pinWide y, _, h.pin_exact, h.pin_read⟩

theorem cap_read : Reads (cap a y.X) (cap d.hall d.slip.X) := by
  refine Reads.sub ?_ (h.X.inv h.pos.ne')
  unfold tight
  by_cases b : a.lane = .main
  · rw [ite_eq_left b]
    refine (h.d_read.pow _).congr ?_
    filter_upwards [h.lane] with i e
    rw [ite_eq_left (e.trans b)]
  · rw [ite_eq_right b]
    refine (h.d_read.pow _).congr ?_
    filter_upwards [h.lane] with i e
    rw [ite_eq_right (e.symm ▸ b)]

variable {c : Hy Cache} {g : Graft K} {u : Grounds K} {p : Plate K}

theorem models (r : Shard d a y c.roll g) (b : Fired u (paper d c)) :
    Plate.Models (plate a y.X u g) (showPlate d.hall d.slip.X c) where
  mix := by
    intro z hz x e
    exact ((flags_models b.far hz e).mul ((h.rim_models hz e).mul (h.notch_models hz e))).mul
      (b.phase hz e)
  graph := by
    intro z hz x e
    have ax := b.axis hz e
    have bulk := ax.add (((h.lip_models hz e).mul (flags_models b.sky hz e)).mul
      ((b.graph hz e).sub ax))
    have s := r.rep h.fine (band_subset_slit hz) e
    exact s.snd.fst.add ((Reads.one.sub s.fst).mul bulk)

theorem photograph [Theory] (b : Fired u (paper d c))
    (r : Valid (W y) p) (m : Plate.Models p (showPlate d.hall d.slip.X c)) :
    Photograph d c p u.far u.sky :=
  ⟨m, r.read.renders m h.pin_read h.pin_exact (pinPositive y) (W_pin y).le, b.far, b.sky⟩

theorem snap [TransferTheory] [FilterTheory]
    (r : Regular (W y) p.S) (m : Plate.Models p (showPlate d.hall d.slip.X c)) :
    Snapshot y.time.inherited (cap a y.X) d.slip.time.inherited
      (cap d.hall d.slip.X) (pin d.slip.X) p.S (showPlate d.hall d.slip.X c).S :=
  .make r m.mix h.pin_exact h.pin_read (pinPositive y) (W_pin y).le
    h.nu h.time_pos h.cap_read

end Weather

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Archive
