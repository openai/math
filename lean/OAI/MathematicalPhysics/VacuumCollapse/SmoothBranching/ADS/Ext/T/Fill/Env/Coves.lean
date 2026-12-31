module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill.Env.Fees
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Screw.BridgeTimeLaws
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.Man
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.BridgeLayout
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Block positions and quiet sleeves

Geometry of the sectors in block units (`tick`) and in quiet units
of a finalized annulus (`mark`). For the application to the actual
solutions we also need to connect with real coordinates.

We also establish some facts about the recipe that hold on the real level,
e.g. that we have a true vacuum on each private sleeve, even in the
new frame for that disk.

Supposing we served both finalizations (main first, then disks), how
does this feed back into the rest of the iteration? We build

* effective inputs for a dawn restart,
* the environment tickets for both runs,
* the kit for patching the final solutions. This last part is where
  we ensure that everywhere on the overlap (in particular in the
  satellite sleeve), we really have the reservoir metric, not just
  a definite number of orders of agreement.

See ADS `tglide` (layout, sleeves, sealing).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill.Env

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Filter Ultra ZoomCalc Stage Silo Glide
open scoped Topology ContDiff Matrix.Norms.Elementwise
open Room.Station (Backdrop)
open Calendar (Stamp)
open ZoomCalc.Cart

section

/-! ## Pitch displacement -/

def mark {α : Type} [Field α] (a : Ann α) (x : Fin 4 → α) : α :=
  (a.pitch x - a.pdag) / a.quiet

theorem mark_level {α : Type} [Field α] (a : Ann α) (ha : a.quiet ≠ 0) (x) :
    a.level x = mark a x * (a.a * a.quiet) := by
  unfold Ann.level Ann.x mark; field_simp

theorem mark_tube {a : Hall ℝ} (ha : 0 < a.tube) (x) :
    a.level x = mark a.ann x * a.tube :=
  mark_level a.ann (right_ne_zero_of_mul ha.ne') x

variable [Request] [Design] [Block]

def gapWt : Lane → ℝ
 | .main => s 580
 | .disk _ => s 475

theorem gap_pos (l) : 0 < gapWt l := by
  cases l <;> rw [gapWt] <;> eprice []

theorem quiet_stamp (l) : Stamp (gapWt l) (quiet .base l) := by
  cases l <;> exact Calendar.Tag.of_exact (.mon _) (mon_pos _)

/-- Allow arbitrarily large time when testing a stationary region. -/
def Frame (x : KV 4) (xr : Hy (V 4)) : Prop :=
  ∃ t : Hy ℝ, Reads x (Ax.shiftT t xr)

theorem frame_exists {xr : Hy (V 4)} (h : Ev (Hall.radius xr ≤ 6)) : ∃ x, Frame x xr := by
  have b : Ev (Box (Ax.shiftT (-xr 0) xr)) := by
    filter_upwards [h] with _ hx
    exact ⟨hx, by change |xr 0 + _| ≤ _; simp⟩
  obtain ⟨x,hx⟩ := box_represent b
  exact ⟨x,_,hx⟩

namespace Frame
variable {x : KV 4} {xr : Hy (V 4)}

theorem shift (hx : Reads x xr) (t : Hy ℝ) : Frame x (Ax.shiftT t xr) :=
  ⟨-t, hx.congr (.of_forall (by intro; rw [← Ax.shiftT_add, neg_add_cancel, Ax.shiftT_zero]))⟩

theorem of_reads (hx : Reads x xr) : Frame x xr :=
  ⟨0, hx.congr (.of_forall (Ax.shiftT_zero xr).symm)⟩

theorem radius [AxK.Theory] (h : Frame x xr) : Reads (Hall.radius x) (Hall.radius xr) :=
  let ⟨_, hx⟩ := h
  have p := AxK.model_srad (Set.mem_univ _) hx
  p

end Frame

variable [Forecast] [Ridge] [Loop] [Fleet]

abbrev ship (l : Lane) : Ann K := (Fleet.naked l).ann

theorem tick_mul (l : Lane) (x) :
    tick l x * quiet .base l = (ship l).pitch x - (ship l).p₀ :=
  div_mul_cancel₀ _ (quiet_stamp l).ne_zero

theorem quiet_narrow (l) : 200 * quiet .base l < (ship l).wide := by
  have g := (Fleet.good l).regular.wide
  have p := ((Price.ofNat 200).mul (quiet_stamp l).price).high
    (show 0 < 0 + gapWt l from by rw [zero_add]; exact gap_pos l)
  exact (le_abs_self _).trans_lt ((p.abs_lt (pos_low g)).trans_eq (abs_of_pos g.pos))

theorem double_quiet {l : Lane} {x} (hx : x ∈ doubleQuiet l) :
    |tick l x| ≤ 2 ∧ x ∈ (ship l).tube := by
  change |(ship l).pitch x - _| < _ at hx
  have hp := (quiet_stamp l).pos
  constructor
  · change |(_ - _) / _| ≤ 2
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
    exact hx.le
  · exact hx.trans (by linarith only [hp,quiet_narrow l])

/-! ## Layout rules -/

section

theorem cove_main [GenericTheory] {x} (hx : tick .main x ≤ 200) :
    Cove (.base .main) x := by
  have p := (Fleet.good .main).position
  apply Cove.of_pitch p
  rw [p.orient, ite_eq_left rfl, ← tick_mul]
  linarith only [mul_le_mul_of_nonneg_right hx (quiet_stamp .main).pos.le,
    quiet_narrow .main, (quiet_stamp .main).pos]

theorem cove_disk [GenericTheory] {i x} (hx : -200 ≤ tick (.disk i) x) :
    Cove (.base (.disk i)) x := by
  have p := (Fleet.good (.disk i)).position
  apply Cove.of_pitch p
  rw [p.orient, ite_eq_right (by simp), ← tick_mul]
  linarith only [mul_le_mul_of_nonneg_right hx (quiet_stamp (.disk i)).pos.le,
    quiet_narrow (.disk i), (quiet_stamp (.disk i)).pos]

variable [GenericTheory] [Belt.Geometry]

omit [Fleet] [Forecast] [Ridge] [Loop] [Belt.Geometry] in
theorem small_length {z : KV 2} (h : size z ≤ 1/4) : length2 z ≤ 0.9 := by
  have b (i) := pow_le_pow_left₀ (abs_nonneg _) ((BigZ.abs_apply_le_size z i).trans h) 2
  simp only [sq_abs] at b
  simp only [sq] at b
  unfold length2
  rw [K.sqrt_le_left (by norm_num), dotProduct, Fin.sum_univ_two]
  linarith only [b 0,b 1]

theorem central_shift {l : Lane} {x}
    (hr : |AxK.srad x - 3| ≤ 0.5) (hc : 0 < AxK.cylrad x)
    (h : size ((Belt.base l).find x) ≤ 1/4) :
    200 < (ship l).orient * tick l x := by
  obtain ⟨t,y,e⟩ := (Belt.Geometry.base l).send_find hr hc
  have a := (Fleet.good l).position.center t y (small_length h)
  rw [e] at a
  apply lt_of_mul_lt_mul_right _ (quiet_stamp l).pos.le
  rw [mul_assoc, tick_mul]
  exact (quiet_narrow l).trans_le
    ((le_mul_of_one_le_left (Fleet.good l).regular.wide.pos.le (by norm_num)).trans a)

theorem central_disk {i x}
    (hr : |AxK.srad x - 3| ≤ 0.04) (hz : |x 3| ≤ 0.04)
    (h : size ((Belt.base (.disk i)).find x) ≤ 1/4) :
    200 < tick (.disk i) x := by
  have c := (Belt.Geometry.base (.disk i)).room_of_near (hr.trans (by norm_num)) (hz.trans (by norm_num))
  have v := central_shift c.1 (lt_of_lt_of_le (by norm_num) c.2) h
  rwa [(Fleet.good _).position.orient, ite_eq_right (by simp), one_mul] at v

omit [Belt.Geometry] in
theorem cove_disk_find {i x} (hx : -200 ≤ tick (.disk i) x) (k) :
    |(Belt.base (.disk i)).find x k| ≤ 10 :=
  (BigZ.abs_apply_le_size _ k).trans ((cove_disk hx).size.trans (by norm_num))

variable [Loop.Layout]

omit [Belt.Geometry] in
theorem only_disk {i j x} (hx : -200 ≤ tick (.disk i) x)
    (hx' : -200 ≤ tick (.disk j) x) : i = j := by
  by_contra ne
  exact (Belt.disk_apart (m := .base) (mon_pos _) ne (cove_disk_find hx 0)).not_ge
    (cove_disk_find hx' 0)

omit [Belt.Geometry] in
theorem main_of_satellite {i x} (hi : i ≠ 1) (hx : -200 ≤ tick (.disk i) x) :
    200 < tick .main x := by
  by_contra! bad
  obtain ⟨l,r⟩ := (cove_main bad).corridor rfl
  rcases Belt.satellite_far (m := .base) (mon_pos _) hi (cove_disk_find hx 0) with a|a
  · exact a.not_gt ((K.real_strictMono Loop.padLeft_lt).trans l)
  · exact a.not_gt (r.trans (K.real_strictMono Loop.lt_padRight))

theorem main_of_core {x} (hx : -200 ≤ tick (.disk 1) x) :
    tick .main x < -200 := by
  have z := cove_disk hx
  obtain ⟨r,c⟩ := z.radius (Belt.Geometry.base _)
  have h : size ((Belt.base .main).find x) ≤ 1/4 := BigZ.size_vector_le_iff.mpr fun k =>
    (Belt.core_small (mon_pos _) (cove_disk_find hx k)).le
  have g := central_shift (r.trans (by norm_num)) (by linarith only [(abs_le.mp c).1]) h
  rw [(Fleet.good _).position.orient, ite_eq_left rfl, neg_one_mul] at g
  linarith only [g]

end

/-! ## Actual displacement versus tick -/

variable [Table] [Flask] [Vista] [Ell.Respond] [Ell.Threshold]
  {x : KV 4} {xr : Hy (V 4)}

namespace Fed

variable [Cap] {l : Lane} {r : Hy (Ann ℝ)} (h : Fed l r)
include h

theorem quiet_eq : (Ann.shadow r).quiet = quiet .base l := h.echo.quiet

theorem pitch_read (f : Frame x xr) :
    Reads ((Ann.shadow r).pitch x) (r.pitch xr) :=
  let ⟨t,hx⟩ := f
  (h.echo.link.pitch (Set.mem_univ _) hx).congr
    (h.echo.pitch_raw.plain.mono fun p => p.time t xr)

theorem mark_read (f : Frame x xr) :
    Reads (mark (Ann.shadow r) x) (mark r xr) :=
  ((h.pitch_read f).sub h.echo.link.pdag).div h.echo.link.quiet h.echo.regular.quiet.pos.ne'

theorem tube_pos : Ev (0 < r.a * r.quiet) :=
  Reads.zero.ev_lt (h.echo.link.a.mul h.echo.link.quiet)
    (mul_pos h.echo.regular.a.pos h.echo.regular.quiet.pos)

variable [Forecast.Ready]

theorem pitch_margin (x) : |(Ann.shadow r).pitch x - (ship l).pitch x| <
    quiet .base l / 200 := by
  obtain ⟨_,z⟩ := h.related
  have e := z.compare.pitch x
  rw [lt_div_iff₀ (by norm_num), ← abs_of_pos (show (200:K) > 0 by norm_num),
    ← abs_mul]
  apply abs_lt_stamp (e.mul (.ofNat 200)) (quiet_stamp _)
  cases l <;> simp [gapWt, charge, firstF, Lane.startWt] <;> eprice []

theorem compare (x) : |mark (Ann.shadow r) x - tick l x| < 0.13 := by
  have hp := (quiet_stamp l).pos
  have e := h.echo.regular.pdag
  obtain ⟨_,z⟩ := h.related
  rw [h.quiet_eq, z.p₀] at e
  change |(_ - _) / _ - ((ship l).pitch x - _) / _| < _
  rw [h.quiet_eq, ← sub_div, abs_div, abs_of_pos hp, div_lt_iff₀ hp]
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans_lt ((add_lt_add_of_lt_of_le (h.pitch_margin x) e).trans_le
    (by linarith))

theorem quiet_tick (f : Frame x xr) (hq : Ev (r.Quiet (r.pitch xr))) :
    |tick l x| ≤ 2 := by
  have e := ((h.pitch_read f).sub h.echo.link.p₀).abs.le h.echo.link.quiet
    (hq.mono fun h => le_of_lt h)
  obtain ⟨_,z⟩ := h.related
  rw [h.quiet_eq, z.p₀] at e
  have hp := (quiet_stamp l).pos
  change |((ship l).pitch x - _) / _| ≤ _
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
  have d := h.pitch_margin x
  rw [abs_sub_comm] at d
  exact (abs_sub_le ..).trans ((add_le_add d.le e).trans (by linarith only [hp]))

end Fed

/-! ## Satellites -/

variable [Backdrop] [Full]

theorem clean : Ev Clean := Full.holds.clean

theorem sensor_band {i} (y : K) (hy : |y| ≤ 0.2) :
    |gateK i x| ≤ y ↔ |tick (.disk i) x| ≤ y * 1000 := by
  rw [abs_le, (Full.sensor _ _ _ hy).1, (Full.sensor _ _ _ ((abs_neg _).trans_le hy)).2,
    neg_mul, ← abs_le]

variable [TransferTheory]

theorem Frame.gate_read (h : Frame x xr) (i) : Reads (gateK i x) (gate i xr) := by
  have m : Models (gateK i) (gate i) := (Full.holds.gate i).tame.models_shadowZ
  obtain ⟨t,hx⟩ := h
  exact (m (Set.mem_univ _) hx).congr (clean.mono fun h => (h.gate i).time t xr)

theorem Frame.gate_small (h : Frame x xr) {i} (ht : |tick (.disk i) x| ≤ 2) :
    Ev (|gate i xr| < 0.003) := by
  apply (h.gate_read i).abs.ev_lt (dec 3 3)
  apply lt_of_le_of_lt _ (show (0.002:K) < 0.003 by norm_num)
  exact (sensor_band _ (by norm_num)).mpr (ht.trans (by norm_num))

theorem Frame.active (h : Frame x xr) {i} (ha : Ev (-0.2 ≤ gate i xr)) :
    -200 ≤ tick (.disk i) x := by
  have b := ((dec 2 1).neg.le (h.gate_read i) ha)
  have c := (Full.sensor _ _ (-0.2) (by norm_num)).2.mp b
  exact (le_trans (by norm_num) c)

omit [TransferTheory] in
theorem active_frame {i} (ha : Ev (-0.2 ≤ gate i xr)) : ∃ x, Frame x xr := by
  apply frame_exists
  filter_upwards [clean,ha] with _ h k
  change Ax.srad xr ≤ 6
  linarith only [(abs_le.mp (h.support _ _ k)).2]

theorem Frame.off_upper (h : Frame x xr) (ht : ∀ i, tick (.disk i) x ≤ 10) :
    Ev (Vista.off xr ≤ 0.048) := by
  have e : Ev (∀ i, gate i xr < 0.02) := by
    refine ev_fin (fun i => (h.gate_read i).ev_lt (dec 2 2) ?_)
    apply lt_of_le_of_lt _ (show (0.01:K) < 0.02 by norm_num)
    exact (Full.sensor _ _ _ (by norm_num)).1.mpr ((ht i).trans (by norm_num))
  filter_upwards [clean,e] with _ k he
  obtain ⟨i,_,z⟩ := (k.satellite xr).2
  rw [z]; linarith only [he i]

theorem off_gate [GenericTheory] [Loop.Layout] {i} (hi : i ≠ 1)
    (hx : Ev (|gate i xr| < 0.01)) : Ev (Vista.off xr ∈ Set.Icc (-0.099) 0.048) := by
  have ha : Ev (-0.2 ≤ gate i xr) :=
    hx.mono fun hx => le_trans (by norm_num) (abs_lt.mp hx).1.le
  obtain ⟨x,h⟩ := active_frame ha
  have b := (h.gate_read i).abs.le (dec 1 2) (hx.mono le_of_lt)
  have c := (sensor_band 0.01 (by norm_num)).mp b
  have up := h.off_upper fun j => by
    by_contra! high
    have id := only_disk (h.active ha) ((by norm_num : (-200:K) ≤ 10).trans high.le)
    subst j
    exact high.not_ge ((abs_le.mp c).2.trans (by norm_num))
  filter_upwards [clean,hx,up] with _ k e z
  constructor
  · linarith only [(abs_lt.mp e).1,(k.satellite xr).1 _ hi]
  · exact z

variable [AxK.Theory] [Aperture] [Belt.Geometry]

omit [TransferTheory] in
theorem Frame.ridge (h : Frame x xr) {l} (z : Cove (.base l) x)
    (r : Hy (Ann ℝ)) :
    Ev (|Hall.radius xr - 3| ≤ 0.01 ∧
      |(arena .main dawn r).R xr - 0.005| ≤ 0.00001) := by
  have geo := Belt.Geometry.base l
  have e := z.ridge geo _ (base_climate.hall_s .main r)
  obtain ⟨t,hx⟩ := h
  have b := ((base_climate.R_read .main r hx).sub (dec 5 3)).abs.ev_lt
    (dec 1 5) (e.trans_lt (by norm_num))
  have c := ((AxK.model_srad (Set.mem_univ _) hx).sub (.ofNat 3)).abs.ev_lt
    (dec 1 2) ((z.radius geo).1.trans_lt (by norm_num))
  exact (c.mono le_of_lt).and (b.mono le_of_lt)

/-! ## From satellite to main -/

variable [Cap] [Forecast.Ready]

namespace Fed
variable {r : Hy (Ann ℝ)} (h : Fed .main r)
include h

omit [TransferTheory] [AxK.Theory] [Backdrop] [Full] [Aperture] [Belt.Geometry]
  [Forecast.Ready] in
theorem tube_margin : Ev (d ^ s 640 < r.a * r.quiet) := by
  have z := h.echo
  rw [annWidth_eq] at z
  have e := (pos_low z.regular.a).mul (pos_low z.regular.quiet)
  have g : Reads (mon (s 640)) (d ^ s 640) :=
    (T.mon_reads _).congr (.of_forall (Real.rpow_natCast _ _))
  apply g.ev_lt (z.link.a.mul z.link.quiet)
  have lt : cost .main + cost .main < s 640 := by simp [cost]; eprice []
  exact (le_abs_self _).trans_lt ((((Price.mon _).high lt).abs_lt e).trans_eq
    (abs_of_pos (mul_pos z.regular.a.pos z.regular.quiet.pos)))

variable [GenericTheory] [Loop.Layout]

theorem bumped :
    Ev (∀ y, -0.11 ≤ Vista.off y →
      |Hall.radius y - 3| ≤ 0.01 ∧
      |(arena .main dawn r).R y - 0.005| ≤ 0.00001 ∧
      100 * (r.a * r.quiet) < r.level y) := by
  refine ev_forall.mpr fun yr => ev_imp.mpr fun lo => ?_
  obtain ⟨i,hi,ha⟩ : ∃ i, i ≠ 1 ∧ Ev (-0.2 ≤ gate i yr) := by
    by_contra! bad
    have c : Ev (∀ i, i ≠ 1 → ¬(-0.2 ≤ gate i yr)) :=
      ev_fin fun i => ev_imp.mpr fun hi => ev_not.mpr (bad i (ev_const.mp hi))
    obtain ⟨u,hc,hbad,hlo⟩ := (clean.and (c.and lo)).exists_point
    obtain ⟨i,ne,e⟩ := (hc.satellite yr).2
    apply hbad i ne
    linarith only [e,hlo]
  obtain ⟨y,f⟩ := active_frame ha
  have hy := f.active ha
  have hy' := main_of_satellite hi hy
  have k := f.ridge (cove_disk hy) r
  have lt : (100 : K) < mark (Ann.shadow r) y := by
    linarith only [hy',(abs_lt.mp (h.compare y)).1]
  filter_upwards [k, (Reads.ofNat 100).ev_lt (h.mark_read f) lt, h.tube_pos] with _ hk hw hp
  refine ⟨hk.1,hk.2,?_⟩
  rw [mark_level _ (right_ne_zero_of_mul hp.ne')]
  exact mul_lt_mul_of_pos_right hw hp
end Fed

end

/-! ## Vacuum in changed coordinates -/

section
open EE.Spot Cal
variable {g g' : Cloth ℝ} {Λ : ℝ} {x : V 4}

theorem vac_congr (v : Vac Λ g x) (e : g =ᶠ[𝓝 x] g') : Vac Λ g' x := by
  refine ⟨v.metric.congr e, ?_⟩
  rw [← e.self_of_nhds, ← v.ricci, ricci, ricci, ← e.self_of_nhds,
    ← dm_congr v.metric.nice e, ← ddm_congr v.metric.nice e]

theorem vac_coord (v : Vac Λ g x) : Coord.ricci g x = Λ • g x :=
  (ricci_real v.metric.nice v.metric.det_ne).symm.trans v.ricci

variable [EE.Theory]

private theorem vac_pull {f} (hf : IsChartAt f x) (v : Vac Λ g (f x)) :
    Vac Λ (EE.Spot.pull f g) x := by
  refine ⟨v.metric.pull hf, ?_⟩
  rw [hf.ricci_pull v.metric, EE.Spot.pull, v.ricci, EE.Spot.pull, EE.pull, EE.pull,
    mul_smul_comm, smul_mul_assoc]

theorem vac_time (hg : Ell.SymM g) (t) (v : Vac Λ g (Ax.shiftT t x)) : Vac Λ g x := by
  have n y : niceV (Ax.shiftT t) y :=
    niceV_real.mpr (.of_forall (fun _ => (Ax.contDiff_shiftT t).contDiffAt))
  have e y : Jac (Ax.shiftT t) y = 1 := by rw [Jac_real (n y), Ax.jacmat_shiftT]
  have k := vac_pull ⟨n x, by rw [e,Matrix.det_one]; exact one_ne_zero⟩ v
  apply vac_congr k
  filter_upwards with y
  rw [EE.Spot.pull, EE.pull, EE.Spot.jac, e, (hg.toric y).time t]
  simp

theorem vac_screw [Screw.Theory] {c : Screw ℝ} (ne : c.a ≠ 0)
    (v : Vac Λ g (c.map x)) : Vac Λ (c.pull g) x := by
  have h : IsChartAt c.map x :=
    ⟨Screw.Theory.nice_real _ _, by rw [Screw.Theory.jac_real, Screw.Theory.real.det]; exact ne⟩
  apply vac_congr (vac_pull h v)
  filter_upwards with y
  rw [EE.Spot.pull, EE.Spot.jac, Screw.Theory.jac_real]
  rfl

end

/-! ## The raw blend -/

open scoped Matrix

theorem mask_on {y} (h : |y| ≤ 0.003) : mask y = 1 := by
  apply Real.smoothTransition.one_of_one_le
  nlinarith only [(abs_le.mp h).1,(abs_le.mp h).2]

theorem mask_off {y} (h : 0.006 ≤ |y|) : mask y = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  nlinarith only [h,sq_abs y]

theorem mask_smooth : ContDiff ℝ ∞ mask :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_const.mul contDiff_id).pow 2))

theorem plain_screw [Screw.Theory] {p} (hp : PlainPitch p) (c : Screw ℝ) (x) :
    p (c.map x) = p x := by rw [Screw.Theory.real.move, hp.rot, hp.time]

section
variable [Request] [Design] [Block] [Forecast] [UIdx] [Table] [Flask]
variable {i : DiskID} {x : V 4}

theorem blend_on (g) (hx : |gate i x| ≤ 0.003) :
    blend i g x = (Table.screw i).pullToro g x := by
  rw [blend,mask_on hx,one_smul]
  abel

theorem blend_off (g) (hx : 0.006 ≤ |gate i x|) :
    blend i g x = bed (.disk i) x := by
  rw [blend,mask_off hx,zero_smul,add_zero]

variable [Vista] [Ell.Respond] [Ell.Threshold] [Ell.KRespond] [Ell.SealTheory]
  (h : Clean) {g : Cloth ℝ} (hg : Reservoir i g)
include h hg

local notation "P" => Screw.pull (Table.screw i) g

private theorem source_point (hx : |gate i x| < 0.01) :
    Vac (-3 * m ^ 2) g x ∧ Ax.ToricAt g x ∧ Ax.ReversibleAt g x := by
  obtain ⟨S,H,safe,fine,eq⟩ := hg
  have b := h.support i x ((by norm_num : (-0.2:ℝ) ≤ -0.01).trans (abs_lt.mp hx).1.le)
  have belt : x ∈ Ell.belt :=
    ⟨by linarith only [(abs_le.mp b).1], by linarith only [(abs_le.mp b).2]⟩
  have raw := (Ell.SealTheory.rawOK fine).sol safe
  refine ⟨(eq x hx).2.2.2, ⟨fun t => ?_, fun z => ?_⟩, ?_⟩
  · rw [(eq (Ax.shiftT t x) (by rwa [(h.gate i).time])).1, (eq x hx).1, (raw.toric x belt).time t]
  · rw [(eq (Ax.rot z x) (by rwa [(h.gate i).rot])).1, (eq x hx).1, (raw.toric x belt).axial z]
  · rw [Ax.ReversibleAt, (eq (Ax.rev x) (by rwa [(h.gate i).rev])).1, (eq x hx).1]
    exact raw.rev x belt

private theorem source_toric (hx : |gate i x| < 0.01) (z t) :
    g (Ax.rot z (Ax.shiftT t x)) = Ax.rotM z * g x * (Ax.rotM z)ᵀ := by
  have hx' : |gate i (Ax.shiftT t x)| < 0.01 := by rwa [(h.gate i).time]
  rw [(source_point h hg hx').2.1.axial, (source_point h hg hx).2.1.time]

variable [Screw.Theory]

private theorem formula (x : V 4) :
    blend i g x = bed (.disk i) x + mask (gate i x) • (P x - bed (.disk i) x) := by
  unfold blend
  rcases lt_or_ge |gate i x| 0.01 with a|a
  · rw [Screw.Theory.real.pull_toro _ (source_toric h hg a)]
  · rw [mask_off ((by norm_num : (0.006:ℝ) ≤ 0.01).trans a),zero_smul,zero_smul]

private theorem blend_hot (hx : |gate i x| ≤ 0.003) : blend i g x = P x := by
  rw [formula h hg, mask_on hx, one_smul]
  abel

theorem blend_unwinds (hx : |gate i x| ≤ 0.003) :
    g x = (Table.screw i).unwind.pull (blend i g) x := by
  calc
    _ = (Table.screw i).unwind.pull P x := by
      rw [Screw.Theory.real.unwind_pull (h.screw i).ne']
    _ = _ := by
      have a : |gate i ((Table.screw i).unwind.map x)| ≤ 0.003 := by
        rwa [plain_screw (h.gate i)]
      symm
      rw [Screw.pull, blend_hot h hg a]
      rfl

variable [EE.Theory]

private theorem pull_point (hx : |gate i x| < 0.01) :
    Vac (-3 * m ^ 2) P x ∧ Ax.ToricAt P x ∧ Ax.ReversibleAt P x :=
  have hy : |gate i ((Table.screw i).map x)| < 0.01 := by rwa [plain_screw (h.gate i)]
  let ⟨a,b,c⟩ := source_point h hg hy
  ⟨vac_screw (h.screw i).ne' a,
    ⟨fun _ => Screw.Theory.real.pull_shift _ (source_toric h hg hy _ _),
      fun z => Screw.Theory.real.pull_rot _ (b.axial z)⟩,
    Screw.Theory.real.pull_rev _ c⟩

theorem blend_vac (hx : |gate i x| < 0.003) :
    Vac (-3 * m ^ 2) (blend i g) x := by
  apply vac_congr (pull_point h hg (hx.trans (by norm_num))).1
  filter_upwards [(h.gate i).continuous.abs.continuousAt.eventually_lt_const hx] with y hy
  exact (blend_hot h hg hy.le).symm

private theorem blend_point (x) :
    ContDiffAt ℝ ∞ (blend i g) x ∧ (blend i g x).IsSymm ∧
    Ax.ToricAt (blend i g) x ∧ Ax.ReversibleAt (blend i g) x := by
  have hp := h.gate i
  obtain ⟨a,b⟩ := h.bed (.disk i)
  have m := a.contDiffAt (x := x)
  rcases lt_or_ge |gate i x| 0.01 with hx|hx
  · obtain ⟨v,t,r⟩ := pull_point h hg hx
    refine ⟨?_,?_,⟨fun z => ?_, fun z => ?_⟩,?_⟩
    · rw [funext (formula h hg)]
      exact m.add ((mask_smooth.comp (h.smooth i)).contDiffAt.smul
        (v.metric.real.contDiffAt.sub m))
    · rw [formula h hg]
      exact (b.symm x).add ((v.metric.isSymm.sub (b.symm x)).smul _)
    · rw [formula h hg, formula h hg x, hp.time, (b.toric x).time, t.time]
    · rw [formula h hg, formula h hg x, hp.rot, (b.toric x).axial, t.axial]
      simp only [mul_add,add_mul,mul_smul_comm,smul_mul_assoc,mul_sub,sub_mul]
    · unfold Ax.ReversibleAt at *
      have rb := b.rev x
      unfold Ax.ReversibleAt at rb
      rw [formula h hg, formula h hg x, hp.rev, rb, r]
      simp only [mul_add,add_mul,mul_smul_comm,smul_mul_assoc,mul_sub,sub_mul]
  · have hx' : 0.006 < |gate i x| := lt_of_lt_of_le (by norm_num) hx
    have bx := blend_off g hx'.le
    refine ⟨?_,bx.symm ▸ b.symm x, ⟨fun z => ?_, fun z => ?_⟩,?_⟩
    · apply m.congr_of_eventuallyEq
      filter_upwards [hp.continuous.abs.continuousAt.eventually_const_lt hx'] with y hy
      exact blend_off g hy.le
    · rw [bx, blend_off, (b.toric x).time]
      rw [hp.time]; exact hx'.le
    · rw [bx, blend_off, (b.toric x).axial]
      rw [hp.rot]; exact hx'.le
    · rw [Ax.ReversibleAt, bx, blend_off]
      · exact b.rev x
      · rw [hp.rev]; exact hx'.le

omit hg in
theorem Recipe.basic {l} (r : Recipe l g) :
    ContDiff ℝ ∞ g ∧ Ell.SymM g := by
  cases l with
  | main =>
    rw [show g = bed .main from r]
    exact h.bed _
  | disk i =>
    obtain ⟨g,hg,rfl⟩ := r
    have k := blend_point h hg
    exact ⟨contDiff_iff_contDiffAt.mpr fun x => (k x).1,
      ⟨fun x => (k x).2.1, fun x => (k x).2.2.1, fun x => (k x).2.2.2⟩⟩

end

/-! ## Feeding the machine -/

theorem length_mark {a : Hall ℝ} (hp : 0 < a.tube) {x}
    (h : |a.level x| ≤ 0.3 * a.tube) : |mark a.ann x| ≤ 0.3 := by
  rwa [mark_tube hp, abs_mul, abs_of_pos hp, mul_le_mul_iff_left₀ hp] at h

section
variable [Request] [Design] [Block]

theorem epsilon_small [Ridge] [Loop] [Belt.Geometry] :
    Ev (d ^ εVal ≤ Belt.Geometry.small.choose) := by
  let δ := Belt.Geometry.small.choose
  have hδ : 0 < δ := Belt.Geometry.small.choose_spec.1
  have p : 0 < K.real δ := by simpa using K.real_strictMono hδ
  have l := (ExactPrice.real hδ.ne').low.mon_lt_abs εVal_pos
  exact ((mon_reads εVal).ev_lt (.real δ) (l.trans_eq (abs_of_pos p))).mono le_of_lt

variable [Forecast] [Table] [Flask] [Vista]
  [Ridge] [Loop] [Fleet] [Cap] [Backdrop] [Ell.Respond] [Ell.Threshold] [Full]
  [Ell.KRespond] [Ell.SealTheory] [EE.Theory] [Screw.Theory]

namespace Fed
variable {l : Lane} {r : Hy (Ann ℝ)} (h : Fed l r)
include h

theorem basic : Ev (ContDiff ℝ ∞ r.gCart ∧ Ell.SymM r.gCart) :=
  (clean.and h.meal.recipe).mono fun ⟨a,b⟩ => b.basic a

theorem quiet {x} {xr : Hy (V 4)} (f : Frame x xr) (hx : |tick l x| ≤ 2) :
    Ev (Vac (-3 * m ^ 2) r.gCart xr) := by
  obtain ⟨t,hx'⟩ := f
  filter_upwards [h.basic, h.meal.quiet hx' hx] with _ a b
  exact vac_time a.2 t b

variable [Forecast.Ready]

theorem calm : Ev (∀ x, |Ax.srad x - 3| ≤ 0.38 → r.Quiet (r.pitch x) →
    Vac (-3 * m ^ 2) r.gCart x) := by
  refine ev_forall.mpr fun xr => ev_imp.mpr fun a => ev_imp.mpr fun b => ?_
  obtain ⟨x,f⟩ := frame_exists (xr := xr) (a.mono fun ha =>
    show Ax.srad xr ≤ 6 by linarith only [(abs_le.mp ha).2])
  exact h.quiet f (h.quiet_tick f b)

theorem slim : Ev (∀ x, |Hall.radius x - 3| ≤ 0.37 → |mark r x| ≤ 0.3 →
    Vac (-3 * m ^ 2) r.gCart x) := by
  refine ev_forall.mpr fun xr => ev_imp.mpr fun a => ev_imp.mpr fun b => ?_
  obtain ⟨x,f⟩ := frame_exists (xr := xr) (a.mono fun ha => by linarith only [(abs_le.mp ha).2])
  have c := (h.mark_read f).abs.le (dec 3 1) b
  apply h.quiet f
  rw [abs_le] at *
  rcases abs_lt.mp (h.compare x) with ⟨g,k⟩
  constructor <;> linarith only [c.1,c.2,g,k]

theorem sleeve [Aperture] : Ev (Sleeve (arena l dawn r)) := by
  filter_upwards [clean,h.tube_pos,h.echo.pitch_raw.plain,h.basic,h.slim] with _ a b c e g
  change 0 < (arena l dawn r).tube at b
  refine ⟨b, ?_, ?_, e.1, fun x hx hy => vac_coord (g _ hx (length_mark b hy)), e.2.toric⟩
  · exact continuous_const.mul (c.continuous.sub continuous_const)
  · exact ((((Ax.continuous_srad.sub continuous_const).abs.mul
      continuous_const).sub continuous_const).max a.off.continuous)

end Fed

variable [Forecast.Ready] [Aperture]

section
variable [AxK.Theory] [TransferTheory] [ArcTheory] [Warden.RepairTheory]
  [GenericTheory] [Loop.Layout] [Belt.Geometry]

theorem Fed.pack {l} {r : Hy (Ann ℝ)} (h : Fed l r) :
    Ev (Packed l r) := by
  have n : Ev (l = .main → ∀ x, -0.11 ≤ Vista.off x →
      |Ax.srad x - 3| ≤ 0.01 ∧ |(arena l dawn r).R x - 0.005| ≤ 0.00001 ∧
      2 * d ^ s 640 ≤ r.level x) := by
    refine ev_imp.mpr fun e => ?_
    obtain rfl := ev_const.mp e
    filter_upwards [h.bumped,h.tube_margin,h.tube_pos] with _ b c p x hx
    obtain ⟨a,k,z⟩ := b x hx
    exact ⟨a,k,by linarith only [c,p,z]⟩
  filter_upwards [h.meal.recipe,h.calm,h.six,n] with _ a b c k
  exact ⟨a,b,c,k⟩

theorem fed_test [Play] {l} {b : Hy Bus} (h : Fed l b.ann) : Play.AllOK fresh l b :=
  (epsilon_small.and h.pack).mono fun k _ _ => k

theorem Fed.surf {l} {r : Hy (Ann ℝ)} (h : Fed l r) : Surf dawn .base 1 l r :=
  ⟨h.passage,by rw [one_mul]; exact Belt.Geometry.base l,h.pack⟩

theorem dawnHub [FinalMain] [MainServed] [Early] [Early.Echo] [Early.Inner] : DawnHub :=
  ⟨by
    rw [← one_mul (cost _)]
    exact early_fed.surf.upon (fun _ => early_fed.ticket)⟩

theorem fresh_main [FinalMain] [MainServed] [Early] [Play]
    [Writer.Main] [MainEnv] [Writer.Main.ann.Packed] [Script] :
    fresh.Main :=
  ⟨fed_test main_fed⟩

theorem fresh_disk [FinalDisk] [Rain.River] [DiskServed] [Play]
    [Writer.Disk] [DiskEnv] [Writer.Disk.ann.Packed] [Script] :
    fresh.Disk :=
  ⟨fun i => fed_test (disk_fed i)⟩

end

theorem loopMain [FinalMain] [MainServed] [Early] [Play]
    [Writer.Main] [MainEnv] [Writer.Main.ann.Packed] : LoopMain :=
  ⟨main_fed.sleeve⟩

theorem loopDisk [FinalDisk] [Rain.River] [DiskServed] [Play]
    [Writer.Disk] [DiskEnv] [Writer.Disk.ann.Packed] : LoopDisk :=
  ⟨ev_fin fun i => (disk_fed i).sleeve⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.T.Fill.Env.dawnHub SmoothBranching.ADS.Ext.T.Fill.Env.fresh_main
  SmoothBranching.ADS.Ext.T.Fill.Env.fresh_disk SmoothBranching.ADS.Ext.T.Fill.Env.loopMain
  SmoothBranching.ADS.Ext.T.Fill.Env.loopDisk

end

/-! ## A sector game

For each point in the buffer we'll have **some** shadows over K that
permit verifying all the real requirements at that point, simultaneously.
It's only a proof device; on real coordinates we actually run the vote
with the exact real levels.
-/

section
variable {b : Board} (s : ∀ l, Sleeve (b.hall l))
include s

theorem cover (x) : ∃ l, b.Elected x l := by
  have z l (h : ¬ b.Inside l x) : b.Outside l x :=
    (le_of_not_gt h).trans_lt (mul_lt_mul_of_pos_right (by norm_num) (s l).tube)
  by_cases h : ∃ i, b.Inside (.disk i) x
  · obtain ⟨i,hi⟩ := h
    exact ⟨some (.disk i), hi⟩
  · push Not at h
    have d i := z _ (h i)
    by_cases m : b.Inside .main x
    · exact ⟨some .main, d, m⟩
    · exact ⟨none, d, z _ m⟩

theorem elected_open (l) : IsOpen {x | b.Elected x l} := by
  have i k : IsOpen {x | b.Inside k x} := isOpen_lt continuous_const (s k).level
  have o k : IsOpen {x | b.Outside k x} := isOpen_lt (s k).level continuous_const
  have z : IsOpen {x | ∀ j, b.Outside (.disk j) x} := by
    rw [Set.ofPred_forall]; exact isOpen_iInter_of_finite fun j => o _
  rcases l with _|(_|i')
  · exact z.inter (o .main)
  · exact z.inter (i .main)
  · exact i (.disk i')

end

variable [Request] [Design] [Forecast] [Block] [Ridge] [Loop] [Fleet]

def Band (X : KV 4) (l : Lane) (a : Hall ℝ) (x : V 4) : Prop :=
  (-0.26 * a.tube < a.level x → -1 ≤ tick l X) ∧
  (a.level x < -0.24 * a.tube → tick l X ≤ 0)

variable [Table] [Vista] [Aperture] [Play] [MainEnv] [DiskEnv]

abbrev boardHall [UIdx] := ours.hall

def Bands [UIdx] (X : KV 4) (x : V 4) : Prop :=
  ∀ l, Band X l (boardHall l) x

namespace Bands
variable [UIdx] {X : KV 4} {x : V 4} (g : Bands X x) {i : DiskID}
include g

theorem outer {l} (h : ours.Outside l x) : tick l X ≤ 10 :=
  ((g l).2 h).trans (by norm_num)

theorem inner {l} (h : ours.Inside l x) : -200 ≤ tick l X :=
  le_trans (by norm_num) ((g l).1 h)

theorem between (h : ours.Inside (.disk i) x) (k : ours.Outside (.disk i) x) :
    |tick (.disk i) X| ≤ 2 :=
  abs_le.mpr ⟨le_trans (by norm_num) ((g _).1 h), ((g _).2 k).trans (by norm_num)⟩

theorem forced [GenericTheory] [Loop.Layout] (z : 200 < tick (.disk i) X)
    (l) (h : ours.Elected x l) : l = some (.disk i) := by
  have no : ¬ ours.Outside (.disk i) x :=
    fun k => z.not_ge ((g.outer k).trans (by norm_num))
  rcases l with _|(_|j)
  · exact (no (h.1 i)).elim
  · exact (no (h.1 i)).elim
  · have e := only_disk (g.inner h) (le_trans (by norm_num) z.le)
    subst j; rfl

end Bands

variable [Rain.River]

abbrev floorOK [UIdx] (x : V 4) := (boardHall .main).floor x ≤ 0.048

abbrev nestOK [UIdx] (x : V 4) :=
  let a := boardHall .main
  Vista.off x ∈ Set.Icc (-0.099) 0.048 ∧ 100 * a.tube < a.level x

/-- Exact real consequences under the indicated shadow conditions. -/
structure Triangulate [UIdx] (X : KV 4) (x : V 4) : Prop where
  bands : Bands X x
  edge (l) : Cove (.base l) X → |(boardHall .main).R x - 0.005| < 1e-4
  floor : (∀ i, tick (.disk i) X ≤ 10) → floorOK x
  q : tick .main X ≤ 10 → tick (.disk 1) X ≤ 10 → Vac (-3 * m ^ 2) Table.q x
  joins (i) : |tick (.disk i) X| ≤ 2 →
    tap i x = (Table.screw i).unwind.pull (boardHall (.disk i)).ann.gCart x ∧
    (i ≠ 1 → nestOK x)

theorem patch [GenericTheory] [Loop.Layout] [Belt.Geometry] [UIdx]
    (s : ∀ l, Sleeve (boardHall l))
    (c : ∀ i, 0 < (Table.screw i).a)
    (v : ∀ i x, let a := boardHall (.disk i)
      a.level ((Table.screw i).unwind.map x) = a.level x)
    (q0 : (boardHall .main).ann.gCart = Table.q)
    (t : ∀ x, Buffer x → ∃ X, Triangulate X x) : ours.Covers Rain.River.g := by
  have none_ok {x} (hx : Buffer x) (h : ours.Elected x none) :
      Vac (-3 * m ^ 2) Table.q x :=
    let ⟨_,p⟩ := t x hx
    p.q (p.bands.outer h.2) (p.bands.outer (h.1 1))
  refine ⟨cover s, elected_open s, c, v, ?_, ?_, ?_, q0,
    fun hx h => (none_ok hx h).metric.real,
    fun hx h => vac_coord (none_ok hx h), ?_, ?_⟩
  · intro x i j hx hi hj
    obtain ⟨X,p⟩ := t x hx
    exact only_disk (p.bands.inner hi) (p.bands.inner hj)
  · intro x l hx z h
    obtain ⟨X,p⟩ := t x hx
    rcases l with _|(_|i)
    · have a := cove_main ((p.bands.outer h.2).trans (by norm_num))
      exact (z.not_gt (p.edge _ a)).elim
    · rfl
    · exact (z.not_gt (p.edge (.disk i) (cove_disk (p.bands.inner h)))).elim
  · intro x hx h
    obtain ⟨X,p⟩ := t x hx
    exact p.floor fun i => p.bands.outer (h.1 i)
  · intro x i hx hi h
    obtain ⟨X,p⟩ := t x hx
    have k : i = 1 := by
      by_contra ne
      exact (main_of_satellite ne (p.bands.inner hi)).not_ge
        ((p.bands.outer h.2).trans (by norm_num))
    have e := (p.joins i (p.bands.between hi (h.1 i))).1
    rw [tap, ite_eq_left k] at e
    exact e
  · intro x i hx hi h
    obtain ⟨X,p⟩ := t x hx
    have k : i ≠ 1 := by
      rintro rfl
      exact (main_of_core (p.bands.inner hi)).not_ge (p.bands.inner h.2)
    obtain ⟨e,r⟩ := p.joins i (p.bands.between hi (h.1 i))
    rw [tap, ite_eq_right k] at e
    exact ⟨(r k).1.1,(r k).1.2,(r k).2,e⟩

/-! ## Verification -/

variable [Flask] [Ell.Respond] [Ell.Threshold] [Cap]

structure Stock : Prop where
  fed (l) : Fed l (boardHall l).ann
  disk (i) : Ev ((boardHall (.disk i)).ann.gCart = blend i (tap i) ∧ Reservoir i (tap i))

variable [Forecast.Ready]
namespace Stock

variable (s : Stock) {X : KV 4} {xr : Hy (V 4)}
include s

theorem bands (f : Frame X xr) : Ev (Bands X xr) := by
  refine ev_fin fun l => ?_
  have m := (s.fed l).mark_read f
  have p : Ev (0 < (boardHall l).tube) := (s.fed l).tube_pos
  obtain ⟨a,b⟩ := abs_lt.mp ((s.fed l).compare X)
  unfold Band
  refine Ev.and (ev_imp.mpr fun e => ev_const.mpr ?_) (ev_imp.mpr fun e => ev_const.mpr ?_)
  · have t := (dec 26 2).neg.le m (by
      filter_upwards [p,e] with _ hp he; rw [mark_tube hp] at he
      exact ((mul_lt_mul_iff_left₀ hp).mp he).le)
    linarith only [t,b]
  · have t := m.le (dec 24 2).neg (by
      filter_upwards [p,e] with _ hp he; rw [mark_tube hp] at he
      exact ((mul_lt_mul_iff_left₀ hp).mp he).le)
    linarith only [t,a]

variable [Ell.KRespond] [Ell.SealTheory] [Screw.Theory] [Backdrop] [Full]
  [TransferTheory] [GenericTheory] [Loop.Layout] [Belt.Geometry] [AxK.Theory]

theorem joins (f : Frame X xr) (i) (h : |tick (.disk i) X| ≤ 2) :
    Ev (tap i xr = (Table.screw i).unwind.pull (boardHall (.disk i)).ann.gCart xr ∧
      (i ≠ 1 → nestOK xr)) := by
  have g := f.gate_small h
  refine Ev.and ?_ (ev_imp.mpr fun e => ?_)
  · filter_upwards [s.disk i, clean, g] with _ disk k hx
    rw [disk.1]
    exact blend_unwinds k disk.2 hx.le
  · have a := off_gate (xr := xr) (ev_const.mp e) (g.mono fun hx => hx.trans (by norm_num))
    filter_upwards [a, (s.fed .main).bumped] with _ b c
    exact ⟨b, (c _ (le_trans (by norm_num) b.1)).2.2⟩

theorem position [EE.Theory] : Ev (∀ x, Buffer x → ∃ X, Triangulate X x) := by
  refine ev_forall.mpr fun xr => ev_imp.mpr fun hx => ?_
  obtain ⟨X,f⟩ := frame_exists (xr := xr) (hx.mono fun h => by linarith only [(abs_le.mp h).2])
  have edge : Ev (∀ l, Cove (.base l) X → |(boardHall .main).R xr - 0.005| < 1e-4) :=
    ev_fin fun _ => ev_imp.mpr fun e =>
      (f.ridge (ev_const.mp e) (boardHall .main).ann).mono fun h =>
        h.2.trans_lt (by norm_num)
  have floor : Ev ((∀ i, tick (.disk i) X ≤ 10) → floorOK xr) :=
    ev_imp.mpr fun e =>
      (hx.and (f.off_upper (ev_const.mp e))).mono fun ⟨a,b⟩ => max_le
        (show |Hall.radius xr - 3| * 4 - 1 ≤ 0.048 by unfold Buffer at a; linarith only [a]) b
  have q : Ev (tick .main X ≤ 10 → tick (.disk 1) X ≤ 10 →
      Vac (-3 * m ^ 2) Table.q xr) := by
    refine ev_imp.mpr fun a => ev_imp.mpr fun b => ?_
    have r := (f.radius.sub (.ofNat 3)).abs.le (dec 2601 4) hx
    obtain ⟨t,ht⟩ := f
    have c := Full.region ht (r.trans (by norm_num)) (ev_const.mp a) (ev_const.mp b)
    filter_upwards [c,clean] with _ v k
    exact vac_time (k.bed .main).2 t v
  have j : Ev (∀ i, |tick (.disk i) X| ≤ 2 →
      tap i xr = (Table.screw i).unwind.pull (boardHall (.disk i)).ann.gCart xr ∧
      (i ≠ 1 → nestOK xr)) :=
    ev_fin fun i => ev_imp.mpr fun e => s.joins f i (ev_const.mp e)
  filter_upwards [s.bands f,edge,floor,q,j] with _ a b c v e
  exact ⟨X,a,b,c,v,e⟩

theorem kit [EE.Theory] : Kit := by
  constructor
  · have a : Ev (∀ l, Sleeve (boardHall l)) := ev_fin fun l => by
      cases l with
      | main => exact (s.fed .main).sleeve
      | disk i => exact (s.fed (.disk i)).sleeve
    have p : Ev (∀ l, PlainPitch (boardHall l).ann.pitch) :=
      ev_fin fun l => (s.fed l).echo.pitch_raw.plain
    filter_upwards [s.position,clean,a,p,(s.fed .main).meal.recipe] with _ t k sl pl q
    refine patch sl k.screw ?_ q t
    intro i x
    exact congrArg (boardHall _).ann.x (plain_screw (pl _) _ _)
  · intro X x hx i k hr
    have z := central_disk hr.1 hr.2 k
    refine ev_forall.mpr fun t => (s.bands (Frame.shift hx t)).mono fun g => g.forced z

end Stock

theorem kit [FinalMain] [MainServed] [Early] [Writer.Main] [Writer.Main.ann.Packed]
    [FinalDisk] [DiskServed] [Writer.Disk] [Writer.Disk.ann.Packed]
    [Ell.KRespond] [Ell.SealTheory] [Screw.Theory] [Backdrop] [Full]
    [TransferTheory] [GenericTheory] [Loop.Layout] [Belt.Geometry] [AxK.Theory]
    [EE.Theory] : Kit := by
  refine Stock.kit ⟨?_,disk_tap⟩
  rintro (_|i)
  · exact main_fed
  · exact disk_fed i

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.T.Fill.Env.kit

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill.Env
