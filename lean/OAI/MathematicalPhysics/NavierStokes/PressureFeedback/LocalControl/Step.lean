module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LocalControl.Geometry
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LocalProgram.Office
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Weft
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PressureCalendar.Chart
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Venue
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Cargo.Manifest
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Playbill
import OAI.Analysis.AsymptoticField.SmoothRepresentative.Lift
import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Lens

/-!
# Installing the pressure experiment geometry

The gauge path is the only choice, made independently (as indeed it
must be available when some other rig components are selected).
All other data come from immutable parts of the stage.

## The gauge path through observation

Extend the path to ordinary smooth functions with no global costs; only
the working interval requires alignment with the pressure design. We lift
on the open portion and through a final endpoint neighborhood (as for
the IV pose anchor).
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.AsymptoticField.Tropical
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.Restart
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.LocalControl

open Analysis.AsymptoticField Set
open scoped FastVector

section

open PressureFeedback Filter
open scoped FastCol ExactCash

open LocalProgram LocalProgram.Clock

variable [p : Params] [Scale]

lemma earlier : PressureLaw.hand (-14) < PressureLaw.start :=
  PressureLaw.hand_strictMono (show (-14 : 𝓡) < -8 by norm_num)

lemma strip_sub : PressureLaw.span ⊆ strip :=
  Icc_subset_Icc_left earlier.le

wvariable Late

lemma through :
    ∃ S, OpenRep S ∧ PressureLaw.span ⊆ S ∧ RegularOn parcel S := by
  have hfinish := strip_sub PressureLaw.finish_span
  obtain ⟨r, hr, reg⟩ := Late.reg.widen_right (Late.standard _ hfinish).reg
  exact ⟨_, .Ioo _ _, Icc_subset_Ioo earlier hr, reg⟩

lemma install [FarApart] : ∃ _ : Anchor, Anchor.Valid := by
  obtain ⟨S, op, sub, reg⟩ := through
  obtain ⟨g, sm, smooth⟩ :=
    RegOn.exists_sMRepOn (CEu.ofVc_smooth.regOn.after reg) op
  have points : Ev i, ∀ t ∈ (index i).span,
      ‖g i t‖ ≤ min ((index i).e 1170) ((index i).Rc / 4) ∧
      ‖deriv (g i) t‖ ≤ (index i).P 546 := by
    nonstandard
    intro T h
    obtain ⟨t, ht, rt⟩ := capture_span h
    have o := op.isOpen
    have v := sm.repOn (sub ht) rt
    have d := (sm.cd o.uniqueDiffOn Represents.one).repOn (sub ht) rt
    have small := v.eventually_lt (r := p.S 1170)
      ((Late.standard t (strip_sub ht)).norm.trans_lt
        (Real.one_lt_exp_iff.mpr (by separate)))
    have lip := d.eventually_lt (r := p.B 546) (by
      rw [dirDerivWithin, fderivWithin_of_isOpen o (sub ht), ← dirDerivWithin_univ]
      exact (Late.slope t (strip_sub ht)).trans_lt (Real.exp_lt_exp.mpr (by separate)))
    refine ⟨?_, lip.mono fun _ hx => hx.le⟩
    filter_upwards [small, eventually_funded] with i hs _
    exact le_min hs.le (hs.le.trans (by bank []))
  let this : Anchor := ⟨g⟩
  refine ⟨this, smooth, fun r h => sm.repOn (sub h) r, reg.mono sub, ?_, ?_⟩
  · refine ⟨Ports.horizon / PressureLaw.cost 540, div_pos (Slot.norm_beat_pos _) (Real.exp_pos _),
      fun t ht => (Late.standard t (strip_sub ht)).mono_set ?_⟩
    intro v hv
    exact (mem_closedBall_zero_iff.mp hv).trans
      (div_le_div_of_nonneg_right (le_max_right ..) (Real.exp_pos _).le)
  · filter_upwards [points] with i h
    refine ⟨fun t ht => (h t ht).1, fun s hs t ht => ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    exact (convex_Icc ..).norm_image_sub_le_of_norm_deriv_le
      (fun v _ => (smooth i).differentiable (by simp) v)
      (fun v hv => (h v hv).2) ht hs

end

public theorem choose_anchor :
    WStep (HarmonicTransfer.FarApart LocalProgram.Late) (Anchor : Anchor.Valid) := by
  filter_upwards
  intros
  exact install

/-!
## Physical clearance for the pressure chamber

The camera's working image stays high in the main stamp (`Portico`);
on pocket times the Q-ball in the child stamp therefore excludes this
image. Remaining costs are chamber clock and size comparisons.

-/

section

open PressureFeedback IV PhysicalCascade
open scoped ExactCash

variable [Scale] [p : Params] [FarApart]

namespace Layout

variable (i : ℕ) [Funded i]

omit [Funded i] in
lemma pole_lip (s t : ℝ) :
    dist ((index i).pole s) ((index i).pole t) ≤ (index i).P 546 * dist s t := by
  let a := scalePower (Ex.N + Ex.Rc + Ex.Bd) i
  rw [dist_eq_norm, Index.pole, Index.pole, ← sub_smul,
    norm_smul, sub_sub_sub_cancel_left, norm_sub_rev, ← dist_eq_norm]
  change dist s t * ‖a • unitVec 2‖ ≤ _
  rw [norm_smul_of_nonneg (scalePower_pos _ _).le, norm_unitVec, mul_one, mul_comm]
  have h : Ex.N + Ex.Rc + Ex.Bd ≤ p.B 546 := by separate
  exact mul_le_mul_of_nonneg_right (scalePower_mono h i) dist_nonneg

variable [Almanac] [Stamped i]

lemma pole_size {t}
    (ht : t ∈ Icc (1 - ((index i).P 601)⁻¹) (index i).E) :
    ‖(index i).pole t‖ ≤ (index i).Rc / 4 := by
  rcases le_total 1 t with ht' | ht'
  · exact (Eyelet.pole_small ⟨ht', ht.2⟩).trans (by bank)
  have small : dist t 1 ≤ ((index i).P 601)⁻¹ := by
    rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht')]
    linarith [ht.1]
  have h := pole_lip i t 1
  rw [show (index i).pole 1 = 0 by simp [Index.pole], dist_zero_right] at h
  exact h.trans (by bank [small])

variable (R : Rig (index i))

def High : Prop :=
  ∀ t ∈ R.s.I, ∀ y ∈ R.region t, 0.17 ≤ D i t y

omit [FarApart] [Funded i] [Almanac] [Stamped i] in
lemma mem_buffer {t x} (hx : x ∈ R.buffer t) :
    ∃ y ∈ R.region t, dist x y ≤ 2 / (index i).P 286 := by
  obtain ⟨_, hy, h⟩ := hx
  exact ⟨_, ⟨_, hy, rfl⟩, by rwa [dist_eq_norm]⟩

lemma interior (high : High i R) {t x}
    (ht : t ∈ R.s.I) (hw : t ∈ wakes i) (hx : x ∈ R.buffer t) :
    ‖x‖ < R.B.R * R.B.r := by
  obtain ⟨y, hy, h⟩ := mem_buffer i R hx
  have sy := Stamped.d.small hw (le_trans (by norm_num) (high t ht y hy))
  apply lt_of_le_of_lt (norm_le_norm_sub_add x y)
  rw [← dist_eq_norm]
  bank [h, sy]

lemma narrow (high : High i R) {t y}
    (ht : t ∈ R.s.I) (hw : t ∈ wakes i)
    (he : t ≤ 0.30 + 0.2 * ((index i).e 210)⁻¹) (hy : y ∈ R.region t) :
    ‖y‖ ≤ scalePower (p.S 1200) i * scalePower (Ex.Rc / 2) i / 2 := by
  have pos : 0 < D i t y := lt_of_lt_of_le (by norm_num) (high t ht y hy)
  have h : 0.2 * ((index i).e 210)⁻¹ ≤ (cash 210 i)⁻¹ :=
    mul_le_of_le_one_left (by bank) (by norm_num)
  rw [Stamped.rounds hw (he.trans (add_le_add le_rfl h))] at pos
  have radius : ‖y‖ ≤ 2 * dRad i := by
    apply (div_le_iff₀ (by bank : 0 < dRad i)).mp
    by_contra! fail
    exact pos.ne' (max_eq_left (min_le_of_right_le (sub_nonpos.mpr fail.le)))
  exact radius.trans (by bank)

lemma exterior (high : High i R) {t x}
    (ht : t ∈ R.s.I) (hp : t ∈ pockets i) (hx : x ∈ R.buffer t) :
    16 * R.B.aperture < dist x ((index i).pole t) := by
  by_contra! small
  obtain ⟨y, hy, h⟩ := mem_buffer i R hx
  have close : dist y ((index i).pole t) ≤ 10 * (acr 1177 i / ratio i) := by
    refine (dist_triangle y x _).trans ?_
    rw [dist_comm y x]
    bank [h, small]
  exact (Stamped.separate hp (le_trans (by norm_num) (high t ht y hy))).not_ge
    (le_trans (by norm_num) (Eyelet.starry hp close))

open scoped ContDiff

lemma build
    (he : 0.13 ≤ R.s.a) (ha : R.s.a ≤ (index i).start) (hb : R.s.b = (index i).E)
    (hL : R.s.L = (index i).e 218) (hp : R.s.I = R.f.period)
    (smooth : ContDiff ℝ ∞ R.anchor) (cost : GaugeCost (index i) R.anchor)
    (high : High i R) : R.Layout := by
  have wakes {t} (ht : t ∈ R.s.I) : t ∈ wakes i := ⟨he.trans ht.1, ht.2.trans hb.le⟩
  have enter {t} (ht : t ∈ R.B.obs) : t ∈ R.s.I :=
    ⟨ha.trans (Rig.obs_span ht).1, ht.2.trans hb.ge⟩
  have cont : Continuous (index i).pole := by
    unfold Index.pole
    fun_prop
  have size : R.B.Size (index i).old := {
    n_ge := (index i).two_n
    early := ha.trans_lt (index i).start_lt
    visc := by
      change 0 < (index i).bank.V⁻¹ ^ 2
      bank
    radius := (index i).Rc_pos
    box := by
      change R.s.L ∈ _
      rw [hL]
      exact ⟨by bank, by bank⟩
    o_cont := cont.continuousOn
    o_size := fun t ht => pole_size i ⟨(sub_le_self _ (by bank)).trans ht.1, ht.2⟩
    p_cont := smooth.continuous.continuousOn
    p_size := fun t ht => cost.anchor_size t (Rig.obs_span ht)
    aperture := ⟨by bank, by bank⟩
  }
  refine {
    size := size
    span := ⟨ha, (index i).start_lt, hb, (index i).one_lt_E⟩
    length := hL
    early := he
    period := hp
    anchor := smooth
    toGaugeCost := cost
    pole_size := fun _ ht => pole_size i ht
    pole_lip := pole_lip i
    scaled_lip := ?_
    interior := fun _ ht _ => interior i R high ht (wakes ht)
    narrow := fun _ ht he _ => narrow i R high ht (wakes ht) he
    exterior := fun _ ht _ => exterior i R high (enter ht) ht
  }
  intro s t
  rw [dist_eq_norm, ← smul_sub, norm_smul_of_nonneg (by bank []), ← dist_eq_norm]
  bank [pole_lip i s t]

end Layout

open ChamberPackets LayerGeneration
wvariable Cage.Portico Classic Anchor.Valid Vent Opening
wvariable Cache Premiere Width FourierSynthesis.Machine
  ReturnCalibration.Coupon ReturnCalibration.Coins AmbientField.TrajectoryColumnBounds

lemma install_layout (clock : Ev i,
    0.13 ≤ (rig i).s.a ∧ (rig i).s.a ≤ (index i).start ∧ (rig i).s.I = (rig i).f.period)
    (length : Ev i, (Premiere.program i).L = (index i).e 218) :
    Ev i, (rig i).Layout := by
  filter_upwards [clock, length, eventually_funded, Classic.good, Anchor.Valid.bound,
    Cage.Portico.good] with i h hL _ _ cost seat
  refine Layout.build i (rig i) h.1 h.2.1 rfl hL h.2.2 (Anchor.Valid.smooth i) cost ?_
  rintro t ht _ ⟨x, hx, rfl⟩
  exact seat.work (h.2.2 ▸ ht) hx

end

/-! ## Finish: scene and clocks -/

open ChamberPackets IV LayerGeneration
open scoped FastCol

open VX.Theater (scene)
open Tests (Cuts ti)
open LaunchDepth (Screening)

section Scene
wvariable PressureCalendar.Dates Cuts.OK

lemma early : (0.13 : 𝓡) < scene.enter := by
  rw [PressureCalendar.Dates.enter]
  have h := Cuts.OK.g.trans Tests.tg_lt_ti.le
  have e := (Hyper.moderate_ofScientific ..).col_le Tests.moderate_ti h
  rw [Hyper.col_ofScientific] at e
  exact lt_of_lt_of_le (by norm_num) e

wvariable PressureCalendar.Caution Cargo.Houselit

lemma clear_active (hs : scene.g.stop = PressureLaw.finish) {t}
    (ht : t ∈ scene.showtime.span) {x} (hx : x ∈ scene.active) (θ) :
    let y := scene.actual.Y (t, x, θ)
    ‖y‖ ≤ 1 ∧ AmbientField.TrajectoryColumnBounds.clearance t y := by
  dsimp only
  rcases le_total t scene.pivot with h | h
  · refine ⟨PressureCalendar.Caution.true_place t ⟨ht.1, h⟩ x hx θ, fun k => ?_⟩
    exact False.elim
      ((PressureCalendar.pivot_start.trans PressureCalendar.start_one).not_ge (k.trans h))
  have H := Cargo.Houselit.house
  rw [H.agree t ⟨H.meet.le.trans h, ht.2⟩ x hx θ]
  obtain ⟨b, good⟩ := PressureCalendar.Caution.virtual
  have hsea : t ∈ scene.g.sea b :=
    ⟨t, ⟨PressureCalendar.Dates.start.trans h, ht.2⟩, by simp [Real.exp_pos]⟩
  obtain ⟨n, gap⟩ := good t hsea x (H.inner hx) θ
  refine ⟨n, fun k => lt_of_lt_of_le ?_ (gap ⟨k, ht.2.trans hs.le⟩)⟩
  exact div_lt_self (norm_pos_iff.mpr Slot.rStar_pos.ne')
    (Real.one_lt_exp_iff.mpr (Params.S_pos _ _))

end Scene

public theorem seating :
    WStep (PressureCalendar.Caution Cargo.Houselit PressureCalendar.Dates Cuts.OK Scenery.Stalls
      Scenery.Timed ReelClock.Fixed Premiere.OK
        Screening.Admitted Venue.Ap
      HarmonicTransfer.FarApart Cage.Portico PhysicalCascade.Classic Anchor.Valid Vent Opening
      Width FourierSynthesis.Machine ReturnCalibration.Coins AmbientField.TrajectoryColumnBounds) (: Geometry) := by
  filter_upwards with p
  intros
  have L : Ev i, (Premiere.program i).L = (index i).e 218 := by
    filter_upwards [Premiere.OK.relates, Venue.Ap.length] with i e h
    rw [e.L, Needle.L, Screening.Admitted.booth]
    exact h
  have ha (i) : (rig i).s.a = (Scenery.f i).a := by
    rw [Scenery.Timed.a, ReelClock.Fixed.entrance]
    rfl
  have hb (i) : (Scenery.f i).b = (index i).E := by
    rw [Scenery.Timed.b, ReelClock.Fixed.finish]
    rfl
  have a := Scenery.Stalls.seats.a
  have b := Scenery.Stalls.seats.b
  have hs : scene.g.stop = PressureLaw.finish := (b.congr (holds_of_all hb)).eq represents_E
  refine {
    layout := install_layout ?_ L
    active := fun ht _ hx => clear_active hs ht hx
    air := Icc_subset_Icc (le_trans (by norm_num [Guard.dStart]) early.le) hs.le
    within := ?_
  }
  · have H := Cargo.Houselit.house
    have de := H.enter.trans_lt (H.meet.trans PressureCalendar.pivot_start)
    filter_upwards [(Represents.ofScientific ..).lt a early, a.lt represents_start de]
      with i l r
    rw [ha]
    refine ⟨l.le, r.le, ?_⟩
    change Icc (rig i).s.a (index i).E = Icc (Scenery.f i).a (Scenery.f i).b
    rw [ha, hb]
  · rintro T t ⟨r, h⟩
    exact ⟨a.le r (h.mono fun _ m => m.1), r.le b (h.mono fun _ m => m.2)⟩

end PressureFeedback.LocalControl

end

end OAI.MathematicalPhysics.NavierStokes
