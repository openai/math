module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LeadingFrame.Quiet
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Leader
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Atlas.Hours
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PortEnvironment.Layout
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RankOneShear.AlgebraForRankOneShears

/-!
# Payout and chime at Q

Paper III §RQ. Read payout formulas in the regular
performance and fine tests in both performances (regular
and dark). Tests: horizontal comparisons, shear costs,
axiality, column sizes for vertical reads, etc.
-/

open OAI.Analysis.AsymptoticField GaugeSpace
open PlanarIsometry
open SeparatedParameters
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.LeadingFrame

open Analysis.AsymptoticField Set HarmonicTransfer
open scoped FastCol Matrix Matrix.Norms.Elementwise

open Cadence Stamp PortEnvironment ApertureScript NonlinearStack MovingDomain FinalInsertion Leader

namespace Quiet
open Room InsertionBounds

variable [Scale] [p : Params]

/-!
## Static tests on Q

The static K pull-right is trivial here, even through
the taper. We test horizontal moves. The angles tested
include a free shift on `VR.probe` (angle 18, **not**
the probe here); simply discard all changes to slots not
yet played.
-/

def discard (θ η : VR.Ang) : VR.Ang :=
  fun i => if Master.slot i < 2 then η i else θ i

section

wvariable Opened Tuned Concert CastTicket
variable [Isle.Theory]

lemma same {dark ξ} (legal : relay.isle.Legal (flag dark) 2 ξ)
    {t y} (ht : t ∈ world.U) (hy : y ∈ world.W) (θ η) :
    (read (relay.frame ξ) 2 (t, y, discard θ η)).1 = (read (relay.frame ξ) 2 (t, y, η)).1 := by
  have pref := ((Concert.relay dark).ready.tide (Tuned.heading dark)).pref legal
  ext i j
  have b : relay.isle.base = root := CastTicket.base
  have g : (score dark).Early 0 (relay.isle.base.1 i j) := by
    rw [b]
    exact ((Tuned.root_loc dark).1 i j).1
  have e : (score dark).Early 2 ((relay.frame ξ 2).1 i j) :=
    (g.mono (Fin.zero_le _)).add (pref.1 i j).1
  exact Opened.ok.early_iff.mp e (t, y, η) ⟨ht, hy, trivial⟩ _ (fun k hk => ite_eq_left hk)

end

section

wvariable FarApart Location

lemma angles {x y θ η} (change : Change x y θ η) :
    ‖world.da * (discard θ η - θ)‖ < 1 := by
  rw [Location.da, pi_norm_lt_iff zero_lt_one]
  intro i
  simp only [Pi.mul_apply, Pi.sub_apply, discard]
  by_cases early : Master.slot i < 2
  · have hi : i < 17 := (by decide : ∀ j, Master.slot j < 2 → j < 17) i early
    have pos : 0 < width := Real.exp_pos _
    rw [ite_eq_left early, ite_eq_right hi.not_ge, norm_mul, Geo.norm_rod pos]
    have fee := change.angles i ((hi.trans (by decide)).ne)
    rw [VR.Footage.changeRate, ite_eq_right (show i ≠ VR.last from hi.ne)] at fee
    exact (mul_le_mul_of_nonneg_left fee pos.le).trans_lt (by tfast)
  · rw [ite_eq_right early, sub_self, mul_zero, norm_zero]
    exact zero_lt_one

wvariable GridOK Atlas.Publish Atlas.Premium
wvariable Harp Stage Gates Collars Badge

variable {x y θ η t}

lemma match_horizontal (d) (hx : x ∈ world.W) (hy : y ∈ world.W)
    (change : Change x y θ η) (ht : t ∈ world.U) :
    (session d).Match (x, θ) (y, discard θ η) ∧
      (session d).Nearby (x, θ) (y, discard θ η) t := by
  have pos := (Real.exp_pos _).trans_le width_wind
  have zero : ‖y 2 - x 2‖ = 0 := by rw [change.vert, sub_self, norm_zero]
  refine Session.friends _ ht ⟨hx, trivial⟩ ⟨hy, trivial⟩ ?_ (zero.trans_lt zero_lt_one) ?_
  · exact cap (z := (x, θ)) (z' := (y, discard θ η)) (change.width.trans_lt (by tfast))
      (zero.trans_lt (inv_pos.mpr pos)) (angles change) d
  · intro u hu
    exact flag_red.horizontal (screen.subset hu) (region hx) (region hy)
      ⟨(norm_hor_le _).trans (change.width.trans (by tfast)),
        zero.trans_le (inv_pos.mpr (pos.trans_le Era.wind_small)).le⟩

wvariable Opened Tuned Concert CastTicket
variable [StepAPI] [Isle.Theory]

lemma moves {dark ξ} (legal : relay.isle.Legal (flag dark) 2 ξ)
    (album : (session dark).Album ξ) {Ω} (sub : Ω ⊆ world.W) :
    Moves Stage.reed 0 Ω 2 (read (relay.frame ξ)) where
  rel {x y θ η} hx hy change a t ht _ := by
    have here := screen.symm.subset ht
    have st := album.finish
    have m := match_horizontal dark (sub hx) (sub hy) change here
    have g := st.garb m.1.left
    have H (x θ) : Leader.H Stage.reed 0 a t x θ = 1 := by simp [Leader.H, jacobianWithin_const_univ]
    simp [H]
    rw [← same legal here (sub hy) θ η]
    refine (Crate.relative Budget.Q.tilt.le (st.route.one_le _ here)
      ((g.seed st.route le_rfl).shape t here).toBill (g.det _ here)
      (Budget.Q.nonneg _) (st.fine m.1 here m.2).frame (Budget.Q.precision _)).trans ?_
    change Budget.Q.δ .done * (Budget.Q.b ^ 2 * (Budget.Q.c .done) ^ 2) ≤ _
    tfast

end

/-!
## Q shear charge through a slit

At a site the relative leader has strain the sum of increments.
We pay the second (weak probe) directly. The first (clock) must be
charged in two currencies.

* The beat fee with depth decay. This suffices for shear
  on a slit if the test uses an exceptionally small width.
* On wider slits (§RY), the scaled clock-paid sector at any chosen
  center, using drift of the **increment** elsewhere on the slit.
  For this, crucially, the drift estimate only needs a gap
  test with the pre-clock fee.

The scaled clock-paid sector uses a licensed width. Both
the original and the new strain have been paid there;
the pre-clock sector matrix is zero so we can use the
post-clock sector matrix as the shear.
-/

section

wvariable FinalInsertion.Room BufferedCylinder.Day
  BufferedCylinder.Hall Encore Act WindingPlacement.Interlude

abbrev dust := (price 630)⁻¹

open Budget

variable [FarApart] {x y : Path} {shot : Shot} {n t}

lemma single (ok : stream.OK) {q} (pass : stream.Pass q x y shot n) (ht : t ∈ stream.D) :
    ‖A (y t) - A (x t)‖ ≤
    max (Q.c (before q)^1000 * Q.amp q) (Q.e * Q.b^5000) / stream.R t := by
  refine le_trans ?_ (div_le_div_of_nonneg_right (max_le_max (mul_le_mul_of_nonneg_left
    pass.strength (pow_nonneg (Q.nonneg _) _)) le_rfl) (zero_le_one.trans (ok.one_le t ht)))
  simpa using (pass.kick.day _ ht _ (ok.zero _ ht)).1.bound MovingDomain.zero_mem_slit

lemma clock_fee (ok : stream.OK) (pass : stream.Pass .clock x y shot n) (ht : t ∈ stream.D) :
    ‖A (y t) - A (x t)‖ ≤ strainFee t :=
  (single ok pass ht).trans (div_le_div_of_nonneg_right (by tfast)
    (zero_le_one.trans (ok.one_le _ ht)))

lemma probe_fee (ok : stream.OK) (pass : stream.Pass .probe x y shot n) (ht : t ∈ stream.D) :
    ‖A (y t) - A (x t)‖ ≤ dust / stream.R t := by
  refine (single ok pass ht).trans
    (div_le_div_of_nonneg_right ?_ (zero_le_one.trans (ok.one_le _ ht)))
  rw [Budget.amp, mul_zero]
  exact max_le (by tfast) (by tfast)

lemma together {x y z : Path} {shot shot' n n'}
    (ok : stream.OK)
    (clock : stream.Pass .clock x y shot n)
    (probe : stream.Pass .probe y z shot' n')
    (ht : t ∈ stream.D) :
    ‖A (z t) - A (x t)‖ ≤ strainFee t :=
  um_trans ((probe_fee ok probe ht).trans
    (div_le_div_of_nonneg_right (by tfast) (zero_le_one.trans (ok.one_le _ ht))))
    (clock_fee ok clock ht)

lemma varies {u}
    (pass : stream.Pass .clock x y shot n)
    (ht : t ∈ stream.D) (hu : u ∈ stream.D) (close : ‖u-t‖ ≤ speeds (-1)) :
    ‖(A (y u) - A (x u)) - (A (y t) - A (x t))‖ ≤ speeds 1 := by
  have gap := (mul_le_mul_of_nonneg_left close (Q.nonneg (before .clock))).trans_lt
    (show _ < 1 by tfast)
  refine (pass.kick.drift t ht u hu gap).trans (max_le ?_ ?_)
  · have a : ‖shot.σ‖ ≤ Q.amp .clock := pass.strength
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (Bound.prod a close)
      (pow_nonneg (Q.nonneg _) _)).trans (by tfast)
  · change Q.e * Q.b ^ 5000 ≤ _
    tfast

lemma center (pass : stream.Pass .clock x y shot n)
    (ht : t ∈ stream.D) {C} (width : C ∈ stream.S.dir t) :
    ∃ M, RankOneShear.Shear M ∧ ‖C • (A (y t) - A (x t)) - M‖ ≤ dust := by
  obtain ⟨_, _, blank, before⟩ := (pass.cast.arcs _ ht _ width).sector
  obtain ⟨M, feather, _, after⟩ := (pass.next.arcs _ ht _ width).sector
  refine ⟨M, feather, ?_⟩
  rw [blank trivial] at before
  rw [smul_sub, sub_right_comm, sub_eq_add_neg _ (C • _)]
  refine le_trans ?_ (show Q.η ≤ dust by tfast)
  exact um_add
    (by simpa [ray] using after.bound MovingDomain.zero_mem_slit)
    (by simpa [ray] using before.bound MovingDomain.zero_mem_slit)

lemma clock_shear (ok : stream.OK) (pass : stream.Pass .clock x y shot n)
    {I C} (h : Leader.Slit I C) :
    ∃ M, RankOneShear.Shear M ∧ ∀ u ∈ I ∩ stream.D,
      ‖C • (A (y u) - A (x u)) - M‖ ≤ dust := by
  rcases h.width with tiny|width
  · refine ⟨_, .zero, fun u hu => ?_⟩
    rw [sub_zero]
    have weak := (clock_fee ok pass hu.2).trans
      (div_le_self (by tfast) (ok.one_le u hu.2))
    exact (norm_smul_le_of_le tiny weak).trans (by tfast)
  by_cases some : (I ∩ stream.D).Nonempty
  · obtain ⟨t, ht, here⟩ := some
    obtain ⟨M, shear, main⟩ := center pass here (width _ ht)
    refine ⟨M, shear, fun u hu => um_trans ?_ main⟩
    rw [← smul_sub]
    exact (norm_smul_le_of_le h.small (varies pass here hu.2 (h.length _ hu.1 _ ht))).trans (by tfast)
  exact ⟨_, .zero, fun _ hu => False.elim (some ⟨_, hu⟩)⟩

lemma shear {z : Path} {probeShot n'}
    (ok : stream.OK)
    (clock : stream.Pass .clock x y shot n)
    (probe : stream.Pass .probe y z probeShot n')
    {I C} (h : Leader.Slit I C) :
    ∃ M, RankOneShear.Shear M ∧ ∀ u ∈ I ∩ stream.D,
      ‖C • (A (z u) - A (x u)) - M‖ ≤ dust := by
  obtain ⟨M, shear, main⟩ := clock_shear ok clock h
  refine ⟨M, shear, fun u hu => um_trans ?_ (main u hu)⟩
  rw [← smul_sub, sub_sub_sub_cancel_right]
  exact um_smul_left (h.small.trans (by tfast))
    ((probe_fee ok probe hu.2).trans (div_le_self (by tfast) (ok.one_le u hu.2)))

end

/-!
## Chime at the Q islands

We test relative leaders through the chamber slots.
Here: axiality and strain accounting. On a station: active
clock and probe wave covectors annihilate the axis (quarter-turn
of the station carrier). This ensures axial spin increments;
axiality at entry is automatic (already quiet).
-/

section
wvariable StationLaw Location

lemma whole {s : Station} : s.U ⊆ world.W :=
  Location.W.symm.subset.trans' Station.red

end

section

wvariable InsertionBounds Harp Collars Badge Stage Gates BufferedCylinder.Day BufferedCylinder.Hall
  Encore Act WindingPlacement.Interlude LaunchLabels.Address Material.Farm

abbrev Roll (b ξ) := (session b).Album ξ

namespace Roll

/-- Leaders in relative rates. -/
abbrev reads (ξ) := read (relay.frame ξ)

variable {b ξ} (r : Roll b ξ)
include r

lemma ok : stream.OK := r.clock.route

variable {z : Venue (Fin 19)} (hz : z ∈ (session b).b.S)
include hz

lemma root_line : EqOn ((session b).path ξ 0 z) (line base.Y z.1) world.U :=
  r.clock.clock_entry rfl _ hz

lemma rel {j : Fin 18} {t} (ht : t ∈ world.U) :
    DifferentialLayer.beta (reads ξ j (t, z)) = DifferentialLayer.beta ((session b).path ξ j z t) :=
  r.clock.spin ⟨ht, hz⟩

section
variable [FarApart] [StepAPI]

lemma visited {j : Fin 18} (hj : j ≤ 2) :
    ∃ a, stream.Garb a ((session b).path ξ j z) := by
  have start : relay.start = 0 := r.clock.order.open_eq
  obtain ⟨a, h⟩ := r.visit (start.trans_le (Fin.zero_le j)) hj
  exact ⟨a, h.garb hz⟩

lemma offset {j : Fin 18} (hj : j ≤ 2) {t} (ht : t ∈ world.U) :
    strain (reads ξ j (t, z)) = A ((session b).path ξ j z t) - A ((session b).path ξ 0 z t) := by
  obtain ⟨_, g⟩ := r.visited hz hj
  have unit : IsUnit (reads ξ j (t, z)).1.det := (g.det _ ht).symm ▸ isUnit_one
  rw [eq_sub_iff_add_eq, r.root_line hz ht]
  let p := reads ξ j (t, z)
  change p.2 * _ + rootStrain (t, z) =
    (p.2 + rootStrain (t, z) * p.1) * p.1⁻¹
  rw [add_mul, mul_assoc, Matrix.mul_nonsing_inv _ unit, mul_one]

end

variable {s : Station} (hs : z.1 ∈ s.U)
include hs

wvariable StationLaw

lemma lane {i} (ear : (session b).ear z (.clock i)) :
    (frameQ i).d = d s.e := by
  have zone : z.1 ∈ landQ i := ((r.clock.here hz).clock ear).1
  rw [StationLaw.unique hs.2 zone.1.2]
  rfl

lemma increment {q} (u : (session b).Uses q) {t} (ht : t ∈ world.U) :
    DifferentialLayer.beta ((session b).exitPath ξ q z t) *ᵥ d s.e =
      DifferentialLayer.beta ((session b).entry ξ q z t) *ᵥ d s.e := by
  have a := r q u
  rw [hat_beta, hat_beta, crossHat_mulVec, crossHat_mulVec, a.turn hz _ ht]
  by_cases on : (session b).Active q z
  swap
  · rw [Shot.g, a.muted ξ u hz on, zero_smul, map_zero, add_zero]
  have up : asymptoticUnitVec 2 ⬝ᵥ d s.e = 0 := by simp [asymptoticUnitVec, d]
  have k : ((session b).shot ξ q z).k ⬝ᵥ d s.e = 0 := by
    obtain ⟨tag, rfl, ear⟩ := a.tag u hz on
    cases tag with
    | one | two => cases u
    | clock =>
      rw [← r.lane hz hs ear]
      exact (a.pitch hz ear (by simp)).d
    | probe =>
      rw [← r.lane hz hs (a.calls hz ear).2]
      exact (a.pitch_probe hz ear).d
  rw [map_add, LinearMap.add_apply, cross_cross_eq_smul_sub_smul, Shot.g,
    smul_dotProduct, up, smul_zero, k, zero_smul, zero_smul, sub_zero, add_zero]

wvariable Location Atlas.Publish Atlas.Premium

lemma clock_axis {t} (ht : t ∈ world.U) :
    DifferentialLayer.beta ((session b).path ξ 1 z t) *ᵥ d s.e = 0 := by
  refine (r.increment hz hs (q := .clock) trivial ht).trans ?_
  change DifferentialLayer.beta ((session b).path ξ 0 z t) *ᵥ d s.e = 0
  rw [r.root_line hz ht, (issuing hz.1).quiet.beta
    (screen.subset ht), crossHat_zero, Matrix.zero_mulVec]

lemma probe_axis {t} (ht : t ∈ world.U) :
    DifferentialLayer.beta ((session b).path ξ 2 z t) *ᵥ d s.e = 0 :=
  (r.increment hz hs (q := .probe) trivial ht).trans (r.clock_axis hz hs ht)

end Roll

/-! ### Payout -/

wvariable Location StationLaw Settled

lemma ticket (r : (session false).Recording) : ReturnsQ := by
  constructor
  · exact r.returns rfl (room_start false) (fun _ _ hx => whole hx.1)
      (line base.Y) (fun _ => rfl)
  intro i x hx θ ear amp
  have c := r.album.clock
  have mem : (x, θ) ∈ (session false).b.S := ⟨whole hx.1, trivial⟩
  have start : FinalInsertion.relay.isle.start = (0 : Slot 16).castSucc := c.order.open_eq
  rw [start]
  exact c.tick mem ear (r.chain mem c.used amp) (c.clock_entry rfl 0 mem)

end

/-!
## Leading tests at Q

*Test* each slot. Slot zero takes the strong option everywhere
including the blank case (the pitch test on the single angle
holds by design). Slot one takes the faint option everywhere.
We have maintained on all nodes a shape guarantee for the
vertical tests in the strong option. This now works uniformly
through the hot epoch (turn = the gate for node B).
-/

open Budget

abbrev safe (F : AsymptoticMatrix3) :=
  (∀ i : Fin 3, i ≠ 2 → ‖F *ᵥ asymptoticUnitVec i‖ ≤ ShearAmplifier.cap 724) ∧
  (ShearAmplifier.cap 724)⁻¹ ≤ ‖F.adjugateᵀ *ᵥ asymptoticUnitVec 2‖ ∧
  ‖F *ᵥ asymptoticUnitVec 2‖ ≤ Real.exp (Expo.κ * 0.9)

wvariable Location GridOK Calendar Routes

lemma present : watch.span ⊆ world.U :=
  Atlas.watch_screen.trans screen.symm.subset

lemma window : WL ⊆ world.U :=
  fun _ ht => present ⟨Atlas.start_turn.trans ht.1, ht.2⟩

wvariable FarApart Depth₁ Depth₂

lemma hot_cost {t} (ht : t ∈ hot) :
    stream.R t ≤ price 701 :=
  (Atlas.dipped_late Atlas.nodeV_le (screen.subset (present ht.1)).1 (le_of_lt ht.2)).2

wvariable InsertionBounds Harp Collars Badge Stage Gates
variable [StepAPI]

namespace Roll

variable {b ξ} (r : Roll b ξ)
include r

variable {x}

lemma clean (hx : x ∈ world.W) (η) {j : Fin 18} (hj : j ≤ 2)
    {t} (ht : t ∈ hot) :
    safe (reads ξ j (t, x, η)).1 := by
  obtain ⟨a, g⟩ := r.visited (z := (x, η)) ⟨hx, trivial⟩ hj
  have here := present ht.1
  obtain ⟨h, v⟩ := g.columns (H := ShearAmplifier.cap 724) (V := Real.exp (Expo.κ * 0.9))
    r.ok here (hot_cost ht) (by tfast) (by tfast)
  refine ⟨?_, ?_, (norm_matrix_le_iff_asymptoticUnitVec.mp v) 2⟩
  · simpa only [div_one] using! h.col
  · rw [cofactor_col]
    simpa only [one_pow, mul_one] using! h.cross

lemma clocked (hx : x ∈ world.W) (θ) :
    (panel (reads ξ) x).Clocked 0 hot θ (fun i => Stage.reed.slope i (x 2)) where
  single := by decide
  pitch i hi := by
    rw [Master.slot_eq_zero.mp hi]
    exact norm_neg _
  columns n mem η _ _ ht :=
    r.clean hx η (by rcases mem with rfl|rfl; decide; decide) ht

wvariable StationLaw

variable {s : Station}

lemma faint (hx : x ∈ s.U) (θ) :
    Faint (panel (reads ξ) x) s.e 1 hot θ := by
  intro η _ t ht
  have ax : ‖d s.e‖ = 1 := by
    change ‖O2.spin (inj2 s.e)‖ = _
    simp [Station.e, StationLaw.norm]
  have fee := Bound.horizontal (r.clean (whole hx) η (j := 2) le_rfl ht).1 (by rfl) ax.le
  have here := present ht.1
  have hz : (x, η) ∈ (session b).b.S := ⟨whole hx, trivial⟩
  have slip : ‖DifferentialLayer.beta (reads ξ 2 (t, x, η)) -
    DifferentialLayer.beta (reads ξ 1 (t, x, η))‖ ≤ Q.e := by
    rw [norm_sub_rev, r.rel hz here, r.rel hz here]
    exact r.probe.faint hz here
  exact (Bound.prod slip fee).trans (by tfast)

wvariable Atlas.Publish Atlas.Premium Marker

lemma test (s : Station) {i : Fin 17} (hi : i.succ ≤ 2) :
    Test Stage.reed Marker.focus s.e s.U i (reads ξ) :=
  have h : i = 0 ∨ i = 1 := (by decide : ∀ i : Fin 17, i.succ ≤ 2 → i = 0 ∨ i = 1) _ hi
  { price x hx θ t ht := by
      have hz : (x, θ) ∈ (session b).b.S := ⟨whole hx, trivial⟩
      have here := screen.symm.subset ht
      rw [r.offset hz hi here]
      rcases h with rfl|rfl
      · exact clock_fee r.ok (r.clock.paid hz) here
      · exact together r.ok (r.clock.paid hz) (r.probe.paid hz) here
    axial x hx θ t ht := by
      have hz : (x, θ) ∈ (session b).b.S := ⟨whole hx, trivial⟩
      rw [r.rel hz (present ht)]
      rcases h with rfl|rfl
      · exact r.clock_axis hz hx (present ht)
      · exact r.probe_axis hz hx (present ht)
    slots _ hx θ := by
      rcases h with rfl|rfl
      · exact .inr (.inl (r.clocked (whole hx) θ))
      · exact .inl (r.faint hx θ) }

wvariable Opened Tuned Concert CastTicket
variable [Isle.Theory]

theorem quartz (legal : relay.isle.Legal (flag b) 2 ξ) : Quartz (relay.frame ξ) := fun s _ =>
  { test _ _ := r.test s
    moves := moves legal r whole
    shear x hx θ I C slit := by
      have hz : (x, θ) ∈ (session b).b.S := ⟨whole hx, trivial⟩
      obtain ⟨M, shape, paid⟩ := shear r.ok (r.clock.paid hz) (r.probe.paid hz) slit
      refine ⟨M, shape, fun t ht => ?_⟩
      rw [r.offset hz le_rfl (window ht.2)]
      exact paid t ⟨ht.1, window ht.2⟩ }

end Roll

end Quiet

end PressureFeedback.LeadingFrame

end

end OAI.MathematicalPhysics.NavierStokes
