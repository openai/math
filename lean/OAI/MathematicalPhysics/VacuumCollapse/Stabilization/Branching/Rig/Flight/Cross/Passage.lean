module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.RigMFlightEnvelope
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Flight.Cross.Tails
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Intro
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GeometrySectorDilation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJac
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Lite
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Shift
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Flight.Cross

/-!
# Passage through the central chamber

Part of the flight envelope proof.

* On fake metric, short-passage bounds uniform on the whole farm.
* Building heat packages for strong moves of sites on either metric.
* Chronology when a pair of emission points coalesces.
-/

noncomputable section

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Flight

open Cal Branching.Cyl SmoothBranching.Cyl SmoothBranching.Geometry SmoothBranching.Geometry.Sector SmoothBranching.Bichar Set Filter Real
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances

@[expose] public section
open SmoothBranching.Extensions

section
variable {g : Fabric} {s u v r : ℝ} {e : Phase} {x y z : V 4} {p : V 3}

lemma bay_shell : bay ⊆ shell 0 R :=
  fun _ hx => ⟨rad_nonneg _, (le_of_lt hx).trans (by norm_num [R])⟩

/-- Events in the bay, in physical coordinates. -/
def core : Set (V 4) := ofI '' bay

lemma mem_core : x ∈ core ↔ x ∈ domI ∧ toI x ∈ bay := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨ofI_mem _, (toI_ofI z).symm ▸ hz⟩
  · rintro ⟨hx, h⟩
    exact ⟨_, h, ofI_toI hx⟩

lemma core_X : core ⊆ X :=
  fun _ hx => domI_subset_X (mem_core.mp hx).1

lemma tube_core (hr : r < 0.001) : Sector.tube r ⊆ core :=
  fun _ hx => mem_core.mpr ⟨hx.1, hx.2.trans_lt (hr.trans (by norm_num))⟩

lemma core_open : IsOpen core := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  obtain ⟨hx, h⟩ := mem_core.mp hx
  filter_upwards [isOpen_domI.mem_nhds hx,
    (continuous_rad.continuousAt.comp (contDiffAt_toI hx).continuousAt.sp).eventually
      (eventually_lt_nhds h)] with y hy hy'
  exact mem_core.mpr ⟨hy, hy'⟩

lemma inPhase_eq (s : ℝ) (e : Phase) :
    inPhase s e = resize (-s) e := by simp [inPhase, resize]

lemma tx_resize (h : tx s e.1 ∈ bay) :
    ofI (tx s e.1) = tx (qTime s) (resize s e).1 := by
  rw [inside_place (bay_in h), tx_zero, sp_tx]
  rfl

lemma core_time (hx : x ∈ core) : qTime (toI x 0) = x 0 := by
  obtain ⟨z, hz, rfl⟩ := hx
  rw [toI_ofI, inside_place (bay_in hz), tx_zero]

lemma resize_phase (g : Fabric) (x : V 4) (p : V 3) (s : ℝ) :
    resize s (phase false g x p s) = ray (met g) (x 0) (sp x, p) (qTime s) := by
  rw [phase_false, enter, inPhase_eq, resize_cancel_neg]
  rfl

namespace Entry

variable {h : Sheet} (he : Entry false g h x p s)
include he

variable [ChangeAPI]

lemma past_core (hu : u ≤ s) :
    Through (met g) core (qTime s)
      (ray (met g) (x 0) (sp x, p) (qTime s)) (qTime u) := by
  rw [← resize_phase]
  exact (through_resize he.live bay_in).mpr (he.past_i hu)

end Entry

lemma phase_now (hx : x ∈ core) :
    phase false g x p (toI x 0) =
      (sp (toI x), exp (-(toI x 0)) • p) := by
  obtain ⟨z, hz, rfl⟩ := hx
  rw [toI_ofI, phase_false, enter, inside_place (bay_in hz), tx_zero, sp_tx]
  rw [show slice = qTime from rfl, ray_self]
  rw [inPhase, smul_smul, ← exp_add, add_neg_cancel, exp_zero, one_smul]

lemma time_past (hx : x ∈ core) (hu : u ≤ x 0) :
    ∃ t ≤ toI x 0, u = qTime t := by
  rw [← core_time hx] at hu
  have h := qTime_neg_log (hu.trans_lt (qTime_neg _))
  exact ⟨_, qTime_strictMono.le_iff_le.mp (h.le.trans hu), h.symm⟩

variable {φ : Farm} {S : Shell} {t : ℝ}

lemma unit_eq {q : V 3} (hp : rad p * rad x = 1)
    (hq : rad q * rad x = 1) (h : dir p = dir q) : p = q := by
  rw [← rad_smul_dir p, h, mul_right_cancel₀ (right_ne_zero_of_mul_eq_one hp) (hp.trans hq.symm),
    rad_smul_dir]

section Fake

variable [SiteCore] [HeaderFace] (H : Header φ r S)
include H

lemma rail (hx : x ∈ Sector.tube φ.rho) :
    S.sheet.Rail S.fi R (sp (toI x)) :=
  H.front.sectors.rail _ hx.2

variable [HeaderWorld] [Sheet.BasinAPI]

lemma fake_entry (hx : x ∈ core) (hp : p ≠ 0) :
    Entry false S.f S.sheet x p (toI x 0) where
  base := H.base_f
  live := H.live_f
  side := H.live_f
  leg := by
    rw [slice_false, core_time hx]
    refine through_refl ⟨?_, hp⟩ ?_
    · simpa using H.live_f x (core_X hx)
    · simpa using core_X hx
  small := by rw [phase_now hx]; exact (mem_core.mp hx).2
  approaches := by
    rw [phase_now hx]
    apply H.arena_f.approaches _ (bay_shell (mem_core.mp hx).2).2
    exact smul_ne_zero (exp_pos _).ne' hp

variable [ChangeAPI]

lemma core_past (hx : x ∈ core) (hp : p ≠ 0) (ht : t ≤ x 0) :
    Through (met S.f) core (x 0) (sp x, p) t := by
  obtain ⟨t, ht', rfl⟩ := time_past hx ht
  simpa only [core_time hx, ray_self] using (fake_entry H hx hp).past_core ht'

lemma incidence {d : ℝ} (hx : x ∈ core) (hy : y ∈ core)
    (ht : Lives (met S.f) (x 0) (sp x, p) (y 0))
    (he : pos (met S.f) x p (y 0) = y)
    (hd : 0 ≤ d * (y 0 - x 0)) :
    Incidence S.fi R d (toI x) (dir p) (toI y) := by
  have hc : Through (met S.f) core (x 0) (sp x, p) (y 0) := by
    rcases le_total (y 0) (x 0) with h|h
    · exact core_past H hx ht.start.2 h
    · have hy' : sp y = (ray (met S.f) (x 0) (sp x, p) (y 0)).1 := by
        simpa only [pos, sp_tx] using (congrArg sp he).symm
      have hr := core_past H hy ht.finish.2 h
      rw [hy', Prod.mk.eta] at hr
      simpa only [ht.back] using hr.rev
  let e := phase false S.f x p (toI x 0)
  have hen : (sp (toI x), dir p) = normed e := by
    dsimp only [e]
    rw [phase_now hx]
    exact Prod.ext rfl (dir_smul (exp_pos _) _).symm
  have hei : resize (toI x 0) e = (sp x, p) := by
    rw [resize_phase, core_time hx, ray_self]
  have hi : Through (gi S.f) bay (toI x 0) e (toI y 0) := by
    apply (through_resize H.live_f bay_in).mp
    rwa [hei, core_time hx, core_time hy]
  refine ⟨rad_dir ht.start.2, ?_, ?_, ?_⟩
  · simpa only [mul_nonneg_iff, sub_nonneg, sub_nonpos,
      ← core_time hx, ← core_time hy, qTime_strictMono.le_iff_le] using hd
  · rw [hen, through_normed]
    exact hi.mono bay_shell
  · rw [hen, ← pRay_fst, pRay_normed, pRay_fst]
    have hy' := tx_resize hi.finish
    rw [← ray_resize H.live_f bay_in hi, hei, core_time hx, core_time hy, ← pos, he] at hy'
    simpa only [toI_ofI, sp_tx] using congrArg (fun z => sp (toI z)) hy'

end Fake

/-! ## Through the narrow tube -/

lemma cavity_tube (hr : r < 0.001) : cavity r ⊆ Sector.tube r := by
  rintro x ⟨hx, hh⟩
  let s := -log (-x 0)
  rw [abs_of_neg hx] at hh
  have hh' : rad (exp s • sp x) < r := by
    rw [rad_smul, abs_of_pos (exp_pos _)]
    dsimp only [s]
    rwa [exp_neg, exp_log (neg_pos.mpr hx), inv_mul_lt_iff₀ (neg_pos.mpr hx), mul_comm]
  let z := tx s (exp s • sp x)
  have hz : z ∈ bay :=
    show rad (sp _) < _ by simpa [z] using hh'.trans (hr.trans (by norm_num : (0.001 : ℝ) < 0.114))
  have he : ofI z = x := by
    rw [inside_place (bay_in hz)]
    dsimp only [z, s]
    rw [tx_zero, sp_tx, smul_smul, ← exp_add, neg_add_cancel, exp_zero, one_smul,
      qTime_neg_log hx, tx_sp]
  rw [← he]
  exact ⟨ofI_mem _, by simpa [z] using hh'.le⟩

lemma coord {n : ℕ} (x : V n) (i : Fin n) : |x i| ≤ rad x :=
  (norm_le_pi_norm x i).trans (norm_le_rad x)

section
variable [SiteCore]

lemma central [HeaderFace] {a : Half} (hf : φ.Valid) (hx : x ∈ cavity φ.rho)
    (hp : rad p * rad x = 1) (hd : a = .future → |dir p 2| ≤ 0.9) :
    TubeStart φ a x p where
  tube := cavity_tube hf.rho_lt hx
  unit := hp
  sector ha := by
    obtain ⟨hl, hu⟩ := abs_le.mp (hd ha)
    refine le_of_lt (hf.sector.safe _ (cavity_tube hf.rho_lt hx).2 _ ?_ ?_ ?_)
    · rw [rad_neg, rad_dir]
      exact rad_pos_iff.mp ((rad_nonneg _).lt_of_ne (left_ne_zero_of_mul_eq_one hp).symm)
    · refine le_trans ?_ (coord _ 2)
      rw [Pi.sub_apply, Pi.neg_apply, Sector.axis, Pi.single_eq_same]
      exact le_trans (by linarith only [hl]) (neg_le_abs _)
    · refine le_trans ?_ (coord _ 2)
      rw [Pi.add_apply, Pi.neg_apply, Sector.axis, Pi.single_eq_same]
      exact le_trans (by linarith only [hu]) (le_abs_self _)

section Passage

variable [HeaderFace] [Lor.PathCalc] (H : Header φ r S)
include H

lemma chord (hx : rad (sp x) ≤ φ.rho) (hy : rad (sp y) ≤ φ.rho)
    (h : rad (sp y) + rad (sp x) < (y 0 - x 0) * φ.rho) :
    (Lor.ofSlice S.fi).Chron (shell 0 R) x y := by
  have seg {z} (hz : z ∈ segment ℝ x y) : rad (sp z) ≤ φ.rho := by
    obtain ⟨a, b, ha, hb, he, rfl⟩ := hz
    rw [sp_add, sp_smul, sp_smul]
    refine (rad_add_le ..).trans ?_
    rw [rad_smul, rad_smul, abs_of_nonneg ha, abs_of_nonneg hb]
    exact (add_le_add (mul_le_mul_of_nonneg_left hx ha)
      (mul_le_mul_of_nonneg_left hy hb)).trans_eq (by rw [← add_mul, he, one_mul])
  have hh {z} (hz : z ∈ segment ℝ x y) : z ∈ shell 0 R :=
    ⟨rad_nonneg _, (seg hz).trans (H.farm.rho_lt.le.trans (by norm_num [R]))⟩
  refine .of_segment (@hh) fun z hz => ?_
  have hg := (H.front.setting_f.setup.regular _ (hh hz)).sliced.good
  have hv : rad (sp (y-x)) < (y 0 - x 0) * φ.rho := by
    rw [sp_sub]; exact (rad_sub_le ..).trans_lt h
  have hp : 0 < y 0 - x 0 :=
    pos_of_mul_pos_left ((rad_nonneg _).trans_lt hv) H.farm.rho_pos.le
  have he : y - x = (y 0 - x 0) • tx 1 ((y 0 - x 0)⁻¹ • sp (y-x)) := by
    rw [← tx_smul, mul_one, smul_inv_smul₀ hp.ne']
    exact (tx_sp (y-x)).symm
  rw [he]
  apply hg.time_smul hp
  refine H.front.wide_f z (seg hz) _ ?_
  rw [rad_smul, abs_of_pos (inv_pos.mpr hp), inv_mul_le_iff₀ hp]
  exact hv.le.trans (mul_le_mul_of_nonneg_left H.farm.velocity hp.le)

variable [HeaderWorld] [Sheet.BasinAPI] [Sheet.ArenaAPI] [ChangeAPI]

lemma brief {δ : ℝ} (hδ : δ ≤ φ.rho)
    (hx : x ∈ cavity δ)
    (ht : Through (met S.f) X (x 0) (sp x, p) (y 0))
    (he : pos (met S.f) x p (y 0) = y)
    (hy : y ∈ cavity δ) :
    |toI y 0 - toI x 0| ≤ 2 * δ / φ.rho := by
  have hx₀ := cavity_tube (hδ.trans_lt H.farm.rho_lt) hx
  have hy₀ := cavity_tube (hδ.trans_lt H.farm.rho_lt) hy
  have hx : x ∈ Sector.tube φ.rho := ⟨hx₀.1, hx₀.2.trans hδ⟩
  have hy : y ∈ Sector.tube φ.rho := ⟨hy₀.1, hy₀.2.trans hδ⟩
  have hx' := tube_core H.farm.rho_lt hx
  have hy' := tube_core H.farm.rho_lt hy
  have hd : ∃ d, (d = (1 : ℝ) ∨ d = -1) ∧ 0 ≤ d * (y 0 - x 0) := by
    rcases le_total (x 0) (y 0) with h | h
    · exact ⟨1, Or.inl rfl, by simpa⟩
    · exact ⟨-1, Or.inr rfl, by simpa⟩
  obtain ⟨d, hd, hd'⟩ := hd
  have hi := incidence H hx' hy' ht.lives he hd'
  have hi' : Incidence S.fi R d (toI y) (dir p) (toI y) :=
    incidence H hy' hy' ((fake_entry H hy' ht.lives.start.2).past le_rfl).lives
      (by simp [pos]) (by simp)
  have xδ : rad (sp (toI x)) ≤ δ := hx₀.2
  have yδ : rad (sp (toI y)) ≤ δ := hy₀.2
  rw [le_div_iff₀ H.farm.rho_pos, ← abs_of_pos H.farm.rho_pos, ← abs_mul, abs_le]
  constructor
  · refine le_of_not_gt fun h =>
      H.arena_f.exclusive (rail H hy) (rail H hx)
        (chord H hy.2 hx.2 ?_) hd hi' hi
    linarith only [xδ, yδ, h]
  · refine le_of_not_gt fun h =>
      H.arena_f.exclusive (rail H hx) (rail H hy)
        (chord H hx.2 hy.2 ?_) hd hi hi'
    linarith only [xδ, yδ, h]

end Passage

lemma uniform_short [HeaderFace] [Lor.PathCalc]
    [HeaderWorld] [Sheet.BasinAPI] [Sheet.ArenaAPI] [ChangeAPI] (φ : Farm)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {r : ℝ} {t : Shell}, Header φ r t → Rig.Short ε δ (met t.f) := by
  by_cases hf : φ.Valid
  swap
  · exact ⟨1, by norm_num, fun h => (hf h.farm).elim⟩
  obtain ⟨b, hb, h⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    ((continuous_exp.tendsto 0).eventually (Metric.eventually_nhds_iff.mpr
      ⟨ε, hε, fun _ h => h.le⟩))
  have hp := hf.rho_pos
  let δ := min φ.rho (b * φ.rho / 2)
  have hd : δ ≤ φ.rho := min_le_left ..
  refine ⟨δ, lt_min hf.rho_pos (by positivity), ?_⟩
  intro r t H x hx p q ht hy
  let y := pos (met t.f) x p q
  have hw : |toI x 0 - toI y 0| ≤ b :=
    (abs_sub_comm ..).trans_le ((brief H hd hx ht rfl hy).trans
      ((div_le_iff₀ hp).mpr ((le_div_iff₀' (by norm_num)).mp (min_le_right ..))))
  have hex : |exp (toI x 0 - toI y 0) - 1| ≤ ε := by
    simpa only [exp_zero, Real.dist_eq] using
      h (x := toI x 0 - toI y 0) (by simpa [Real.dist_eq] using hw)
  have hc : cavity δ ⊆ core :=
    (cavity_tube (hd.trans_lt hf.rho_lt)).trans (tube_core (hd.trans_lt hf.rho_lt))
  have he : q - x 0 = (exp (toI x 0 - toI y 0) - 1) * x 0 := by
    change y 0 - x 0 = _
    rw [← core_time (hc hx), ← core_time (x := y) (hc hy), qTime, qTime, sub_mul, one_mul, mul_neg,
      ← exp_add, show toI x 0 - toI y 0 + -(toI x 0) = -(toI y 0) by abel]
  rw [he, abs_mul]
  exact mul_le_mul hex (coord _ _) (abs_nonneg _) hε.le

end

lemma sails_entry [SiteCore] [HeaderWorld] (H : Header φ r S)
    (h : Sails S r x p) : ∃ s, Entry false S.g S.sheet x p s := by
  obtain ⟨s, -, hl, hs, ha⟩ := h.tail
  refine ⟨s, ⟨H.base, H.live, H.live⟩, ?_, ?_, ?_⟩
  · rw [slice_false]; exact hl.mono stage_subset
  · rw [phase_false]; exact hs
  · rw [phase_false]; exact ha

variable [SiteCore] (H : Header φ r S)
include H

lemma band : r ∈ Icc 0.182 0.203 :=
  ⟨le_trans (by norm_num) H.r_lo, H.r_hi.trans (by norm_num)⟩

lemma bay_before : core ⊆ before r :=
  fun _ hx => tube_before ((show (0.14:ℝ) ≤ 0.193 by norm_num).trans H.r_lo)
    ((show (0.114:ℝ) < 0.193 by norm_num).trans_le H.r_lo)
    ⟨(mem_core.mp hx).1, le_of_lt (show rad _ < _ from (mem_core.mp hx).2)⟩

end

/-! ## The strong convergence input and two charts for transmission

Build a common package of limit data (`Heat`) in either case
(fake, for cavity launches; or actual, for sightings).
Transmission applies at finite flight time in Cartesian coordinates,
and to the past at late times in the inner chamber.
-/

open SmoothBranching.Ultra

section
open scoped SmoothBranching.Ultra.UPar
variable [SiteCore] [HeaderFace] {φ : Farm} {r : ℝ} {s : Shell} (H : Header φ r s)
include H

lemma margin : 8 * s.κ ≤ rate φ.θ.S := by
  have hk := (abs_lt.mp H.front.planned).1
  have hs : (1:ℝ) ≤ φ.θ.S := by upar at H.farm.turf.tower
  have hr : √φ.θ.S ≤ (φ.θ.S:ℝ) / 16 :=
    (sqrt_le_iff).mpr (by upar at H.farm.turf.tower)
  refine le_trans ?_ (rpow_le_rpow_of_exponent_le hs
    (show (-(1/2):ℝ) ≤ -(1/100) by norm_num))
  rw [rpow_neg (by positivity), ← sqrt_eq_rpow,
    ← inv_le_inv₀ (by positivity) (mul_pos (by norm_num) H.κ_pos), inv_inv,
    mul_inv_rev]
  upar at H.farm.turf.tower [hk, hr]

variable [HeaderWorld] [HeaderStrong] [ChangeAPI]
    {t : Hy Shell} (ht : StrongShell φ uf (@t) s)
include ht

omit [HeaderWorld] in
lemma heat (f : Shell → Fabric)
    (hgood : ∀ u : Shell, Header φ r u →
      Cyl.Base (f u) ∧ Live (f u) ∧ u.sheet.Labeling (gi (f u)) u.P u.κ)
    (hmetric : TendsCOn φ.j uf (fun _ => f t) (f s) X) :
    Heat false (f t) (f s) (rate φ.θ.S) t.sheet s.sheet s.κ := by
  have hl := hgood s H
  have hm₃ : TendsCOn 3 uf (fun _ => f t) (f s) X :=
    fun _ hx => (hmetric _ hx).of_le (by
      exact_mod_cast (show 3 ≤ φ.j by upar at H.farm.turf.tower))
  have hm : TendsCOn 2 uf (fun _ => f t) (f s) X :=
    fun _ hx => (hm₃ _ hx).of_le (by decide)
  have hi := tendsCOn_back (by decide) hm₃ .i
  have hp := plus_of_tends (baseLimit_met hl.1.good hm) (tendsCOn_met hm)
  refine ⟨⟨hl.1, hl.2.1, hl.2.1⟩, ?_, hp, H.κ_pos, margin H, ?_⟩
  · exact (H.strong' ht).mono fun _ hu => ⟨(hgood _ hu).1, (hgood _ hu).2.1, (hgood _ hu).2.1⟩
  refine ⟨⟨_, hl.2.2⟩, ⟨s.P, ?_⟩, ?_, ?_,
    fun _ _ => (hi _ trivial).of_le (by decide), fun _ _ => hi _ trivial, ?_⟩
  · exact ((H.strong' ht).and ht.same_P).mono fun _ h =>
      ⟨_, h.2.le, _, (hgood _ h.1).2.2⟩
  · intro a b _
    exact lt_of_le_of_lt (H.setting.pt_mem a b).2 (by norm_num [R])
  · exact (lite_back hp.toLite .i).toBaseLimit.mono
      (isOpen_lt (continuous_rad.comp continuous_sp) continuous_const)
      (fun _ hx => hl.1.face_i (le_of_lt hx))
  · exact fun _ hx => ((H.faceConvergence' ht).sheet _ hx).of_le (by
      exact_mod_cast (show 1 ≤ φ.θ.G by upar at H.farm.turf.tower))

lemma heat_actual : Heat false t.g s.g (rate φ.θ.S) t.sheet s.sheet s.κ :=
  heat H ht Shell.g (fun _ hu => ⟨hu.base, hu.live, hu.setting.labeling hu.gentle⟩) ht.tends

lemma heat_fake : Heat false t.f s.f (rate φ.θ.S) t.sheet s.sheet s.κ :=
  heat H ht Shell.f (fun _ hu => ⟨hu.base_f, hu.live_f, hu.arena_f.labeling⟩) ht.tends_f

end

section

/-! ## Fake launches -/

variable {φ : Farm} {r : ℝ} {s : Shell} {a : Half}
    {x₀ : V 4} {p₀ : V 3} {x : Hy (V 4)} {p : Hy (V 3)}

lemma unit_ne (hu : rad p₀ * rad x₀ = 1) : p₀ ≠ 0 :=
  fun he => by simp [he] at hu

variable [SiteCore] [HeaderFace] (H : Header φ r s)
include H

lemma limit_start (hx : Near (𝓝 x₀) x) (hx₀ : x₀ ∈ X) (h : Ev (TubeStart φ a x p)) :
    ∃ p₀, Near (𝓝 p₀) p ∧ TubeStart φ a x₀ p₀ := by
  have hn : 0 < rad x₀ := rad_pos_iff.mpr hx₀
  have hr : Near (𝓝 (rad x₀)⁻¹) (rad p) :=
    ((hx.map_nhds continuous_rad.continuousAt).inv hn.ne').congr (h.mono fun h =>
      (eq_inv_of_mul_eq_one_left h.unit).symm)
  obtain ⟨p₀, hp⟩ := exists_near_of_norm_le
    ((hr.ev (eventually_le_nhds (lt_add_one _))).mono fun h => (norm_le_rad _).trans h)
  have hu : rad p₀ * rad x₀ = 1 := by
    rw [(hp.map_nhds continuous_rad.continuousAt).unique hr, inv_mul_cancel₀ hn.ne']
  have ht := limit_tube hx₀ hx (h.mono fun h => h.tube)
  refine ⟨_, hp, ht, hu, fun ha => ?_⟩
  have hpair := (hx.map_nhds (contDiffAt_toI ht.1).continuousAt.sp).prodMk
    (hp.map_nhds (contDiffAt_dir (k := 1) (unit_ne hu)).continuousAt).neg
  exact (Near.const _).le (hpair.map_nhds H.farm.sector.cont.continuousAt)
    (h.mono fun h => h.sector ha)

end

/-! ## Chronology tools -/

section
variable [Lor.PathTheory] {g : Met} {U : Set (V 4)} {x y : V 4}

/-- A differentiable reading whose derivative on timelike vectors beats
`d` times norm gains strictly more on chronological pairs too. -/
lemma gain {d : ℝ} {f : V 4 → ℝ}
    (hd : 0 ≤ d)
    (hf : ∀ z ∈ U, DifferentiableAt ℝ f z ∧
      ∀ v, (Lor.ofSlice g).time z v → d * ‖v‖ < fderiv ℝ f z v)
    (h : (Lor.ofSlice g).Chron U x y) :
    d * ‖y - x‖ < f y - f x := by
  refine h.of_chords (fun x y : V 4 => d * ‖y - x‖ < f y - f x) ?_ ?_
  · intro x y z hxy hyz
    calc
      _ ≤ d * (‖z - y‖ + ‖y - x‖) := by gcongr; exact norm_sub_le_norm_sub_add_norm_sub z y x
      _ < _ := by linarith only [hxy, hyz]
  intro x hx v hv
  let F := fderiv ℝ f x
  obtain ⟨e, he, hve⟩ : ∃ e > (0:ℝ), (d+e) * ‖v‖ < F v :=
    ((eventually_mem_nhdsWithin (a := 0) (s := Ioi (0:ℝ))).and
      (mem_nhdsWithin_of_mem_nhds ((isOpen_lt
        (by fun_prop : Continuous (fun e => (d+e) * ‖v‖))
        (continuous_const (y := F v))).mem_nhds
        (show (d+0) * ‖v‖ < F v by rw [add_zero]; exact (hf x hx).2 _ hv)))).exists
  refine ⟨{w | (d+e) * ‖w‖ < F w},
    (isOpen_lt (continuous_const.mul continuous_norm) F.continuous).mem_nhds hve, ?_⟩
  refine ((hf x hx).1.hasFDerivAt.isLittleO.def he).filter_mono
      nhdsWithin_le_nhds |>.mono fun y hy c hc => ?_
  have hy := abs_le.mp (show |f y - f x - F (y - x)| ≤ e * ‖y - x‖ from hy)
  have hc : |c| * ((d+e) * ‖y-x‖) < c * F (y-x) := by
    change (d+e) * ‖c • (y-x)‖ < F (c • (y-x)) at hc
    simpa only [norm_smul, Real.norm_eq_abs, mul_left_comm (d+e), map_smul, smul_eq_mul] using hc
  constructor <;> intro hs
  · rw [abs_of_pos hs, mul_lt_mul_iff_right₀ hs] at hc
    linarith only [hc, hy.1]
  · rw [abs_of_neg hs, show c * F (y-x) = -c * -F (y-x) by ring,
      mul_lt_mul_iff_right₀ (neg_pos.mpr hs)] at hc
    rw [norm_sub_rev]
    linarith only [hc, hy.2]

lemma time_gain {d : ℝ} (hd : 0 ≤ d)
    (hv : ∀ z ∈ U, ∀ v, (Lor.ofSlice g).time z v → d * ‖v‖ < v 0)
    (h : (Lor.ofSlice g).Chron U x y) :
    d * dist y x < y 0 - x 0 := by
  rw [dist_eq_norm_sub]
  exact gain (f := fun z => z 0) hd
    (fun z hz => ⟨by fun_prop, fun v h => by
      rw [(hasFDerivAt_apply ..).fderiv]
      exact hv z hz v h⟩) h

lemma time_le (h : (Lor.ofSlice g).Chron U x y) : x 0 ≤ y 0 :=
  (show x 0 < y 0 from by
    simpa using time_gain (le_refl 0)
      (fun _ _ _ hv => by simpa using ((SmoothBranching.Cone.ofSlice_time ..).mp hv).2) h).le

open Metric in
lemma local_chron {z : V 4} {d r : ℝ} (hd : 0 ≤ d)
    (hv : ∀ w ∈ closedBall z r, ∀ v, (Lor.ofSlice g).time w v → d * ‖v‖ < v 0)
    (hx : x ∈ ball z r)
    (hxy : y 0 - x 0 < d * (r - dist x z))
    (h : (Lor.ofSlice g).Chron U x y) :
    (Lor.ofSlice g).Chron (closedBall z r) x y := by
  obtain ⟨p, hp, hm, rfl, rfl⟩ := h
  refine ⟨p, hp, fun t ht => ball_subset_closedBall ?_, rfl, rfl⟩
  by_contra hn
  obtain ⟨s, hs, hf, hb⟩ := Lor.firstExit
    (hp.continuousOn.mono (Icc_subset_Icc le_rfl ht.2)) ht.1 isOpen_ball hx hn
  have hr : dist (p s) z = r := frontier_ball_subset_sphere hf
  have hd₁ : r - dist (p 0) z ≤ dist (p s) (p 0) :=
    sub_le_iff_le_add.mpr (hr ▸ dist_triangle _ _ _)
  have hc := hs.2.trans ht.2
  have hy : p s 0 ≤ p 1 0 := by
    rcases hc.eq_or_lt with he|hlt
    · exact he ▸ le_rfl
    · exact time_le (hp.chron_of_lt hm hlt (Icc_subset_Icc hs.1.le le_rfl))
  refine ((mul_le_mul_of_nonneg_left hd₁ hd).trans_lt (time_gain hd hv
    ((hp.mono (Icc_subset_Icc le_rfl hc)).chron hs.1 ?_))).not_ge
      ((sub_le_sub hy le_rfl).trans hxy.le)
  intro u hu
  rcases hu.2.eq_or_lt with he | hlt
  · exact he.symm ▸ hr.le
  · exact ball_subset_closedBall (hb ⟨hu.1, hlt⟩)

end

/-- A chronological interval that shrinks in a physical compactum
can be used in any fixed neighborhood of the common limiting point. -/
lemma shrink_chron [Lor.PathTheory] {g : Hy Met} {g₀ : Met}
    (lim : BaseLimit uf (@g) g₀ X) {x y : Hy (V 4)} {z : V 4}
    (hx : Near (𝓝 z) x) (hy : Near (𝓝 z) y) (hz : z ∈ X)
    {U : Set (V 4)} (hU : U ∈ 𝓝 z) :
    Ev ((Lor.ofSlice g).Chron X x y → (Lor.ofSlice g).Chron U x y) := by
  obtain ⟨C, hC, hs⟩ := (lim.regular z hz).sliced.eventually_speed
  obtain ⟨p, hp, q, hq, h⟩ := eventually_prod_iff.mp ((lim.metric z hz).tendsto.eventually hs)
  obtain ⟨r, hr, hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hU hq)
  let d := (C+1)⁻¹
  have hd : 0 < d := by unfold d; positivity
  have hxy := ((hy.apply 0).sub (hx.apply 0)).ev_lt
    ((Near.const d).mul ((Near.const r).sub (hx.dist (Near.const z))))
    (by simpa using mul_pos hd hr)
  have hp : Ev (p inferInstance) := hp
  refine (hxy.and (hp.and (hx.ev (Metric.ball_mem_nhds z hr)))).mono
    fun ⟨hxy, hp, hx⟩ hc => (local_chron hd.le ?_ hx hxy hc).mono (hr'.trans inter_subset_left)
  intro w hw v hv
  obtain ⟨hn, ht⟩ := (Cone.ofSlice_time ..).mp hv
  exact (inv_mul_lt_iff₀ (by positivity : 0 < C + 1)).mpr
    ((h hp (hr' hw).2 v ht.le hn.le).trans_lt
      (mul_lt_mul_of_pos_right (lt_add_one C) ht))

lemma chamber_chron [Lor.PathTheory] {g : Fabric} (h : Cyl.Base g)
    {x y : V 4} (hc : (Lor.ofSlice (met g)).Chron core x y) :
    (Lor.ofSlice (gi g)).Chron (shell 0 R) (toI x) (toI y) := by
  refine hc.map (fun _ hz => bay_shell (mem_core.mp hz).2)
    (fun _ hz => cdAt_flat_iff.mpr ((contDiffAt_toI (mem_core.mp hz).1).of_le (by simp))) ?_
  intro z hz v hv
  obtain ⟨hz, ht⟩ := mem_core.mp hz
  have hr : rad (sp (toI z)) ≤ 0.14 := le_trans (le_of_lt ht) (by norm_num)
  rw [jac_flat_mulVec]
  change (Cone.ofSlice (gi g (toI z))).time _
  have he : place .i ∘ toI =ᶠ[𝓝 z] id :=
    (isOpen_domI.eventually_mem hz).mono fun _ => ofI_toI
  rw [← h.ori_i hr, time_ori, ← ContinuousLinearMap.comp_apply, ← fderiv_comp z
    ((contDiff_place _).differentiable (by simp) _)
    ((contDiffAt_toI hz).differentiableAt (by simp)),
    he.fderiv_eq, fderiv_id,
    show place .i (toI z) = z from ofI_toI hz]
  exact hv

end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Flight.Cross
