module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RigMFlightEnvelope
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RigMFlightResize
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteBeams
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteIntro
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GeometrySectorDilation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJac
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIFT
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Lite
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Shift

/-!
# The flight envelope

Here we deliver `Rig.Flight.EnvelopeAPI`. First, at fixed
header. A ray at low radius that tracks the gentle sheet extends to all
past slices in the inner chart. We get identities for Cartesian phase
derivatives also after an initial leg outside that chart.

On the fake metric, incidence in the I chamber then gives uniqueness
and short-passage bounds.

Then bill derivative growth and lens costs under strongly converging
moves of the metric and launch, with rates suited for infinite durations.
This gives the uniform physical flight bounds on both metrics — for
the fake metric, just locally here (after choosing a launch scale).
See `strong_flights` and `cone_at` respectively for the actual and fake
versions; fake global uniformity and the extra uniqueness question
when the light continues beyond the inner chart are treated last (see Arrival).

Cf. Xc, Mj, Ml.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Flight.Cross

noncomputable section
open SmoothBranching.Extensions

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

section

open Cal Cyl Geometry Geometry.Sector Bichar _root_.Set _root_.Filter Real
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise FastInstances

section
variable {g : Fabric} {s u v r : ℝ} {e : Phase} {x y z : V 4} {p : V 3}

/-- Open inner tube in chamber coordinates, large enough to include
all the tail entries, small enough for `resize`. -/
def bay : Set (V 4) := {x | rad (sp x) < 0.114}

lemma bay_in : bay ⊆ inside := fun _ hx =>
  inside_117 ((le_of_lt hx).trans (by norm_num))

lemma bay_shell : bay ⊆ shell 0 R :=
  fun _ hx => ⟨rad_nonneg _, (le_of_lt hx).trans (by norm_num [R])⟩

/-- Events there, in physical coordinates. -/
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

lemma barrier (hb : Cyl.Base g) (h : Lives (gi g) s e u)
    (hx : u ≤ s) (hs : tx s e.1 ∈ bay) :
    Through (gi g) bay s e u := by
  refine ⟨h, ?_⟩
  rw [uIcc_of_ge hx]
  intro t ht
  rcases ht.2.lt_or_eq with hts | rfl
  · let z v := tx v (ray (gi g) s e v).1
    change rad (sp (z t)) < 0.114
    have hh (v) (hv : v ∈ Icc t s) :=
      h.sub (u := v) (by rw [uIcc_of_ge hx]; exact ⟨ht.1.trans hv.1, hv.2⟩)
    have hz : rad (sp (z s)) < 0.114 := by
      simpa only [z, ray_self] using! hs
    refine lt_of_not_ge fun hge =>
      hz.not_ge (after_crossing (f := fun v => rad (sp (z v))) hts
        (fun v hv => continuous_rad.continuousAt.comp
          (hh v hv).base_deriv.continuousAt.sp) ?_ hge).le
    intro v hv he
    have hv' := hh v hv
    have hd : DifferentiableAt ℝ (fun w => rad (sp w)) (z v) :=
      (differentiableAt_rad (rad_pos_iff.mp (by rw [he]; norm_num))).comp _
        (contDiff_sp.differentiable (n := 1) one_ne_zero _)
    change 0 < deriv ((fun w => rad (sp w)) ∘ z) v
    rw [(hd.hasFDerivAt.comp_hasDerivAt _ hv'.base_deriv).deriv]
    exact hb.rad_i (by rw [he]; constructor <;> norm_num) _
      (tang_causal hv'.finish.1.sliced hv'.finish.2)
      (fun he => by simpa using congrFun he 0)
  · rwa [ray_self]

abbrev phase (g : Fabric) (x : V 4) (p : V 3) (s : ℝ) :=
  enter g s (x 0) (sp x, p)

/-- Record a leg to the inner chart. No ordering needed: the leg and the
tail can harmlessly overlap. -/
structure Entry (g : Fabric) (h : Sheet) (x : V 4) (p : V 3) (s : ℝ) : Prop where
  base : Cyl.Base g
  live : Live g
  leg : Through (met g) X (x 0) (sp x, p) (qTime s)
  small : rad (phase g x p s).1 < 0.114
  approaches : h.Approaches (gi g) s (phase g x p s)

/-- Variation at entry in chamber units. -/
def variation (g : Fabric) (x : V 4) (p : V 3) (s : ℝ) (v : Phase) : Phase :=
  inPhase s (phaseD (ray (met g)) (x 0) (sp x, p) (qTime s) v)

lemma resize_phase (g : Fabric) (x : V 4) (p : V 3) (s : ℝ) :
    resize s (phase g x p s) = ray (met g) (x 0) (sp x, p) (qTime s) := by
  rw [phase, enter, inPhase_eq, resize_cancel_neg]
  rfl

def highRegion : Set (V 4) := {z | rad (sp z) < 0.14}

namespace Entry

variable {h : Sheet} (he : Entry g h x p s)
include he

lemma here : tx s (phase g x p s).1 ∈ bay := by
  change rad (sp _) < _
  rw [sp_tx]
  exact he.small

lemma past_i (hu : u ≤ s) :
    Through (gi g) bay s (phase g x p s) u :=
  barrier he.base (he.approaches.lives u hu) hu he.here

lemma high : h.RayHere (gi g) highRegion s (phase g x p s) :=
  ⟨he.approaches, fun _ hu =>
    lt_trans (b := (0.114 : ℝ)) (he.past_i hu).finish (by norm_num)⟩

variable [ChangeAPI]

lemma past_core (hu : u ≤ s) :
    Through (met g) core (qTime s)
      (ray (met g) (x 0) (sp x, p) (qTime s)) (qTime u) := by
  rw [← resize_phase]
  exact (through_resize he.live bay_in).mpr (he.past_i hu)

lemma past_slice (hu : u ≤ s) :
    Through (met g) X (x 0) (sp x, p) (qTime u) :=
  he.leg.trans ((he.past_core hu).mono core_X)

lemma past {t : ℝ} (ht : t ≤ x 0) :
    Through (met g) X (x 0) (sp x, p) t := by
  rcases le_total t (qTime s) with hu | ht'
  · rw [← qTime_neg_log (hu.trans_lt (qTime_neg _))]
    apply he.past_slice
    rwa [← qTime_strictMono.le_iff_le, qTime_neg_log (hu.trans_lt (qTime_neg _))]
  exact he.leg.sub (by rw [uIcc_of_ge (ht'.trans ht)]; exact ⟨ht', ht⟩)

lemma position (hu : u ≤ s) : pos (met g) x p (qTime u) ∈ core := by
  have h := (he.past_core hu).finish
  rw [he.leg.lives.comp (he.past_slice hu).lives] at h
  exact h

lemma jac (hu : u ≤ s) (v : Phase) :
    phaseD (ray (met g)) (x 0) (sp x, p) (qTime u) v =
      resize u (phaseD (ray (gi g)) s (phase g x p s) u (variation g x p s v)) := by
  rw [← he.leg.lives.comp_phaseD (he.past_slice hu).lives,
    ContinuousLinearMap.comp_apply, ← phaseD_ray_resize he.live bay_in (he.past_i hu),
    resize_phase, variation, inPhase_eq, resize_cancel_neg]

end Entry

lemma phase_now (hx : x ∈ core) :
    phase g x p (toI x 0) =
      (sp (toI x), exp (-(toI x 0)) • p) := by
  obtain ⟨z, hz, rfl⟩ := hx
  rw [toI_ofI, phase, enter, inside_place (bay_in hz), tx_zero, sp_tx]
  rw [show slice = qTime from rfl, ray_self]
  rw [inPhase, smul_smul, ← exp_add, add_neg_cancel, exp_zero, one_smul]

lemma variation_now (hx : x ∈ core) (w : V 3) :
    variation g x p (toI x 0) (0, w) = (0, exp (-(toI x 0)) • w) := by
  rw [variation, core_time hx, phaseD_self, ContinuousLinearMap.id_apply,
    inPhase, smul_zero]

lemma time_past (hx : x ∈ core) (hu : u ≤ x 0) :
    ∃ t ≤ toI x 0, u = qTime t := by
  rw [← core_time hx] at hu
  have h := qTime_neg_log (hu.trans_lt (qTime_neg _))
  exact ⟨_, qTime_strictMono.le_iff_le.mp (h.le.trans hu), h.symm⟩

variable {φ : Farm} {S : Shell} {t : ℝ}

/-- Favorable directions at the entry section imply quantitative
nonfocusing also at arbitrarily late ages to the past. -/
structure Focus (g : Fabric) (h : Sheet) (x : V 4) (p : V 3) (s : ℝ) : Prop where
  rank : ∀ w, p ⬝ᵥ w = 0 →
    fderiv ℝ (h.label (gi g) s) (phase g x p s) (variation g x p s (0, w)) = 0 → w = 0
  lens : ∀ t < x 0, Geometry.Lens (met g) (x 0) (sp x, p) t

section Fake

variable [SiteCore] [HeaderFace] (H : Header φ r S)
include H

lemma rail (hx : x ∈ Sector.tube φ.rho) :
    S.sheet.Rail S.fi R (sp (toI x)) :=
  H.front.sectors.rail _ hx.2

variable [HeaderWorld] [Sheet.BasinAPI]

lemma fake_entry (hx : x ∈ core) (hp : p ≠ 0) :
    Entry S.f S.sheet x p (toI x 0) where
  base := H.base_f
  live := H.live_f
  leg := by
    rw [core_time hx]
    refine through_refl ⟨?_, hp⟩ ?_
    · simpa using H.live_f x (core_X hx)
    · simpa using core_X hx
  small := by rw [phase_now hx]; exact (mem_core.mp hx).2
  approaches := by
    rw [phase_now hx]
    apply H.arena_f.approaches _ (bay_shell (mem_core.mp hx).2).2
    exact smul_ne_zero (exp_pos _).ne' hp

variable [ChangeAPI]

lemma fake_focus [LensAPI] [Sheet.LabelAPI]
    (hx : x ∈ Sector.tube φ.rho) (hp : p ≠ 0) :
    Focus S.f S.sheet x p (toI x 0) := by
  have hv := (rail H hx).vertex
  have hc := tube_core H.farm.rho_lt hx
  have he := fake_entry H hc hp
  let s := toI x 0
  let e := phase S.f x p s
  have hx' : e.1 = sp (toI x) := congrArg Prod.fst (phase_now hc)
  have hn := (he.past_i le_rfl).lives.start.2
  have hu : rad (normed e).2 = 1 := rad_normed hn
  have hv' : (sp (toI x), (normed e).2) = normed e :=
    Prod.ext hx'.symm rfl
  obtain ⟨b, hb, hb'⟩ := exists_rescale e
  have dot (w) (h : p ⬝ᵥ w = 0) : e.2 ⬝ᵥ (exp (-s) • w) = 0 := by
    dsimp only [e, s]
    rw [phase_now hc, smul_dotProduct, dotProduct_smul, h, smul_zero, smul_zero]
  constructor
  · intro w hw h
    have hr := hv.rank _ hu
    rw [hv', hb', H.arena_f.labeling.rank_rescale he.approaches hb] at hr
    rw [variation_now hc] at h
    exact (smul_eq_zero.mp (hr _ (dot w hw) h)).resolve_left (exp_pos _).ne'
  · intro t ht w hw h
    obtain ⟨t, ht', rfl⟩ := time_past hc ht.le
    have hl := hv.lens _ hu t (qTime_strictMono.lt_iff_lt.mp (ht.trans_le (core_time hc).ge)).ne
    rw [hv'] at hl
    have ht'' := he.past_i ht'
    have hm := hl (through_normed.mpr (ht''.mono bay_shell))
    rw [hb', ht''.lives.lens_rescale hb] at hm
    rw [he.jac ht', variation_now hc, resize] at h
    have h' := (smul_eq_zero.mp h).resolve_left (exp_pos _).ne'
    exact (smul_eq_zero.mp (hm _ (dot w hw) h')).resolve_left (exp_pos _).ne'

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
  let e := phase S.f x p (toI x 0)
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

omit [SiteCore] [HeaderFace] H [HeaderWorld] [Sheet.BasinAPI] [ChangeAPI] in
lemma unit_eq {q : V 3} (hp : rad p * rad x = 1)
    (hq : rad q * rad x = 1) (h : dir p = dir q) : p = q := by
  rw [← rad_smul_dir p, h, mul_right_cancel₀ (right_ne_zero_of_mul_eq_one hp) (hp.trans hq.symm),
    rad_smul_dir]

lemma core_unique [Sheet.ArenaAPI] {x' : V 4} {p' : V 3} {a : Half}
    (hx : TubeStart φ a x p) (hx' : TubeStart φ a x' p')
    (h : x = x' ∨ (Lor.ofSlice S.fi).Chron (shell 0 R) (toI x) (toI x'))
    (ht : Lives (met S.f) (x 0) (sp x, p) t)
    (ht' : Lives (met S.f) (x' 0) (sp x', p') t)
    (ha : 0 ≤ a.sign * (t - x 0)) (ha' : 0 ≤ a.sign * (t - x' 0))
    (hn : t ≠ x 0) (he : pos (met S.f) x p t = pos (met S.f) x' p' t)
    (hy : a = .future → pos (met S.f) x p t ∈ core) :
    x = x' ∧ p = p' := by
  have hc := tube_core H.farm.rho_lt hx.tube
  have hc' := tube_core H.farm.rho_lt hx'.tube
  have hy : pos (met S.f) x p t ∈ core := by
    cases a
    · exact (core_past H hc ht.start.2 (by simpa using ha)).finish
    · exact hy rfl
  have hd : a.sign = 1 ∨ a.sign = -1 := by cases a <;> simp
  have hi := incidence H hc hy ht rfl ha
  have hi' := incidence H hc' hy ht' he.symm ha'
  have hr := rail H hx.tube
  rcases h with rfl | h
  · refine ⟨rfl, unit_eq hx.unit hx'.unit ?_⟩
    have hne : toI (pos (met S.f) x p t) ≠ toI x := fun he =>
      hn ((core_time hy).symm.trans (he.symm ▸ core_time hc))
    exact (H.arena_f.aim_eq hd hr hi hne).symm.trans (H.arena_f.aim_eq hd hr hi' hne)
  · exact (H.arena_f.exclusive hr (rail H hx'.tube) h hd hi hi').elim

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
    (h : rad (sp y) + rad (sp x) < (y 0 - x 0)*0.01) :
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
  have hv : rad (sp (y-x)) < (y 0 - x 0)*0.01 := by
    rw [sp_sub]; exact (rad_sub_le ..).trans_lt h
  have hp : 0 < y 0 - x 0 :=
    pos_of_mul_pos_left ((rad_nonneg _).trans_lt hv) (by norm_num)
  have he : y - x = (y 0 - x 0) • tx 1 ((y 0 - x 0)⁻¹ • sp (y-x)) := by
    rw [← tx_smul, mul_one, smul_inv_smul₀ hp.ne']
    exact (tx_sp (y-x)).symm
  rw [he]
  apply hg.time_smul hp
  refine H.front.wide_f z (seg hz) _ ?_
  rw [rad_smul, abs_of_pos (inv_pos.mpr hp), inv_mul_le_iff₀ hp]
  exact hv.le

variable [HeaderWorld] [Sheet.BasinAPI] [Sheet.ArenaAPI] [ChangeAPI]

lemma brief {δ : ℝ} (hδ : δ ≤ φ.rho)
    (hx : x ∈ cavity δ)
    (ht : Through (met S.f) X (x 0) (sp x, p) (y 0))
    (he : pos (met S.f) x p (y 0) = y)
    (hy : y ∈ cavity δ) :
    |toI y 0 - toI x 0| ≤ 200 * δ := by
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
  rw [abs_le]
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
  let δ := min φ.rho (b / 200)
  have hd : δ ≤ φ.rho := min_le_left ..
  refine ⟨δ, lt_min hf.rho_pos (by positivity), ?_⟩
  intro r t H x hx p q ht hy
  let y := pos (met t.f) x p q
  have hw : |toI x 0 - toI y 0| ≤ b :=
    (abs_sub_comm ..).trans_le ((brief H hd hx ht rfl hy).trans
      ((le_div_iff₀' (by norm_num)).mp (min_le_right ..)))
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
/-! ## Sailing on the actual fabric -/

lemma sails_entry [SiteCore] [HeaderWorld] (H : Header φ r S)
    (h : Sails S r x p) : ∃ s, Entry S.g S.sheet x p s := by
  obtain ⟨s, -, hl, hs, ha⟩ := h.tail
  exact ⟨s, H.base, H.live, hl.mono stage_subset, hs, ha⟩

lemma sails_probe [SiteCore] [HeaderPast] (H : Header φ r S) {f : Met}
    (hp : Probe φ.rho r S.g S.sheet f s u e) :
    Sails S r (tx u e.1) e.2 := by
  constructor
  · simpa using hp.exit
  · refine ⟨s, ?_⟩
    rw [tx_zero, sp_tx, Prod.mk.eta]
    exact ⟨hp.past.le, hp.through, hp.small, (H.entry hp).approaches⟩

lemma exit_rescale (h : Exit g r s e) (ht : 0 < t) :
    Exit g r s (rescale t e) := by
  obtain ⟨u, h1, h2, h3⟩ := h
  exact ⟨u, h1, (through_rescale ht).mpr h2, by rwa [ray_rescale ht, rescale_fst]⟩

lemma sails_ne (h : Sails S r x p) : p ≠ 0 :=
  h.exit.spec.2.1.lives.start.2

lemma sails_smul [Sheet.LabelAPI] (h : Sails S r x p) (ht : 0 < t) :
    Sails S r x (t • p) where
  exit := exit_rescale h.exit ht
  tail := by
    obtain ⟨s, hq, hx, hs, ha⟩ := h.tail
    refine ⟨s, hq, (through_rescale ht).mpr hx, ?_⟩
    have he : enter S.g s (x 0) (sp x, t • p) = rescale t (enter S.g s (x 0) (sp x, p)) := by
      change enter _ _ _ (rescale t (sp x, p)) = _
      rw [enter, ray_rescale ht, enter, inPhase, rescale, rescale, inPhase, smul_comm _ t]
    rw [he]
    exact ⟨hs, ha.approaches_rescale ht⟩

lemma sails_dir [Sheet.LabelAPI] : Sails S r x (dir p) ↔ Sails S r x p := by
  constructor
  · intro h
    have hp := dir_eq_zero.not.mp (sails_ne h)
    simpa only [rad_smul_dir] using sails_smul h (rad_pos_iff.mpr hp)
  · exact fun h => sails_smul h (inv_pos.mpr (rad_pos_iff.mpr (sails_ne h)))

section Actual

variable [SiteCore] (H : Header φ r S)
include H

lemma band : r ∈ Icc 0.182 0.203 :=
  ⟨le_trans (by norm_num) H.r_lo, H.r_hi.trans (by norm_num)⟩

lemma bay_before : core ⊆ before r :=
  fun _ hx => tube_before ((show (0.14:ℝ) ≤ 0.193 by norm_num).trans H.r_lo)
    ((show (0.114:ℝ) < 0.193 by norm_num).trans_le H.r_lo)
    ⟨(mem_core.mp hx).1, le_of_lt (show rad _ < _ from (mem_core.mp hx).2)⟩

variable [HeaderWorld] [ChangeAPI]

lemma transport_exit {d : Phase}
    (he : Exit S.g r (qTime s) (resize s e))
    (ht : Through S.i bay s e t)
    (hd : d = ray S.i s e t) :
    Exit S.g r (qTime t) (resize t d) := by
  subst d
  have hij := (through_resize H.live bay_in).mpr ht
  have hi := hij.mono ((bay_before H).trans before_subset)
  have hu := he.spec.2.1
  have hend := he.spec.2.2
  have gate := H.base.gate H.live (band H)
  rw [← ray_resize H.live bay_in ht]
  refine ⟨_, lt_of_le_of_ne (he.le_landing gate hi) ?_,
    hi.changeStart hu, by rwa [hi.lives.comp hu.lives]⟩
  intro he
  rw [← he] at hend
  exact ne_of_lt (bay_before H hij.finish).2 hend

variable [Sheet.LabelAPI] [BeamAPI]

lemma sails_crossing (hs : Sight φ S z p)
    (ht : Through S.i (shell 0 R) (z 0) (sp z, p) t) :
    let d := ray S.i (z 0) (sp z, p) t
    rad d.1 < 0.114 → Sails S r (ofI (tx t d.1)) d.2 := by
  intro d hd
  have hz : z ∈ bay := hs.tube.trans_lt (H.farm.rho_lt.trans (by norm_num))
  have hz' : tx (z 0) (sp z) ∈ bay := by simpa
  have hy : tx t d.1 ∈ bay := by simpa [bay] using hd
  have hi : Through S.i bay (z 0) (sp z, p) t := by
    rcases le_total t (z 0) with h|h
    · exact barrier H.base ht.lives h hz'
    · simpa only [ht.lives.back] using (barrier H.base ht.lives.rev h hy).rev
  have he := (H.beams.visionX hs).exit
  rw [inside_place (bay_in hz), tx_zero, sp_tx] at he
  have he' : Exit S.g r (qTime t) (resize t d) :=
    transport_exit H (exit_rescale he (exp_pos _)) hi rfl
  rw [tx_resize hy]
  have hs' : Sails S r (tx (qTime t) (resize t d).1) (resize t d).2 := by
    constructor
    · simpa
    · refine ⟨t, ?_⟩
      rw [tx_zero, sp_tx, Prod.mk.eta, enter, show slice = qTime from rfl,
        ray_self, inPhase_eq, resize_neg_cancel]
      exact ⟨le_rfl, he'.spec.2.1.sub left_mem_uIcc, hd,
        (H.beams.visionI hs).approaches.approaches_ray ht.lives⟩
  simpa only [resize, inv_smul_smul₀ (exp_pos t).ne'] using
    sails_smul hs' (inv_pos.mpr (exp_pos t))

lemma sails_sight (hs : Sight φ S z p) : Sails S r (ofI z) p := by
  have h := sails_crossing H hs (H.beams.visionI hs).start.through
  rw [ray_self] at h
  simpa using h (hs.tube.trans_lt (H.farm.rho_lt.trans (by norm_num)))

end Actual
end

/-! ## The strong convergence input and two charts for transmission

Build a common package of limit data (`Heat`) in either case
(fake, for cavity launches; or actual, for sightings).
Transmission applies at finite flight time in Cartesian coordinates,
and to the past at late times in the inner chamber.
-/

open Ultra

/-- The strong convergence package, in both coordinate systems. -/
structure Heat (g : Hy Fabric) (g₀ : Fabric) (ν : ℝ)
    (h : Hy Sheet) (h₀ : Sheet) (κ : ℝ) : Prop where
  base : Cyl.Base g₀
  live : Live g₀
  target : Ev (Cyl.Base g ∧ Live g)
  plus : Plus uf (fun _ => met g) (fun _ => Corr.unit) (met g₀) X
  pos : 0 < κ
  margin : 4 * κ ≤ ν
  high : Sheet.High h (gi g) h₀ (gi g₀) κ highRegion

section
open scoped Ultra.UPar
variable [SiteCore] [HeaderFace] {φ : Farm} {r : ℝ} {s : Shell} (H : Header φ r s)
include H

lemma margin : 4 * s.κ ≤ rate φ.θ.S := by
  have hk := (abs_lt.mp H.front.planned).1
  have hs : (1:ℝ) ≤ φ.θ.S := by upar at H.farm.turf.tower
  have hr : √φ.θ.S ≤ (φ.θ.S:ℝ) / 8 :=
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
    Heat (f t) (f s) (rate φ.θ.S) t.sheet s.sheet s.κ := by
  have hl := hgood s H
  have hm₃ : TendsCOn 3 uf (fun _ => f t) (f s) X :=
    fun _ hx => (hmetric _ hx).of_le (by
      exact_mod_cast (show 3 ≤ φ.j by upar at H.farm.turf.tower))
  have hm : TendsCOn 2 uf (fun _ => f t) (f s) X :=
    fun _ hx => (hm₃ _ hx).of_le (by decide)
  have hi := tendsCOn_back (by decide) hm₃ .i
  have hp := plus_of_tends (baseLimit_met hl.1.good hm) (tendsCOn_met hm)
  refine ⟨hl.1, hl.2.1, ?_, hp, H.κ_pos, margin H, ?_⟩
  · exact (H.strong' ht).mono fun _ hu => ⟨(hgood _ hu).1, (hgood _ hu).2.1⟩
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

lemma heat_actual : Heat t.g s.g (rate φ.θ.S) t.sheet s.sheet s.κ :=
  heat H ht Shell.g (fun _ hu => ⟨hu.base, hu.live, hu.setting.labeling hu.gentle⟩) ht.tends

lemma heat_fake : Heat t.f s.f (rate φ.θ.S) t.sheet s.sheet s.κ :=
  heat H ht Shell.f (fun _ hu => ⟨hu.base_f, hu.live_f, hu.arena_f.labeling⟩) ht.tends_f

end

/-- Converging launches. -/
structure Track (g : Hy Fabric) (g₀ : Fabric) (ν : ℝ)
    (h : Hy Sheet) (h₀ : Sheet) (κ : ℝ)
    (x : Hy (V 4)) (x₀ : V 4) (p : Hy (V 3)) (p₀ : V 3) : Prop where
  heat : Heat g g₀ ν h h₀ κ
  start : Near (𝓝 x₀) x
  freq : Near (𝓝 p₀) p

/-- Phase derivative, physical coordinates. -/
abbrev jac (g : Fabric) (x : V 4) (p : V 3) (q : ℝ) :=
  phaseD (ray (met g)) (x 0) (sp x, p) q

variable {g : Hy Fabric} {g₀ : Fabric} {ν κ : ℝ} {h : Hy Sheet} {h₀ : Sheet}
    {x : Hy (V 4)} {x₀ : V 4} {p : Hy (V 3)} {p₀ : V 3} {q : Hy ℝ} {q₀ : ℝ} {B : Hy ℝ}
    (T : Track g g₀ ν h h₀ κ x x₀ p p₀)

namespace Track

include T

lemma time : Near (𝓝 (x₀ 0)) (x 0) := T.start.apply 0

lemma launch : Near (𝓝 (sp x₀, p₀)) (sp x, p) :=
  (T.start.map_nhds continuous_sp.continuousAt).prodMk T.freq

section

variable (h₁ : Through (met g₀) X (x₀ 0) (sp x₀, p₀) q₀) (hq : Near (𝓝 q₀) q)
include h₁ hq

lemma through : Ev (Through (met g) X (x 0) (sp x, p) q) :=
  (T.time.prodMk (T.launch.prodMk hq)).index_pair.ev
    (T.heat.plus.toLite.eventually_through h₁)

omit hq in
lemma near_flow :
    TendsCAt 1 uf (fun _ => inputs (ray (met g))) (inputs (ray (met g₀)))
      (x₀ 0, (sp x₀, p₀), q₀) :=
  T.heat.plus.full _ h₁

lemma near_ray : Near (𝓝 (ray (met g₀) (x₀ 0) (sp x₀, p₀) q₀))
    (ray (met g) (x 0) (sp x, p) q) :=
  (T.near_flow h₁).near (T.time.prodMk (T.launch.prodMk hq))

lemma near_pos : Near (𝓝 (pos (met g₀) x₀ p₀ q₀)) (pos (met g) x p q) :=
  (hq.prodMk (T.near_ray h₁ hq).fst).map_nhds
    (continuousAt_fst.tx continuousAt_snd)

lemma near_jac : Near (𝓝 (jac g₀ x₀ p₀ q₀)) (jac g x p q) :=
  (tends_phaseD (k := 0) (T.near_flow h₁)).near
    (T.time.prodMk (T.launch.prodMk hq))

end

variable {s : ℝ} (he : Entry g₀ h₀ x₀ p₀ s)
include he

lemma near_phase :
    Near (𝓝 (phase g₀ x₀ p₀ s)) (phase g x p s) :=
  (T.near_ray he.leg (.const _)).map_nhds (f := inPhase s) (by unfold inPhase; fun_prop)

lemma near_variation {w : Hy Phase} {w₀ : Phase} (hw : Near (𝓝 w₀) w) :
    Near (𝓝 (variation g₀ x₀ p₀ s w₀)) (variation g x p s w) :=
  ((T.near_jac he.leg (.const _)).clm_apply hw).map_nhds (f := inPhase s)
    (by unfold inPhase; fun_prop)

variable [Sheet.GentleHighAPI]

lemma entry : Ev (Entry g h x p s) := by
  have near := T.near_phase he
  have ha := T.heat.high.approaches he.high (.const s) near
  have hb := (near.fst.map_nhds continuous_rad.continuousAt).ev_lt (.const _) he.small
  exact ((T.heat.target.and (T.through he.leg (.const _))).and (hb.and ha)).mono
    fun ⟨⟨⟨a, b⟩, c⟩, d, e⟩ => ⟨a, b, c, d, e⟩

lemma highTail (t : Hy ℝ) (ht : Near atBot t) :
    Sheet.HighTail h (gi g) h₀ (gi g₀) κ s (phase g₀ x₀ p₀ s) s (phase g x p s) t :=
  T.heat.high.tail he.high (.const s) (T.near_phase he) ht

end Track

/-! ## Comparing growth in launch and endpoint units -/

lemma phaseNorm_pos {x : V 4} {w : Phase} (hx : 0 < rad x) (hw : w ≠ 0) :
    0 < phaseNorm x w := by
  rcases eq_or_ne w.1 0 with h|h
  · have : w.2 ≠ 0 := fun e => hw (Prod.ext h e)
    unfold phaseNorm
    positivity
  · unfold phaseNorm; positivity

lemma phaseNorm_smul (x : V 4) (w : Phase) (a : ℝ) :
    phaseNorm x (a • w) = |a| * phaseNorm x w := by
  simp only [phaseNorm, Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs,
    mul_add, mul_div_assoc, mul_assoc]

lemma near_phaseNorm (hx : Near (𝓝 x₀) x) (hne : 0 < rad x₀)
    {w : Hy Phase} {w₀ : Phase} (hw : Near (𝓝 w₀) w) :
    Near (𝓝 (phaseNorm x₀ w₀)) (phaseNorm x w) :=
  have hr := hx.map_nhds continuous_rad.continuousAt
  (hw.fst.norm.div hr hne.ne').add (hw.snd.norm.mul hr)

lemma age_nonneg (x : V 4) (q : ℝ) : 0 ≤ age x q :=
  log_nonneg (le_add_of_nonneg_right (div_nonneg (abs_nonneg _) (rad_nonneg _)))

lemma Heat.cost (H : Heat g g₀ ν h h₀ κ) (hb : Near atTop B)
    (x : Hy (V 4)) (q : Hy ℝ) : Ev (B ≤ cost B ν x q) :=
  (near_atTop.mp hb 0).mono fun hb =>
    le_mul_of_one_le_right hb (one_le_exp_iff.mpr (mul_nonneg
      ((mul_pos (by norm_num) H.pos).le.trans H.margin) (age_nonneg _ _)))

/-- Billing anything limited by a positive-standard unit. -/
lemma pay {a b : Hy ℝ} {a₀ b₀ : ℝ} (hb : Near atTop B)
    (ha : Near (𝓝 a₀) a) (hc : Near (𝓝 b₀) b) (hp : 0 < b₀) : Ev (a ≤ B * b) := by
  let k := a₀ / b₀ + 1
  have h := (ha.div hc hp.ne').ev_lt (.const k) (lt_add_one _)
  exact ((h.and (near_atTop.mp hb k)).and (hc.ev_pos hp)).mono fun ⟨⟨h, hk⟩, hp⟩ =>
    (div_le_iff₀ hp).mp (h.le.trans hk)

lemma normalize {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {P : Hy (E → Prop)}
    (zero : Ev (P 0))
    (smul : Ev (∀ a : ℝ, 0 < a → ∀ v, P v → P (a • v)))
    (at_unit : ∀ (v : Hy E) (v₀ : E), Near (𝓝 v₀) v → v₀ ≠ 0 → Ev (P v)) :
    Ev (∀ v, P v) := by
  refine ev_forall.mpr fun v => ?_
  by_cases hz : Ev (v = 0)
  · exact (zero.and hz).mono fun ⟨h, e⟩ => e.symm ▸ h
  have hp := (ev_not.mpr hz).mono fun h => norm_pos_iff.mpr h
  let w : Hy E := ‖v‖⁻¹ • v
  have hw : Ev (‖w‖ = 1) := hp.mono fun hp => by
    dsimp only [w]
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hp).le, inv_mul_cancel₀ hp.ne']
  obtain ⟨w₀, h⟩ := exists_near_of_norm_le (hw.mono fun h => h.le)
  have hu : 0 < ‖w₀‖ := (h.norm.eq_of_const hw).symm ▸ zero_lt_one
  exact ((hp.and smul).and (at_unit w w₀ h (norm_pos_iff.mp hu))).mono
    fun ⟨⟨hp, hs⟩, ha⟩ => by simpa only [w, smul_inv_smul₀ hp.ne'] using hs _ hp _ ha

lemma bounds_of
    (lower : Ev (rad x + |q - x 0| ≤ B * rad (pos (met g) x p q)))
    (upper : Ev (rad (pos (met g) x p q) ≤ B * (rad x + |q - x 0|)))
    (flow : ∀ (w : Hy Phase) (w₀ : Phase), Near (𝓝 w₀) w → w₀ ≠ 0 →
      Ev (phaseNorm (pos (met g) x p q) (jac g x p q w) ≤
        cost B ν x q * phaseNorm x w)) :
    Ev (Bounds B ν (met g) x p q) := by
  have hflow : Ev (∀ w, phaseNorm (pos (met g) x p q) (jac g x p q w) ≤
      cost B ν x q * phaseNorm x w) := by
    refine normalize (.of_forall (by simp [phaseNorm])) (.of_forall ?_) flow
    intro i a _ w hw
    rw [map_smul, phaseNorm_smul, phaseNorm_smul, mul_left_comm (cost ..)]
    exact mul_le_mul_of_nonneg_left hw (abs_nonneg _)
  exact (lower.and (upper.and hflow)).mono fun ⟨a, b, c⟩ => ⟨a, b, c⟩

lemma lens_of
    (lens : ∀ (w : Hy (V 3)) (w₀ : V 3), Near (𝓝 w₀) w → w₀ ≠ 0 → Ev (p ⬝ᵥ w = 0) →
      Ev (rad x * ‖w‖ * min 1 (age x q) ≤
        cost B ν x q * (‖(jac g x p q (0, w)).1‖ / rad (pos (met g) x p q)))) :
    Ev (Flight.Lens B ν (met g) x p q) := by
  unfold Flight.Lens
  refine normalize (.of_forall (by simp [Prod.mk_zero_zero])) (.of_forall ?_)
    (fun w w₀ hw hn => ev_imp.mpr (lens w w₀ hw hn))
  intro i a ha w hw he
  rw [dotProduct_smul] at he
  rw [show (0, a • w) = a • ((0:V 3), w) by simp, map_smul, Prod.smul_fst, norm_smul,
    norm_smul, mul_div_assoc, mul_left_comm (rad x), mul_assoc, mul_left_comm (cost ..)]
  exact mul_le_mul_of_nonneg_left (hw ((smul_eq_zero.mp he).resolve_left ha.ne'))
    (norm_nonneg _)

/-! ## Billing at finite time -/

namespace Track

variable (hb : Near atTop B)
    (ht : Through (met g₀) X (x₀ 0) (sp x₀, p₀) q₀) (hq : Near (𝓝 q₀) q)
include T hb ht hq

lemma bounds_finite : Ev (Bounds B ν (met g) x p q) := by
  have hx : 0 < rad x₀ := rad_pos_iff.mpr (by simpa using ht.start)
  have hy : 0 < rad (pos (met g₀) x₀ p₀ q₀) := rad_pos_iff.mpr ht.finish
  have near := T.near_pos ht hq
  have hr := near.map_nhds continuous_rad.continuousAt
  have hs : Near (𝓝 (rad x₀ + |q₀ - x₀ 0|)) (rad x + |q - x 0|) :=
    (T.start.map_nhds continuous_rad.continuousAt).add
      ((hq.sub T.time).map_nhds continuous_abs.continuousAt)
  refine bounds_of (pay hb hs hr hy) (pay hb hr hs (by positivity)) ?_
  intro w w₀ hw hn
  have hw' := near_phaseNorm T.start hx hw
  have hn' := phaseNorm_pos hx hn
  have hp := pay hb (near_phaseNorm near hy ((T.near_jac ht hq).clm_apply hw)) hw' hn'
  exact ((hp.and (T.heat.cost hb x q)).and (hw'.ev_pos hn')).mono
    fun ⟨⟨h, c⟩, h'⟩ => h.trans (mul_le_mul_of_nonneg_right c h'.le)

lemma lens_finite [LensAPI]
    (hl : Geometry.Lens (met g₀) (x₀ 0) (sp x₀, p₀) q₀ ∨ x₀ 0 = q₀) :
    Ev (Flight.Lens B ν (met g) x p q) := by
  have hx : 0 < rad x₀ := rad_pos_iff.mpr (by simpa using ht.start)
  have hy : 0 < rad (pos (met g₀) x₀ p₀ q₀) := rad_pos_iff.mpr ht.finish
  obtain ⟨C, _, h⟩ := T.heat.plus.toWeak.lens_bound ht hl T.time.tendsto T.launch.tendsto hq.tendsto
  have hr := (T.near_pos ht hq).map_nhds continuous_rad.continuousAt
  have hB := pay hb ((Near.const C).mul hr) (.const 1) zero_lt_one
  unfold Ev
  filter_upwards [h, hr.ev_pos hy, (T.start.map_nhds continuous_rad.continuousAt).ev_pos hx,
    hB, T.heat.cost hb x q] with i hi hy hx hB hc w hw
  rw [mul_one] at hB
  have ha : age x q ≤ |q - x 0| / rad x := by
    unfold age
    exact (log_le_sub_one_of_pos (by positivity)).trans_eq (by abel)
  calc
    _ ≤ rad x * ‖w‖ * (|q - x 0| / rad x) :=
      mul_le_mul_of_nonneg_left ((min_le_right _ _).trans ha) (by positivity)
    _ = |q - x 0| * ‖w‖ := by rw [mul_right_comm, mul_div_cancel₀ _ hx.ne']
    _ ≤ _ := (hi w hw).trans (by
      rw [← mul_div_assoc, le_div_iff₀ hy, mul_right_comm]
      exact mul_le_mul_of_nonneg_right (hB.trans hc) (norm_nonneg _))

end Track

end

section

open Cal Cyl Geometry Geometry.Sector Bichar _root_.Set _root_.Filter Real Ultra
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise FastInstances

section
open Ultra.Extensions
variable {g : Hy Fabric} {g₀ : Fabric} {ν κ : ℝ} {h : Hy Sheet} {h₀ : Sheet}
    {x : Hy (V 4)} {x₀ : V 4} {p : Hy (V 3)} {p₀ : V 3} {q : Hy ℝ} {q₀ : ℝ} {B : Hy ℝ}
    (T : Track g g₀ ν h h₀ κ x x₀ p p₀)

/-! ## Long flights to the past

Bring the chamber tail estimates back to physical coordinates.
We charge a rate of `2*κ` for flow derivative growth in the chamber
and for inverting the spatial projection on vertical variations
in the focused case (more than enough for the latter).
Compare to `ν` via log age. Measure in endpoint phase units:
the shrinking factor (large, to the past) cancels while passing
between these units and chamber units.
-/

lemma core_size {y : V 4} (hy : y ∈ core) :
    rad y / -(y 0) ∈ Icc (1:ℝ) 2 := by
  obtain ⟨z, hz, rfl⟩ := hy
  have h := exp_pos (-(z 0))
  rw [inside_place (bay_in hz), tx_zero, qTime, neg_neg,
    ← mul_neg_one (exp _), tx_smul, rad_smul, abs_of_pos h,
    mul_div_cancel_left₀ _ h.ne', rad_tx]
  constructor
  · exact le_sqrt_of_sq_le (by nlinarith only [sq_nonneg (rad (sp z))])
  · have h : rad (sp z) < 0.114 := hz
    exact sqrt_le_iff.mpr ⟨by norm_num, by nlinarith only [rad_nonneg (sp z), h]⟩

lemma near_span {t : Hy ℝ} (ht : Near atBot t) (hx : Near (𝓝 x₀) x) :
    Near (𝓝 1) ((rad x + |qTime t - x 0|) / exp (-t)) := by
  have hy := ht.map tendsto_neg_atBot_atTop |>.map tendsto_exp_atTop
  have h : Near (𝓝 (-1 - (0:ℝ))) (-1 - x 0 / exp (-t)) :=
    (Near.const _).sub ((hx.apply 0).tendsto.div_atTop hy.tendsto)
  have h' : Near (𝓝 (0 + |(-1 - (0:ℝ))|))
      (rad x / exp (-t) + |-1 - x 0 / exp (-t)|) :=
    Near.add ((hx.map_nhds continuous_rad.continuousAt).tendsto.div_atTop hy.tendsto)
      (h.map_nhds continuous_abs.continuousAt)
  rw [sub_zero, abs_neg, abs_one, zero_add] at h'
  refine h'.congr (.of_forall ?_)
  intro i
  rw [add_div, ← abs_of_pos (exp_pos (-t)), ← abs_div]
  simp only [abs_of_pos (exp_pos _), qTime, sub_div, neg_div, div_self (exp_pos _).ne']

lemma age_le {t : Hy ℝ} (ht : Near atBot t) (hx : Near (𝓝 x₀) x)
    (hr : 0 < rad x₀) :
    Ev (-t ≤ 2 * age x (qTime t)) := by
  have h := near_span ht hx
  have hx := hx.map_nhds continuous_rad.continuousAt
  have he : Near (𝓝 (log 1 - log (rad x₀))) (age x (qTime t) + t) := by
    refine Near.congr (Near.sub (h.tendsto.log one_ne_zero)
      (hx.tendsto.log hr.ne')) ?_
    refine (hx.ev_pos hr).mono fun hp => ?_
    have hne : (rad x + |qTime t - x 0|) ≠ 0 := by positivity
    rw [log_div hne (exp_pos _).ne', log_exp, age,
      show 1 + |qTime t - x 0| / rad x = (rad x + |qTime t - x 0|) / rad x by
        rw [add_div, div_self hp.ne'],
      log_div hne hp.ne']
    abel
  let k := log 1 - log (rad x₀) - 1
  exact ((ht.ev (eventually_le_atBot (2*k))).and
    ((Near.const k).ev_lt he (sub_lt_self _ zero_lt_one))).mono
      fun ⟨h, h'⟩ => by linarith only [h, h']

namespace Track

variable [ChangeAPI] [Sheet.GentleHighAPI] {s : ℝ} {t : Hy ℝ}
    (he : Entry g₀ h₀ x₀ p₀ s)
    (hb : Near atTop B) (ht : Near atBot t)

include he

omit [ChangeAPI] [Sheet.GentleHighAPI] in
lemma rad_pos : 0 < rad x₀ :=
  rad_pos_iff.mpr (by simpa using he.leg.start)

include T ht

lemma near_size :
    ∃ k > 0, Near (𝓝 k) (rad (pos (met g) x p (qTime t)) / exp (-t)) := by
  have h : Ev (rad (pos (met g) x p (qTime t)) / exp (-t) ∈ Icc (1:ℝ) 2) :=
    ((T.entry he).and (ht.ev (eventually_le_atBot s))).mono
      fun ⟨e, h⟩ => by simpa [pos, qTime] using core_size (e.position h)
  obtain ⟨k, hk, h⟩ := isCompact_Icc.exists_near h
  exact ⟨k, zero_lt_one.trans_le hk.1, h⟩

include hb in
omit [ChangeAPI] [Sheet.GentleHighAPI] in
lemma cost_late {a : ℝ} (ha : 0 < a) (ha' : a ≤ 2 * κ) :
    Ev (B * exp (a * -t) ≤ cost B ν x (qTime t)) := by
  have h := age_le ht T.start (rad_pos he)
  refine (h.and (near_atTop.mp hb 0)).mono fun ⟨h, hb⟩ =>
    mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hb
  exact (mul_le_mul_of_nonneg_left h ha.le).trans
    (by rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith only [ha', T.heat.margin]) (age_nonneg _ _))

lemma decay {w : Hy Phase} {w₀ : Phase} (hw : Near (𝓝 w₀) w) :
    Near (𝓝 0) (phaseNorm (pos (met g) x p (qTime t)) (jac g x p (qTime t) w) /
      exp (2*κ*(-t))) := by
  let J : Hy (Phase →L[ℝ] Phase) := phaseD (ray (gi g)) s (phase g x p s) t
  have h : Near (𝓝 0) (exp (2*κ*t) • J) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _)] using!
      (T.highTail he t ht).jac.tendsto
  have hz : Near (𝓝 0) (exp (2*κ*t) • J (variation g x p s w)) :=
    h.clm_apply (T.near_variation he hw)
  obtain ⟨k, hk, hk'⟩ := T.near_size he ht
  have hm := (hz.fst.norm.div hk' hk.ne').add (hz.snd.norm.mul hk')
  rw [Prod.fst_zero, Prod.snd_zero, norm_zero, zero_div, zero_mul, add_zero] at hm
  refine hm.congr (((T.entry he).and (ht.ev (eventually_le_atBot s))).mono
    fun ⟨e, h⟩ => ?_)
  rw [jac, e.jac h, phaseNorm, resize, Prod.smul_fst, Prod.smul_snd]
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  rw [mul_neg, exp_neg (2 * κ * t)]
  dsimp only [J]
  rw [exp_neg t]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv, add_mul]
  ac_rfl

include hb

lemma bounds_late : Ev (Bounds B ν (met g) x p (qTime t)) := by
  obtain ⟨k, hk, hy⟩ := T.near_size he ht
  have hx := near_span ht T.start
  refine bounds_of ?_ ?_ ?_
  · exact (pay hb hx hy hk).mono fun h => by
      rwa [← mul_div_assoc, div_le_div_iff_of_pos_right (exp_pos _)] at h
  · exact (pay hb hy hx zero_lt_one).mono fun h => by
      rwa [← mul_div_assoc, div_le_div_iff_of_pos_right (exp_pos _)] at h
  intro w w₀ hw hn
  have hk := T.heat.pos
  have h := near_phaseNorm T.start (rad_pos he) hw
  have hp := phaseNorm_pos (rad_pos he) hn
  refine (((pay hb (T.decay he ht hw) h hp).and (h.ev_pos hp)).and
    (T.cost_late he hb ht (by positivity) le_rfl)).mono fun ⟨⟨h, hp⟩, hc⟩ => ?_
  rw [div_le_iff₀ (exp_pos _), mul_right_comm] at h
  exact h.trans (mul_le_mul_of_nonneg_right hc hp.le)

lemma lens_late (hf : Focus g₀ h₀ x₀ p₀ s) :
    Ev (Flight.Lens B ν (met g) x p (qTime t)) := by
  refine lens_of fun w w₀ hw hn hd => ?_
  have hd₀ : p₀ ⬝ᵥ w₀ = 0 :=
    ((T.freq.prodMk hw).map_nhds
      (continuous_fst.dotProduct continuous_snd).continuousAt).eq_of_const hd
  have hw' := T.near_variation he ((Near.const 0).prodMk hw)
  have hl := (T.highTail he t ht).slow hw'
    (fun h => hn (hf.rank _ hd₀ h))
  obtain ⟨k, hk, hy⟩ := T.near_size he ht
  have hp := pay hb
    (((T.start.map_nhds continuous_rad.continuousAt).mul hw.norm).mul hy)
    (.const 1) zero_lt_one
  have hc := T.cost_late he hb ht (mul_pos (by norm_num) T.heat.pos)
    (mul_le_mul_of_nonneg_right (show (0.001:ℝ) ≤ 2 by norm_num) T.heat.pos.le)
  filter_upwards [T.entry he, ht.ev (eventually_le_atBot s), hp, hy.ev_pos hk,
    near_atTop.mp hl 1, near_atTop.mp hb 0, hc] with i e ht hp hy hl hb hc
  refine (mul_le_of_le_one_right (mul_nonneg (rad_nonneg _) (norm_nonneg _))
    (min_le_left ..)).trans ?_
  rw [jac, e.jac ht, resize, norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _),
    mul_comm (exp _), ← div_div_eq_mul_div, ← mul_div_assoc, le_div_iff₀ hy]
  exact hp.trans ((mul_le_mul_of_nonneg_left hl hb).trans (by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)))

end Track

/-! ## Putting the finite and late bills together -/

variable {r : ℝ}

lemma Heat.gate (H : Heat g g₀ ν h h₀ κ) (hr : r ∈ Icc 0.182 0.203) : Ev (Gate r g) :=
  H.target.mono fun ⟨a, b⟩ => a.gate b hr

namespace Track

include T

variable [LensAPI] (hb : Near atTop B) (hr : r ∈ Icc 0.182 0.203)

section Past

variable [ChangeAPI] [Sheet.GentleHighAPI] {s : ℝ} (he : Entry g₀ h₀ x₀ p₀ s)
include hb he

lemma past_cases (hq : Ev (q ≤ x 0)) :
    Ev (Bounds B ν (met g) x p q) ∧
    (Focus g₀ h₀ x₀ p₀ s → Ev (Flight.Lens B ν (met g) x p q)) := by
  by_cases hlo : ∃ lo : ℝ, Ev (lo ≤ q)
  · obtain ⟨lo, hlo⟩ := hlo
    obtain ⟨q₀, -, hq'⟩ := (isCompact_Icc (a := lo) (b := x₀ 0+1)).exists_near (x := q)
      (hlo.and ((hq.and (T.time.ev (eventually_le_nhds (lt_add_one _)))).mono
        fun ⟨h, h'⟩ => h.trans h'))
    have hu := hq'.le T.time hq
    have ht := he.past hu
    exact ⟨T.bounds_finite hb ht hq', fun hf =>
      T.lens_finite hb ht hq' (hu.lt_or_eq.imp (hf.lens _) Eq.symm)⟩
  have hlo (a : ℝ) : Ev (q < a) :=
    (ev_not.mpr (fun h => hlo ⟨a, h⟩)).mono fun h => not_le.mp h
  have hq' : Near atBot q := tendsto_atBot.mpr fun a => (hlo a).mono fun h => h.le
  let t : Hy ℝ := -log (-q)
  have ht : Near atBot t :=
    ((hq'.map tendsto_neg_atBot_atTop).map tendsto_log_atTop).map tendsto_neg_atTop_atBot
  have hqt : Ev (qTime t = q) := (hlo 0).mono fun h => qTime_neg_log h
  exact ⟨((T.bounds_late he hb ht).and hqt).mono fun ⟨h, h'⟩ => h' ▸ h,
    fun hf => ((T.lens_late he hb ht hf).and hqt).mono fun ⟨h, h'⟩ => h' ▸ h⟩

include hr

lemma past (hx : x₀ ∈ before r) :
    Ev (Good (cut r) B ν (met g) .past x p) := by
  have hh : Ev (∀ q ≤ x 0, Bounds B ν (met g) x p q) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hq => (T.past_cases hb he hq).1
  refine (((T.entry he).and (T.heat.gate hr)).and
    ((T.start.open isOpen_before hx).and hh)).mono fun ⟨⟨e, H⟩, hx, hh⟩ => ?_
  exact
    { past := fun _ q hq =>
        ⟨by simpa, H.past (e.past hq) hq (by simpa using before_subset hx)⟩
      future := nofun
      bounds := fun q hq => hh q (by simpa using hq.1) }

lemma past_focused (hx : x₀ ∈ before r) (hf : Focus g₀ h₀ x₀ p₀ s) :
    Ev (Flight.Cone (cut r) B ν (met g) .past x p) := by
  have hh : Ev (∀ q ≤ x 0, Flight.Lens B ν (met g) x p q) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hq => (T.past_cases hb he hq).2 hf
  exact ((T.past hb hr he hx).and hh).mono
    fun ⟨h, hh⟩ => ⟨h, fun q hq => hh q (by simpa using hq.1)⟩

end Past

section Future

variable [Sector.API] (he : Exit g₀ r (x₀ 0) (sp x₀, p₀))
include hr he

omit [LensAPI] in
lemma future_limit (hq : Ev (Segment (cut r) (met g) .future x p q)) :
    ∃ q₀, x₀ 0 ≤ q₀ ∧ Through (met g₀) (stage r) (x₀ 0) (sp x₀, p₀) q₀ ∧ Near (𝓝 q₀) q := by
  obtain ⟨q₀, h1, h2, h3, -⟩ := (transfer_exit (T.heat.gate hr)
    (T.heat.base.gate T.heat.live hr) stage_subset T.heat.plus.toLite T.time T.launch he).2.2
      q (hq.mono fun h => ⟨by simpa using h.1, h.2⟩)
  exact ⟨q₀, h1, h2, h3⟩

include hb

omit [LensAPI] in
lemma future : Ev (Good (cut r) B ν (met g) .future x p) := by
  obtain ⟨hx, hu, _⟩ := transfer_exit (T.heat.gate hr)
    (T.heat.base.gate T.heat.live hr) stage_subset T.heat.plus.toLite T.time T.launch he
  have hp := pay hb (hu.sub T.time) (T.start.map_nhds continuous_rad.continuousAt)
    (rad_pos_iff.mpr (by simpa using he.spec.2.1.start.1))
  have hh : Ev (∀ q, Segment (cut r) (met g) .future x p q → Bounds B ν (met g) x p q) := by
    refine ev_forall.mpr fun q => ev_imp.mpr fun hq => ?_
    obtain ⟨_, -, ht, hq'⟩ := T.future_limit hr he hq
    exact T.bounds_finite hb (ht.mono stage_subset) hq'
  refine (hx.and (hp.and hh)).mono fun ⟨h, hp, hh⟩ => ⟨nofun, fun _ => ?_, hh⟩
  exact ⟨_, ⟨by simpa using h.spec.1.le, h.spec.2.1⟩, hp, h.spec.2.2⟩

lemma future_focused
    (hf : ∀ u, x₀ 0 < u → Through (met g₀) (stage r) (x₀ 0) (sp x₀, p₀) u →
      Geometry.Lens (met g₀) (x₀ 0) (sp x₀, p₀) u) :
    Ev (Flight.Cone (cut r) B ν (met g) .future x p) := by
  have hh : Ev (∀ q, Segment (cut r) (met g) .future x p q → Flight.Lens B ν (met g) x p q) := by
    refine ev_forall.mpr fun q => ev_imp.mpr fun hq => ?_
    obtain ⟨_, hu, ht, hq'⟩ := T.future_limit hr he hq
    exact T.lens_finite hb (ht.mono stage_subset) hq' (hu.lt_or_eq.imp_left fun h => hf _ h ht)
  exact ((T.future hb hr he).and hh).mono fun ⟨h, hh⟩ => ⟨h, hh⟩

end Future

end Track

end
/-! ## Shrinking the stop level -/

section

variable {g : Fabric} {c d B ν : ℝ} {a : Half} {x y : V 4} {p v : V 3}

lemma segment_mono {q : ℝ} (h : Segment c (met g) a x p q) (hle : c ≤ d) :
    Segment d (met g) a x p q :=
  ⟨h.1, h.2.mono fun _ hx => ⟨hx.1, hx.2.trans hle⟩⟩

lemma unique_mono (h : Unique d B (met g) a x p y v) (hle : c ≤ d) :
    Unique c B (met g) a x p y v :=
  fun hn he q h₁ h₂ => h hn he q (segment_mono h₁ hle) (segment_mono h₂ hle)

lemma shrink (hg : Cyl.Base g) (hl : Live g)
    (h : Good d B ν (met g) a x p) (hx : lat x ≤ c)
    (hc : c ∈ Icc (cut 0.182) (cut 0.203)) (hle : c ≤ d) :
    Good c B ν (met g) a x p := by
  obtain ⟨r, hr, rfl⟩ := intermediate_value_Icc (by norm_num : (0.182:ℝ) ≤ 0.203)
    (fun _ ht =>
      (contDiffAt_cut (k := 1) (lt_of_lt_of_le (by norm_num) ht.1)).continuousAt.continuousWithinAt)
    hc
  have H := hg.gate hl hr
  refine ⟨?_, ?_, fun q hq => h.bounds q (segment_mono hq hle)⟩
  · intro ha q hq
    have hq' := h.past ha q hq
    exact ⟨hq'.1, H.past (hq'.2.mono (fun _ hx => hx.1)) hq ⟨hq'.2.start.1, by simpa⟩⟩
  · rintro rfl
    obtain ⟨q, ⟨hsg, t⟩, hB, he⟩ := h.future rfl
    have hq : x 0 ≤ q := by simpa using hsg
    have t' := t.mono (W := X) fun _ h => h.1
    have hb : cut r ≤ lat (pos (met g) x p q) := hle.trans he.ge
    rcases hx.lt_or_eq with hx | hx
    · have hex := H.exit t' hq ⟨t'.start, by simpa⟩ hb
      obtain ⟨u, hu, tu, eu⟩ := hex
      have hlast := H.last t' hb tu
      exact ⟨u, ⟨by simpa using hu.le, tu⟩,
        (sub_le_sub_right hlast _).trans hB, eu⟩
    · refine ⟨x 0, ⟨by simp, through_refl t'.lives.start ⟨t'.start, by simpa using! hx.le⟩⟩,
        (sub_le_sub_right hq _).trans hB, ?_⟩
      simpa only [pos, ray_self, tx_sp] using! hx

end

section
variable [SiteCore] {φ : Farm} {r : ℝ} {s : Shell} (H : Header φ r s)
include H

lemma before_min {x : V 4} (hx : x ∈ Sector.tube φ.rho) :
    lat x < cut 0.182 :=
  (tube_before (by norm_num) (H.farm.rho_lt.trans (by norm_num)) hx).2

lemma shrink_cone [HeaderWorld] {c B ν : ℝ} {x : V 4} {p : V 3} {a : Half}
    (h : Flight.Cone (cut r) B ν (met s.f) a x p)
    (hx : TubeStart φ a x p) (hc : c ∈ Icc (cut 0.182) (cut r)) :
    Flight.Cone c B ν (met s.f) a x p :=
  have hle := cut_strictMonoOn.monotoneOn
    ((show (0:ℝ) < 0.182 by norm_num).trans_le (band H).1)
    (by norm_num) (band H).2
  ⟨shrink H.base_f H.live_f h.toGood ((before_min H hx.tube).le.trans hc.1)
    ⟨hc.1, hc.2.trans hle⟩ hc.2,
   fun q hq => h.lens q (segment_mono hq hc.2)⟩

end
/-! ## Actual launches: uniform flights -/

section
variable [SiteCore] [HeaderFace] [HeaderWorld] [HeaderStrong]
    [ChangeAPI] [Sector.API] [LensAPI] [Sheet.GentleHighAPI]

section

variable [Sheet.LabelAPI] {φ : Farm} {r : ℝ} {s : Shell} (H : Header φ r s)
    {x₀ : V 4} {p₀ : V 3} (hs : Sails s r x₀ p₀)
include H hs

lemma flights {t : Hy Shell} (ht : StrongShell φ uf (@t) s)
    {x : Hy (V 4)} {p : Hy (V 3)} (hx : Near (𝓝 x₀) x) (hd : Near (𝓝 (dir p₀)) (dir p))
    (hu : Ev (rad p * rad x = 1))
    {B : Hy ℝ} (hb : Near atTop B) :
    Ev (Flights φ t x p B) := by
  have hr : 0 < rad x₀ := rad_pos_iff.mpr (by simpa using hs.exit.spec.2.1.start.1)
  let p' := (rad x₀)⁻¹ • dir p₀
  have hs' : Sails s r x₀ p' :=
    sails_smul (sails_dir.mpr hs) (inv_pos.mpr hr)
  have hp : Near (𝓝 p') p :=
    (((hx.map_nhds continuous_rad.continuousAt).inv hr.ne').smul hd).congr
      (hu.mono fun h => by rw [← eq_inv_of_mul_eq_one_left h, rad_smul_dir])
  have T : Track t.g s.g (rate φ.θ.S) t.sheet s.sheet s.κ x x₀ p p' :=
    ⟨heat_actual H ht, hx, hp⟩
  obtain ⟨_, he⟩ := sails_entry H hs'
  have hex := hs'.exit.grow_base H.base H.live H.p_pos H.echo (band H).1 (band H).2 le_rfl
  have hcap : (0.203:ℝ) ∈ Icc (0.182:ℝ) 0.203 := by constructor <;> norm_num
  have hx' : x₀ ∈ before 0.203 := by
    simpa using hex.before (H.base.gate H.live hcap)
  have h : Ev (∀ b ≥ B, ∀ a, Good (cut 0.203) b (rate φ.θ.S) (met t.g) a x p) := by
    refine ev_forall.mpr fun b => ev_imp.mpr fun hb' => ?_
    have hb : Near atTop b := tendsto_atTop_mono' _ hb' hb.tendsto
    exact ((T.past hb hcap he hx').and (T.future hb hcap hex)).mono
      fun ⟨hm, hp⟩ a => by cases a <;> assumption
  exact (T.heat.target.and h).mono fun ⟨⟨hg, hl⟩, h⟩ =>
    ⟨fun hc hx hb a => shrink hg hl (h _ hb a) hx hc hc.2⟩

lemma strong_flights {ι : Type} {l : Filter ι} {t : ι → Shell} (ht : StrongShell φ l t s) :
    ∃ B ≥ 1, ∃ u ∈ 𝓝 (x₀, dir p₀), ∀ᶠ i in l,
      ∀ x p, (x, dir p) ∈ u → rad p * rad x = 1 → Flights φ (t i) x p B := by
  obtain ⟨L, _, hle, ht⟩ := ht.coarsen.exists
  have h : ∀ᶠ w in (atTop : Filter ℝ) ×ˢ (L ×ˢ 𝓝 (x₀, dir p₀)),
      ∀ p, dir p = w.2.2.2 → rad p * rad w.2.2.1 = 1 →
        Flights φ (t w.2.1) w.2.2.1 p w.1 := by
    refine eventually_iff_near.mpr fun w hw => ev_forall.mpr fun p =>
      ev_imp.mpr fun hd => ev_imp.mpr fun hu => ?_
    have hx : Near (𝓝 (x₀, dir p₀)) w.2.2 := hw.tendsto.snd.snd
    exact flights H hs (ht.reindex hw.tendsto.snd.fst) hx.fst
      (hx.snd.congr (hd.mono fun h => h.symm)) hu hw.tendsto.fst
  obtain ⟨B, hB, h⟩ := ((eventually_ge_atTop 1).and h.curry).exists
  obtain ⟨U, hU, V, hV, h⟩ := mem_prod_iff.mp h
  exact ⟨B, hB, V, hV, mem_of_superset (hle hU) fun i hi x p hv =>
    h (a := (i, x, dir p)) ⟨hi, hv⟩ p rfl⟩

end
end

/-! ## Fake launches -/

variable {φ : Farm} {r : ℝ} {s : Shell} {a : Half}
    {x₀ : V 4} {p₀ : V 3} {x : Hy (V 4)} {p : Hy (V 3)}

lemma unit_ne (hu : rad p₀ * rad x₀ = 1) : p₀ ≠ 0 :=
  fun he => by simp [he] at hu

lemma allowed (h : TubeStart φ .future x₀ p₀) :
    Allowed φ.rho φ.ok (x₀ 0) (sp x₀, p₀) :=
  ⟨by simpa using h.tube, unit_ne h.unit, by simpa using h.sector rfl⟩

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

lemma cone_at [HeaderWorld] [HeaderStrong] [Sector.API] [LensAPI] [ChangeAPI]
    [Sheet.BasinAPI] [Sheet.LabelAPI] [Sheet.GentleHighAPI]
    {t : Hy Shell} (ht : StrongShell φ uf (@t) s) {B : Hy ℝ} (hb : Near atTop B)
    (hx : Near (𝓝 x₀) x) (hx₀ : x₀ ∈ X) (h : Ev (TubeStart φ a x p)) :
    Ev (Flight.Cone (cut r) B (rate φ.θ.S) (met t.f) a x p) := by
  obtain ⟨p₀, hp, h₀⟩ := limit_start H hx hx₀ h
  have T : Track t.f s.f (rate φ.θ.S) t.sheet s.sheet s.κ x x₀ p p₀ :=
    ⟨heat_fake H ht, hx, hp⟩
  have hc := tube_core H.farm.rho_lt h₀.tube
  have hn := unit_ne h₀.unit
  cases a
  · exact T.past_focused hb (band H) (fake_entry H hc hn)
      (bay_before H hc) (fake_focus H h₀.tube hn)
  · exact T.future_focused hb (band H) (H.front.cone.exit (allowed h₀))
      (fun _ => H.front.cone.lens (allowed h₀))

end

/-!
# Arrival uniqueness and the flight envelope

On the fake geometry we finish proving emitter uniqueness, comparing
nearby emission points linked by a chronological interval. In the
nontrivial case with macroscopic future flight, qualitative cone
injectivity in the limit first rules out two macroscopically distinct
directions; then a local arrival reading is strictly monotone. We also
pass from pointed estimates to uniform-in-scale estimates.

This delivers `Rig.Flight.EnvelopeAPI`.
-/

open Cal Cyl Geometry Geometry.Sector Bichar _root_.Set _root_.Filter Ultra
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise FastInstances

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

/-! ## Arrival reading

Compare two launches arriving at a receiver. Vary one launch position,
shooting so as to reach not the receiver itself but a line through it.
Demanding a hit along the line loses one scalar equation, as expected:
the magnitude of launch frequency does not affect arrival. Thus we can
store the arrival reading (where along the line we hit) in the deviation
of launch frequency from normalized.

The line direction is chosen so that the arrival reading has positive
derivative in timelike directions, by contact. -/

def reading (x : V 4) (p : V 3) := rad p - (rad x)⁻¹

lemma reading_zero {x : V 4} {p : V 3} (hu : rad p * rad x = 1) : reading x p = 0 :=
  sub_eq_zero.mpr (eq_inv_of_mul_eq_one_left hu)

/-- Shooting residual, for target `a` and line direction `d`. -/
def miss (g : Met) (q : ℝ) (a d : V 3) (z : V 4 × V 3) :=
  (ray g (z.1 0) (sp z.1, z.2) q).1 - (reading z.1 z.2 • d + a)

section

variable {g : Met} {q : ℝ} {a d : V 3} {x : V 4} {p : V 3}

lemma hit (hu : rad p * rad x = 1) (he : (ray g (x 0) (sp x, p) q).1 = a) :
    miss g q a d (x, p) = 0 := by simp [miss, reading_zero hu, he]

lemma invertible (hl : Lives g (x 0) (sp x, p) q)
    (hf : Geometry.Lens g (x 0) (sp x, p) q)
    (hd : 0 < (ray g (x 0) (sp x, p) q).2 ⬝ᵥ d) :
    (fderiv ℝ (fun u => miss g q a d (x, u)) p).IsInvertible := by
  have hp : p ≠ 0 := hl.start.2
  have h := (((phaseD_deriv hl.cd1).comp p (f := fun u => (sp x, u))
    ((hasFDerivAt_const ..).prodMk (hasFDerivAt_id _))).fst).sub
      ((((differentiableAt_rad hp).hasFDerivAt.sub_const (rad x)⁻¹).smul_const d).add_const a)
  apply invertible_of_injective
  rw [injective_iff_map_eq_zero]
  intro v hv
  change HasFDerivAt (fun u => miss g q a d (x, u)) _ p at h
  rw [h.fderiv] at hv
  change (phaseD (ray g) (x 0) (sp x, p) q (0, v)).1 - (fderiv ℝ rad p v • d) = 0 at hv
  rw [sub_eq_zero] at hv
  have ht := hl.taut_ray (0, v)
  simp only [taut, hv, dotProduct_smul, dotProduct_zero, smul_eq_mul] at ht
  have hz := (mul_eq_zero.mp ht).resolve_right hd.ne'
  rw [hz, zero_smul] at hv
  rw [fderiv_rad hp] at hz
  exact hf v (by rw [← rad_smul_dir p, smul_dotProduct, hz, smul_zero]) hv

lemma strict {P : V 4 → V 3} (hx : x ∈ X)
    (hl : Lives g (x 0) (sp x, P x) q)
    (hd : 0 < (ray g (x 0) (sp x, P x) q).2 ⬝ᵥ d)
    (hp : DifferentiableAt ℝ P x)
    (he : ∀ᶠ y in 𝓝 x, miss g q a d (y, P y) = 0) :
    let f := fun y => reading y (P y)
    DifferentiableAt ℝ f x ∧
      ∀ v, (Lor.ofSlice g).time x v → 0 < fderiv ℝ f x v := by
  intro f
  have hn : P x ≠ 0 := hl.start.2
  have hf : DifferentiableAt ℝ f x :=
    ((differentiableAt_rad hn).comp x hp).sub
      ((differentiableAt_rad hx).inv (rad_pos_iff.mpr hx).ne')
  refine ⟨hf, fun v hv => ?_⟩
  obtain ⟨c, rfl, hc⟩ := exists_curve x v
  have hds : HasDerivAt (fun t => c t 0) (v 0) 0 :=
    hasDerivAt_pi.mp hc _
  have ht := hl.contact_curve (g := g) hds
    (hc.sp.prodMk (hp.hasFDerivAt.comp_hasDerivAt _ hc)) (hasDerivAt_const _ q)
      ((hasDerivAt_const _ q).tx (((hf.hasFDerivAt.comp_hasDerivAt _ hc).smul_const d).add_const a)
        |>.congr_of_eventuallyEq ((hc.continuousAt.eventually he).mono fun _ h =>
          congrArg (tx q) (sub_eq_zero.mp h)))
  simp only [cov, Function.comp_apply, tx_sp, dot_tx_zero, sp_wav,
    dotProduct_smul, smul_eq_mul] at ht
  have hs : Sliced (g (c 0)) := by simpa using hl.start.1.sliced
  have hw := wav_spec hs hn
  exact (mul_pos_iff_of_pos_right hd).mp
    (ht.symm ▸ hs.good.mono_dot_pos (hw.mono hs) hw.ne hv)

end

section

abbrev receive (g : Fabric) (q : ℝ) (x : V 4) (p : V 3) :=
  ray (met g) (x 0) (sp x, p) q

variable {g : Hy Fabric} {g₀ : Fabric} {ν κ : ℝ} {h : Hy Sheet} {h₀ : Sheet}
    {x x' : Hy (V 4)} {x₀ : V 4} {p p' : Hy (V 3)} {p₀ : V 3}
    {q : Hy ℝ} {q₀ : ℝ}
    (T : Track g g₀ ν h h₀ κ x x₀ p p₀)
    (ht : Through (met g₀) X (x₀ 0) (sp x₀, p₀) q₀)
    (hq : Near (𝓝 q₀) q)
include T ht hq

lemma tendsMiss (d : V 3) :
    TendsCAt 1 uf (fun _ => miss (met g) q (receive g q x p).1 d)
      (miss (met g₀) q₀ (receive g₀ q₀ x₀ p₀).1 d) (x₀, p₀) := by
  have hx : x₀ ≠ 0 := by simpa using ht.start
  have hp : p₀ ≠ 0 := ht.lives.start.2
  have hread : ContDiffAt ℝ 1 (fun z => reading z.1 z.2) (x₀, p₀) :=
    ((contDiffAt_rad hp).comp (x₀, p₀) contDiffAt_snd).sub
      (((contDiffAt_rad hx).inv (rad_pos_iff.mpr hx).ne').comp (x₀, p₀) contDiffAt_fst)
  have hs : ContDiffAt ℝ 1 (fun z => (z.1 0, (sp z.1, z.2))) (x₀, p₀) :=
    ContDiffAt.prodMk (by fun_prop) (contDiffAt_fst.sp.prodMk contDiffAt_snd)
  have hev := ((hs.tendsCAt.fst.prodMk (hs.tendsCAt.snd.prodMk (tendsCAt_const hq.tendsto))).andThen
    (T.near_flow ht)).fst
  exact hev.sub ((hread.tendsCAt.smul tendsCAt_fixed).add
    (tendsCAt_const (T.near_ray ht hq).fst.tendsto))

def ready (g : Fabric) (P : V 4 → V 3) (q : ℝ) (d : V 3) (y : V 4) :=
  y ∈ X ∧ Lives (met g) (y 0) (sp y, P y) q ∧ 0 < (receive g q y (P y)).2 ⬝ᵥ d

lemma approach {P : Hy (V 4 → V 3)} {P₀ : V 4 → V 3}
    (hP : TendsCAt 1 uf (@P) P₀ x₀) (he : P₀ x₀ = p₀)
    {d : V 3} (hd : 0 < (receive g₀ q₀ x₀ p₀).2 ⬝ᵥ d) :
    ∀ᶠ z in uf ×ˢ 𝓝 x₀, ready (@g z.1) (@P z.1) (@q z.1) d z.2 := by
  refine (eventually_prod_near (ready g P q d)).mpr fun y hy => ?_
  have T' : Track g g₀ ν h h₀ κ y x₀ (P y) p₀ := ⟨T.heat, hy, he ▸ hP.near hy⟩
  have hq' := ((T'.near_ray ht hq).snd.tendsto.dotProduct tendsto_const_nhds).eventually
    (eventually_gt_nhds hd)
  change Ev (0 < (receive g q y (P y)).2 ⬝ᵥ d) at hq'
  exact ((T'.through ht hq).and hq').mono fun ⟨h, hq⟩ => ⟨by simpa using h.start, h.lives, hq⟩

lemma arrival [Lor.PathTheory] (hu : rad p₀ * rad x₀ = 1)
    (hf : Geometry.Lens (met g₀) (x₀ 0) (sp x₀, p₀) q₀)
    (hx' : Near (𝓝 x₀) x') (hp' : Near (𝓝 p₀) p') :
    Ev (rad p * rad x = 1 → rad p' * rad x' = 1 →
      pos (met g) x p q = pos (met g) x' p' q →
      x = x' ∨ (Lor.ofSlice (met g)).Chron X x x' → x = x' ∧ p = p') := by
  let d := (receive g₀ q₀ x₀ p₀).2
  have hd : 0 < (receive g₀ q₀ x₀ p₀).2 ⬝ᵥ d := by
    change 0 < d ⬝ᵥ d
    rw [← rad_sq]
    exact pow_pos (rad_pos_iff.mpr ht.lives.finish.2) _
  obtain ⟨P, P₀, hP, he, hroot, -, huniq, -⟩ := (tendsMiss T ht hq d).exists_implicit
    le_rfl (hit hu rfl) (invertible ht.lives hf hd)
  have hr := approach T ht hq hP he hd
  obtain ⟨W, hW, U, hU, hbox⟩ := eventually_prod_iff.mp
    (hr.and ((hP.eventually_contDiffAt le_rfl (by decide)).and hroot))
  have hW : Ev (W inferInstance) := hW
  have hc := shrink_chron T.heat.plus.toLite.toBaseLimit T.start hx'
    (by simpa using ht.start) (interior_mem_nhds.mpr (show {y | U y} ∈ 𝓝 x₀ from hU))
  have hs := (T.start.prodMk T.freq).index_pair.ev huniq
  have hs' := (hx'.prodMk hp').index_pair.ev huniq
  refine (hc.and (hs.and (hs'.and hW))).mono ?_
  rintro i ⟨hc, hs, hs', hw⟩ hu hu' hpos
  have hpos' : (receive g q x' p').1 = (receive g q x p).1 := by
    simpa [pos] using congrArg sp hpos.symm
  have hs : p = P i x := hs (hit hu rfl)
  have hs' : p' = P i x' := hs' (hit hu' hpos')
  rintro (h|h)
  · exact ⟨h, by rw [hs, hs', h]⟩
  · have hg : reading x (P i x) < reading x' (P i x') := by
      rw [← sub_pos]
      refine lt_of_eq_of_lt (zero_mul _).symm (gain (f := fun z => reading z (P i z))
        le_rfl (fun z hz => ?_) (hc h))
      obtain ⟨⟨hz', hl, hd⟩, hp, _⟩ := hbox hw (interior_subset hz)
      simp only [zero_mul]
      exact strict (a := (receive g q x p).1) hz' hl hd (hp.differentiableAt one_ne_zero)
        ((show ∀ᶠ y in 𝓝 z, U y from mem_interior_iff_mem_nhds.mp hz).mono fun _ hy =>
          (hbox hw hy).2.2)
    rw [← hs, ← hs', reading_zero hu, reading_zero hu'] at hg
    exact (lt_irrefl _ hg).elim

end

/-! ## Uniqueness at a given limiting scale -/

section

variable [SiteCore] [HeaderFace] [HeaderWorld] [HeaderStrong]
    [ChangeAPI] [Sector.API] [Sheet.BasinAPI] [Sheet.ArenaAPI] [Lor.PathTheory]
    {φ : Farm} {r : ℝ} {s : Shell} {a : Half} {x x' : Hy (V 4)} {x₀ : V 4} {p p' : Hy (V 3)}

lemma unique_at (H : Header φ r s) {t : Hy Shell} (ht : StrongShell φ uf (@t) s)
    {B : Hy ℝ} (hb : Near atTop B)
    (hx : Near (𝓝 x₀) x) (hx₀ : x₀ ∈ X)
    (h : Ev (TubeStart φ a x p)) (h' : Ev (TubeStart φ a x' p')) :
    Ev (Unique (cut r) B (met t.f) a x p x' p') := by
  refine ev_imp.mpr fun hd => ev_imp.mpr fun hc => ev_forall.mpr fun q =>
    ev_imp.mpr fun hs => ev_imp.mpr fun hs' => ev_imp.mpr fun hn =>
      ev_imp.mpr fun _ => ev_imp.mpr fun he => ?_
  have h₁ : Near (𝓝 0) (x' - x) := squeeze_zero_norm' hd
    ((hx.map_nhds continuous_rad.continuousAt).tendsto.div_atTop hb.tendsto)
  have hx' : Near (𝓝 x₀) x' := by simpa using h₁.add hx
  obtain ⟨p₀, hp, h₀⟩ := limit_start H hx hx₀ h
  have Ht := heat_fake H ht
  have hi := tube_core H.farm.rho_lt h₀.tube
  have hloc := shrink_chron Ht.plus.toLite.toBaseLimit hx hx' hx₀ (core_open.mem_nhds hi)
  have local_case (hi : Ev (a = .future → pos (met t.f) x p q ∈ core)) :
      Ev (x = x' ∧ p = p') := by
    have hall : Ev (Header φ r t) := H.strong' ht
    refine (((hall.and (h.and h')).and (hloc.and hc)).and
      ((hs.and hs').and (hn.and (he.and hi)))).mono fun
        ⟨⟨⟨H, h, h'⟩, hloc, hc⟩, ⟨hs, hs'⟩, hn, he, hi⟩ => ?_
    exact core_unique H h h'
      (hc.imp_right fun hc => chamber_chron H.base_f (hloc hc))
      hs.2.lives hs'.2.lives hs.1 hs'.1 hn he hi
  cases a
  · exact local_case (h.mono fun _ => nofun)
  have T : Track t.f s.f (rate φ.θ.S) t.sheet s.sheet s.κ x x₀ p p₀ := ⟨Ht, hx, hp⟩
  have hcone := H.front.cone
  have ha := allowed h₀
  obtain ⟨q₀, hq₀, hs₀, hq⟩ := T.future_limit (band H) (hcone.exit ha) hs
  have hs₁ := hs₀.mono stage_subset
  have hp₀ := T.near_pos hs₁ hq
  rcases hq₀.eq_or_lt with heq|hlt
  · subst q₀
    exact local_case ((hp₀.ev (core_open.mem_nhds (by simpa [pos] using hi))).mono fun h _ => h)
  obtain ⟨p₀', hp', h₀'⟩ := limit_start H hx' hx₀ h'
  have T' : Track t.f s.f (rate φ.θ.S) t.sheet s.sheet s.κ x' x₀ p' p₀' := ⟨Ht, hx', hp'⟩
  have ha' := allowed h₀'
  obtain ⟨q₀', -, hs₀', hq'⟩ := T'.future_limit (band H) (hcone.exit ha') hs'
  obtain rfl := hq.unique hq'
  have hp₀' := T'.near_pos (hs₀'.mono stage_subset) hq
  have he' := (hp₀.congr he).unique hp₀'
  have heq : p₀ = p₀' := unit_eq h₀.unit h₀'.unit
    (hcone.inj ha ha' rfl hlt hs₀ hs₀' (by simpa [pos] using congrArg sp he'))
  subst p₀'
  have hv := arrival T hs₁ hq h₀.unit (hcone.lens ha hlt hs₀) hx' hp'
  exact (hv.and ((h.and h').and (he.and hc))).mono fun ⟨h, ⟨hu, hu'⟩, he, hc⟩ =>
    h hu.unit hu'.unit he hc

end

/-! ## Change of scale -/

section

variable {g : Met} {c B ν a : ℝ} {j : Half}
    {x y : V 4} {p v : V 3} {q : ℝ}
    (ha : 0 < a)

include ha

lemma start_scale {φ : Farm} (h : TubeStart φ j x p) :
    TubeStart φ j (a • x) (a⁻¹ • p) := by
  refine ⟨(mem_tube_smul ha).mpr h.tube, ?_, ?_⟩
  · rw [rad_smul, rad_smul, abs_inv, abs_of_pos ha,
      mul_mul_mul_comm, h.unit, mul_one, inv_mul_cancel₀ ha.ne']
  rw [sp_toI_smul ha h.tube.1, dir_smul (inv_pos.mpr ha)]
  exact h.sector

lemma age_scale : age (a • x) (a * q) = age x q := by
  unfold age
  rw [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, rad_smul,
    mul_div_mul_left _ _ (abs_pos.mpr ha.ne').ne']

lemma norm_scale (w : Phase) :
    phaseNorm (a • x) (rescale a⁻¹ (blow a w)) = phaseNorm x w := by
  simp only [phaseNorm, rad_smul, rescale, blow, norm_smul, Real.norm_eq_abs,
    abs_inv, abs_of_pos ha, mul_div_mul_left _ _ ha.ne']
  rw [mul_mul_mul_comm, inv_mul_cancel₀ ha.ne', one_mul]

variable (he : dilate a g = g)
include he

lemma segment_scale :
    Segment c g j (a • x) (a⁻¹ • p) (a * q) ↔ Segment c g j x p q := by
  have hw : (a • ·) ⁻¹' work c = work c := by
    change (a • ·) ⁻¹' {x ∈ X | lat x ≤ c} = {x ∈ X | lat x ≤ c}
    exact Set.ext fun _ => and_congr (mem_X_smul_iff ha.ne') (by rw [lat_smul ha])
  unfold Segment
  rw [Pi.smul_apply, smul_eq_mul, ← mul_sub, mul_left_comm, mul_nonneg_iff_of_pos_left ha, sp_smul]
  rw [show (a • sp x, a⁻¹ • p) = rescale a⁻¹ (blow a (sp x, p)) from rfl,
    through_rescale (inv_pos.mpr ha), ← through_dilate ha, hw, he]

lemma pos_scale :
    pos g (a • x) (a⁻¹ • p) (a * q) = a • pos g x p q := by
  rw [pos, sp_smul, Pi.smul_apply, smul_eq_mul,
    show (a • sp x, a⁻¹ • p) = rescale a⁻¹ (blow a (sp x, p)) from rfl,
    ray_rescale (inv_pos.mpr ha), ray_dilate ha, he]
  exact tx_blow ..

lemma phase_scale (h : Lives g (x 0) (sp x, p) q) (w : Phase) :
    phaseD (ray g) ((a • x) 0) (sp (a • x), a⁻¹ • p) (a * q)
      (rescale a⁻¹ (blow a w)) =
      rescale a⁻¹ (blow a (phaseD (ray g) (x 0) (sp x, p) q w)) := by
  have h' : Lives g (a * x 0) (blow a (sp x, p)) (a * q) := (lives_dilate ha).mp (by rwa [he])
  rw [sp_smul, Pi.smul_apply, smul_eq_mul,
    show (a • sp x, a⁻¹ • p) = rescale a⁻¹ (blow a (sp x, p)) from rfl,
    h'.phaseD_rescale (inv_pos.mpr ha), phaseD_dilate ha, he]

lemma cone_back (h : Flight.Cone c B ν g j (a • x) (a⁻¹ • p)) :
    Flight.Cone c B ν g j x p := by
  have hc (q : ℝ) : cost B ν (a • x) (a * q) = cost B ν x q := by
    rw [cost, age_scale ha]; rfl
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro hj q hq
    exact (segment_scale ha he).mp (h.past hj _ ((mul_le_mul_iff_right₀ ha).mpr hq))
  · intro hj
    obtain ⟨q, hq, hq₁, hq₂⟩ := h.future hj
    obtain ⟨q, rfl⟩ := as_mul ha.ne' q
    rw [Pi.smul_apply, smul_eq_mul, ← mul_sub, rad_smul, abs_of_pos ha,
      mul_left_comm B, mul_le_mul_iff_right₀ ha] at hq₁
    rw [pos_scale ha he, rad_smul, abs_of_pos ha, mul_div_mul_left _ _ ha.ne'] at hq₂
    exact ⟨q, (segment_scale ha he).mp hq, hq₁, hq₂⟩
  · intro q hq
    obtain ⟨hl, hu, hf⟩ := h.bounds _ ((segment_scale ha he).mpr hq)
    rw [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, pos_scale ha he, rad_smul,
      rad_smul, abs_of_pos ha, ← mul_add, mul_left_comm B, mul_le_mul_iff_right₀ ha] at hl hu
    refine ⟨hl, hu, fun w => ?_⟩
    simpa only [phase_scale ha he hq.2.lives, pos_scale ha he, hc, norm_scale ha] using
      hf (rescale a⁻¹ (blow a w))
  · intro q hq w hw
    have hl := h.lens _ ((segment_scale ha he).mpr hq) (a⁻¹ • w)
      (by rw [smul_dotProduct, dotProduct_smul, hw, smul_zero, smul_zero])
    rw [show (0, a⁻¹ • w) = rescale a⁻¹ (blow a (0, w)) by simp [rescale, blow],
      phase_scale ha he hq.2.lives, pos_scale ha he, age_scale ha, hc] at hl
    simp only [rad_smul, rescale, blow_fst, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos ha, mul_div_mul_left _ _ ha.ne'] at hl
    rwa [mul_mul_mul_comm, mul_inv_cancel₀ ha.ne', one_mul] at hl

variable [Lor.PathTheory]

lemma chron_scale (h : (Lor.ofSlice g).Chron X x y) :
    (Lor.ofSlice g).Chron X (a • x) (a • y) := by
  refine h.map (F := (a • ·)) (fun _ => (mem_X_smul_iff ha.ne').mpr)
    (fun _ _ => cdAt_flat_iff.mpr (by fun_prop)) ?_
  intro z _ v hv
  rw [jac_flat_mulVec, (show HasFDerivAt (𝕜 := ℝ) (fun z => a • z) _ z
    from (hasFDerivAt_id _).const_smul a).fderiv]
  change (Cone.ofSlice (dilate a g z)).time (a • v)
  rw [he, Cone.ofSlice_time, bil_smul_left, bil_smul_right]
  have hv := (Cone.ofSlice_time ..).mp hv
  exact ⟨mul_neg_of_pos_of_neg ha (mul_neg_of_pos_of_neg ha hv.1), mul_pos ha hv.2⟩

lemma unique_back
    (h : Unique c B g j (a • x) (a⁻¹ • p) (a • y) (a⁻¹ • v)) :
    Unique c B g j x p y v := by
  intro hd hc q hs hs' hn hn' heq
  have hd' : ‖a • y - a • x‖ ≤ rad (a • x) / B := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, rad_smul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hd (abs_nonneg a)
  obtain ⟨hx, hp⟩ := h hd' (hc.imp (congrArg _) (chron_scale ha he)) _
    ((segment_scale ha he).mpr hs) ((segment_scale ha he).mpr hs')
    ((mul_right_inj' ha.ne').not.mpr hn) ((mul_right_inj' ha.ne').not.mpr hn')
    (by rw [pos_scale ha he, pos_scale ha he, heq])
  exact ⟨smul_right_injective _ ha.ne' hx, smul_right_injective _ (inv_ne_zero ha.ne') hp⟩

end

/-! ## Global envelope -/

variable [SiteCore] [HeaderFace] [HeaderWorld] [HeaderStrong] [Lor.PathTheory]
  [ChangeAPI] [Sector.API] [LensAPI]
  [Sheet.LabelAPI] [Sheet.BasinAPI] [Sheet.ArenaAPI] [Sheet.GentleHighAPI]

section

def both (φ : Farm) (r : ℝ) (g : Met) (b : ℝ) (j : Half) : Prop :=
  ∀ x p y v, TubeStart φ j x p → TubeStart φ j y v →
    Flight.Cone (cut r) b (rate φ.θ.S) g j x p ∧ Unique (cut r) b g j x p y v

variable {φ : Farm} {r : ℝ} {s : Shell}
    (H : Header φ r s) {B : Hy ℝ}
include H

section
variable {t : Hy Shell} (ht : StrongShell φ uf (@t) s)
include ht

lemma all_scales (hb : Near atTop B) (j : Half) : Ev (both φ r (met t.f) B j) := by
  have echo : Ev (Echo s.p t.f) :=
    ((H.strong' ht).and ht.same).mono fun _ h => h.2 ▸ h.1.echo_f
  have hc : Centers (fun τ => Ev (dilate (Real.exp τ)⁻¹ (met t.f) = met t.f)) := by
    refine Centers.echo H.p_pos fun k => echo.mono fun h => ?_
    rw [← met_dilate, exp_shift, ← zpow_neg, ← neg_mul, h.dilate_pow]
  refine ev_forall.mpr fun x => ev_forall.mpr fun p => ev_forall.mpr fun y =>
    ev_forall.mpr fun v => ev_imp.mpr fun hx => ev_imp.mpr fun hy => ?_
  obtain ⟨τ, hτ, z, hz, hxz⟩ := hc x (hx.mono fun h => domI_subset_X h.tube.1)
  let a : Hy ℝ := (Real.exp τ)⁻¹
  have ha [UIdx] : 0 < a := inv_pos.mpr (Real.exp_pos _)
  have hx' : Ev (TubeStart φ j (a • x) (a⁻¹ • p)) := hx.mono fun h => start_scale ha h
  have hy' : Ev (TubeStart φ j (a • y) (a⁻¹ • v)) := hy.mono fun h => start_scale ha h
  have h₁ := cone_at H ht hb hxz hz hx'
  have h₂ := unique_at H ht hb hxz hz hx' hy'
  exact (hτ.and (h₁.and h₂)).mono fun ⟨he, h₁, h₂⟩ => ⟨cone_back ha he h₁, unique_back ha he h₂⟩

lemma envelope (hb : Near atTop B) : Ev (Envelope φ r t.f B) := by
  have hh : Ev (∀ b ≥ B, ∀ j, both φ r (met t.f) b j) := by
    refine ev_forall.mpr fun b => ev_imp.mpr fun h => ?_
    have h' := all_scales H ht (tendsto_atTop_mono' _ h hb.tendsto)
    exact ((h' .past).and (h' .future)).mono fun ⟨hm, hp⟩ j => by cases j <;> assumption
  have H' : Ev (Header φ r t) := H.strong' ht
  exact (H'.and hh).mono fun ⟨H, h⟩ =>
    ⟨fun hc hb hx => shrink_cone H (h _ hb _ _ _ _ _ hx hx).1 hx hc,
     fun hc hb hx hy => unique_mono (h _ hb _ _ _ _ _ hx hy).2 hc.2⟩

end

lemma strong_envelope {ι : Type} {l : Filter ι} {t : ι → Shell}
    (ht : StrongShell φ l t s) :
    ∃ B ≥ 1, ∀ᶠ i in l, Envelope φ r (t i).f B := by
  obtain ⟨L, _, hle, ht⟩ := ht.coarsen.exists
  have h : ∀ᶠ w in (atTop : Filter ℝ) ×ˢ L, Envelope φ r (t w.2).f w.1 :=
    eventually_iff_near.mpr fun _ hw => envelope H (ht.reindex hw.tendsto.snd) hw.tendsto.fst
  obtain ⟨B, hB, h⟩ := ((eventually_ge_atTop 1).and h.curry).exists
  exact ⟨B, hB, h.filter_mono hle⟩

end

public theorem makeEnvelopeAPI [BeamAPI] [HeaderPast] : EnvelopeAPI where
  central := central
  strong_envelope h ht := strong_envelope h ht
  uniform_short := uniform_short
  strong_flights h ht hs := strong_flights h hs ht
  sails_probe h := sails_probe h
  sails_sight h := sails_sight h
  sails_crossing h := sails_crossing h
  sails_dir := sails_dir
  strong_high h ht := (heat_actual h ht).high
  strong_high_f h ht := (heat_fake h ht).high

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Rig.Flight.Cross.makeEnvelopeAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Flight.Cross
