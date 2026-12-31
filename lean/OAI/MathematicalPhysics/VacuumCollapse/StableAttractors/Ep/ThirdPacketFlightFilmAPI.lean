module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketFlightFilm
import Mathlib.Analysis.Calculus.Deriv.Prod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymSlope -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Sym.CalcSymbolLoss -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcXSym -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthEngineLowBand -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Rims -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Chart -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Extensions.Filter.Tendsto -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Read -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPull -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Climate -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FilmWork -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Glass.GlassAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneAxisAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneLowDamp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneProbeAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Contact -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRimsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Spool -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutTapesAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyRel.WaveEinsteinPolyTools -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinTransportPull -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric

-- internal

/-!
# Films on central flights

Proof of `Ep.flightFilm : Usually Ep.FlightFilm`.

* Common criteria (good direction, damping), applied to
  probe and axis; patch tests.
* Alignment. The axis glass uses the regular part of the
  uncut construction to get exact trajectory and periodic
  reference transport. Low-order jet comparison there;
  consequences for low LF perturbations. Also prove the axis
  cross coefficient is non-degenerate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

-- begin internal

open Filter Set
open scoped Topology

noncomputable section

namespace FilmWork
open StableAttractors.Extensions
open scoped Dominance Epoch Price

open Fifth Packet PS ER
open scoped Accelerate Matrix.Norms.Elementwise

epoch_bundle Store where
  margins := rims
  climate := Fill.climate
  photo := probeGeometry
  extra := photoExtra
  low := low_damped
  strict := low_strict
  tube := axisTube
  tape := tapeBook
  nominal := low_nominal
  kappa := rates_κ

section General

/-! ## Validity test

The Eulerian spatial direction is read off from the Jacobian alone:
we do not need to estimate metric variation in order to test validity
near central trajectories.
-/

def dir (ξ : X 3) : X 3 := ‖ξ‖⁻¹ • ξ

/-- Eulerian longitudinal component. -/
def heading (j : Mat 4) (p : X 3) : ℝ :=
  j.inv.tp.mv (X.cons 0 p) 1

structure Marked (j : Mat 4) : Prop where
  det : j.det ≠ 0
  row : j 0 = dtCov

lemma heading_smul (j : Mat 4) (t : ℝ) (p : X 3) :
    heading j (t • p) = t * heading j p := by
  have he : X.cons 0 (t • p) = t • X.cons 0 p := by simpa using X.cons_smul t 0 p
  rw [heading, he, Mat.mv_smul]
  rfl

lemma Marked.heading {j : Mat 4} (h : Marked j) (p : X 3) (τ : ℝ) :
    j.inv.tp.mv (X.cons τ p) 1 = heading j p := by
  have he : X.cons τ p = X.cons 0 p + τ • dtCov := by
    funext i
    cases i using Fin.cases <;> simp [dtCov]
  rw [he, Mat.mv_add, Mat.mv_smul, Mat.tp_mv_dtCov, (Mat.inv_time_row h.det).mpr h.row,
    Pi.add_apply, Pi.smul_apply,
    show (dtCov : X 4) 1 = 0 by simp [dtCov], smul_zero, add_zero]
  rfl

variable [Epoch]

/-- Direction validity at absolute aligned y. -/
def Focus (y : ℋ (X 4)) (ξ : ℋ (X 3)) : Prop :=
  ∃ j p, Cv (jac chart y) j ∧ Marked j ∧ Cv (dir ξ) p ∧ p 0 < 0 ∧ heading j p < 0

omit [Epoch] in
lemma cv_pair {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    {x : ℋ E} {y : ℋ F} {x₀ : E} {y₀ : F} (hx : Cv x x₀) (hy : Cv y y₀) :
    Cv (x, y) (x₀, y₀) := hx.prodMk_nhds hy

variable {G : ℋ Glass} {g : ℋ TenF} {b : ℋ Origin} {w : ℋ Z4}

lemma chart_marked [Desk] [Ladder] : Ev (∀ y, Marked (jac chart y)) := by
  evt [jac_det, jac_row] with hd hr
  exact fun y => ⟨hd y, hr y⟩

lemma front_marked [Desk] [Ladder] (b : ℋ Origin) :
    Ev (∀ y, Marked (jac (front b) y)) := by
  simp only [jac_front]
  exact chart_marked.mono fun h y => h _

lemma jac_limit [Desk] [Ladder] (y : ℋ (X 4)) :
    ∃ j, Cv (jac chart y) j ∧ Marked j := by
  obtain ⟨j, hj⟩ := (chart_stock y).jac.val.exists_cv
  obtain ⟨i, hi⟩ := (inv_stock (chart y)).jac.val.exists_cv
  have he := hi.mm hj
  refine ⟨j, hj, Mat.det_ne_of_left_inv (B := i) ?_, ?_⟩
  · exact tendsto_nhds_unique (Cv.congr_ev he (jac_left.mono fun h => h _)) cv_const
  · exact tendsto_nhds_unique
      ((hj.post (continuous_apply 0).continuousAt).congr_ev (jac_row.mono fun h => h _))
      cv_const

/-- Snapshot with nominal settings but arbitrary metric. -/
abbrev base [Cur] (b : Origin) (g : TenF) : Glass := snap b g 0

lemma base_valid [Desk] [Ladder] (hf : Focus (align b w.1) w.2)
    (hm : CompactMetric g (front b w.1)) :
    Glass.Valid (base b g) w := by
  obtain ⟨j, p, hj, hj', hp, hp0, hh⟩ := hf
  obtain ⟨m, hm, ht⟩ := hm
  let A := Mat.pull (unpack m) j
  have hA : Cv (tensor (base b g).g w.1) A := by
    simp only [base, snap_g, tensor_pullTen, jac_front]
    exact (hm.post continuous_unpack.continuousAt).pull_vc hj
  obtain ⟨θ, hθ⟩ := (angle_smooth (align b w.1)).val.exists_cv
  have hg : Cv ((base b g).g w.1) (pack A) :=
    (hA.post continuous_pack.continuousAt).congr_ev (Ev.all (pack_unpack _))
  refine ⟨((pack A, j, θ), p), cv_pair (cv_pair hg (cv_pair hj hθ)) hp, ?_⟩
  refine ⟨?_, hj'.det, hj'.row, neg_pos.mpr hp0, ?_⟩
  · change Temporal (unpack (pack A))
    rw [tendsto_nhds_unique (hg.post continuous_unpack.continuousAt) hA]
    exact ht.pull_time hj'.det hj'.row
  · exact (hj'.heading p _).trans_lt hh

lemma base_compact [Desk] (x : ℋ (X 4)) : CompactMetric (metric 0) x := by
  simp only [metric_zero]
  exact g0_compact x

/-! ## Damping

Uniform ray criterion (`damped`). Plain boundedness of the matrix
by passing to a good limit in the finite-jet formula; reduce the
direction to unit length by homogeneity. Pull damping norms using
first-order covariance of damping (and compact geometry).
-/

/-- Local regularity at a limiting-good direction. -/
structure Light (G : ℋ Glass) (w : ℋ Z4) : Prop where
  valid : Glass.Valid G w
  optic : ordinary.Sym 1 G.optic w.1 1 1
  aux : ordinary.Dom (G.fr.a w.1) 1
  aux_reg : Ev (CAt 0 G.fr.a w.1)
  row : Ev (∀ y, G.j y 0 = dtCov)

section
omit [Epoch]

lemma Light.unit_reg (h : Light G w) : Ev (G.Reg (w.1, dir w.2)) := by
  obtain ⟨s, hv, hs⟩ := h.valid
  evt [h.optic.uc 1 le_rfl, h.row, hv.ev (Glass.good_near hs)] with hr ht hv
  exact ⟨Glass.good_view.mp (hv (ht _)), hr, Eventually.of_forall ht⟩

lemma Light.reg (h : Light G w) : Ev (G.Reg w ∧ G.turn (w.1, dir w.2) = G.turn w) := by
  evt [h.unit_reg] with hu
  have hn : w.2 ≠ 0 := by
    intro hn
    have hz : dir w.2 ≠ 0 := hu.toGood.freq_ne
    simp [dir, hn] at hz
  have hp : 0 < ‖w.2‖ := norm_pos_iff.mpr hn
  have he : ‖w.2‖ • dir w.2 = w.2 := smul_inv_smul₀ hp.ne' _
  exact ⟨by simpa only [he] using hu.dil hp,
    by simpa only [he] using (Glass.turn_ofJet.dil₀ hu hp).symm⟩

lemma Light.limit (h : Light G w) :
    ∃ s, Cv (G.jet (w.1, dir w.2)) s ∧ Glass.good s.1 := by
  obtain ⟨s, hv, hs⟩ := h.valid
  obtain ⟨a, ha⟩ := h.aux.exists_cv
  have hd : ordinary.Dom (grad4 G.optic w.1) 1 :=
    .pi fun i => h.optic.bound_one [i] (by simp)
  obtain ⟨d, hd⟩ := hd.exists_cv
  exact ⟨(s, d, a), cv_pair hv (cv_pair hd ha), hs⟩

lemma Light.turn (h : Light G w) : ordinary.Dom (G.turn w) 1 := by
  obtain ⟨_, hv, hs⟩ := h.limit
  apply (hv.post (Glass.turn_ofJet.reg hs).continuousAt).dom.congr
  evt [h.unit_reg, h.reg] with hu hr
  exact (Glass.turn_ofJet.eq hu).symm.trans hr.2

lemma Light.turn_reg (h : Light G w) : Ev (CAt 0 G.turn w) := by
  evt [h.reg, h.aux_reg] with hr ha
  obtain ⟨hr, _⟩ := hr
  have ho := hr.reg
  have hd : CAt 0 (grad4 G.optic) w.1 :=
    contDiffAt_pi.mpr fun i => CAt.pd ho i (by simp)
  have hj : CAt 0 G.jet w :=
    (((ho.lower bot_le).chain contDiffAt_fst).prodMk contDiffAt_snd).prodMk
      ((hd.chain contDiffAt_fst).prodMk (ha.chain contDiffAt_fst))
  have hs : Glass.good (G.jet w).1 := Glass.good_view.mpr hr.toGood
  exact (((Glass.turn_ofJet.reg hs).lower le_top).chain hj).congr_of_eventuallyEq
    (hr.eventually.mono fun _ h => Glass.turn_ofJet.eq h)

end

omit [Epoch] in
lemma inv_act_bd {A : ℋ (Mat 4)} {j : Mat 4} (hj : Cv A j) (hd : j.det ≠ 0)
    {m : ℋ (Ten ℝ)} (hm : ordinary.Dom (invTen m) 1) :
    K.Bd 0 (invTen (actTen A m)) := by
  obtain ⟨_, hu⟩ := hm.exists_cv
  have hi : Cv A.inv.tp j.inv.tp := (hj.mat_inv hd).tp
  have hr := (cv_pair hi hu).post actTen_smooth.continuous.continuousAt
  refine Scale.Bd.zero_iff.mpr (Gauge.Dom.of_ordinary (hr.dom.congr (Ev.all ?_)))
  intro _
  simpa only [pullSym_apply, Function.uncurry, actTen] using (invTen_pullSym A m).symm

/-- Good geometry and Eulerian damping here imply Light and pulled damping. -/
structure Safe (b : ℋ Origin) (g : ℋ TenF) (w : ℋ Z4) : Prop where
  focus : Focus (align b w.1) w.2
  work : Ev (front b w.1 ∈ Cyl.tube 1)
  compact : CompactMetric g (front b w.1)
  smooth : Ev (CAt 1 g (front b w.1))
  damping : Ev (frozenStar.Damped g Region.interior.norms (front b w.1))
  low : ordinary.Sym 1 (base b g).g w.1 1 1

def norms [Cur] (b : Origin) : X 4 → Norms := pullNorms (front b) Region.interior.norms

variable [Desk] [Ladder]

-- Use a non-rfl equality proof via both pullbacks to avoid costly defeqs.

omit [Desk] [Ladder] in
lemma base_fr [Cur] (b : Origin) (g : TenF) : (base b g).fr = (record b 0).fr :=
  (snap_fr b g 0).trans (snap_fr b _ _).symm

lemma Safe.light (hw : Safe b g w) : Light (base b g) w where
  valid := base_valid hw.focus hw.compact
  optic := hw.low.prodMk ((stage b w.1).low.fst.lower depth_ge)
  aux := by
    simp only [base_fr]
    exact aux_val (b := b) (x := w.1) hw.work
  aux_reg := by
    simp only [base_fr]
    exact (nominalTube (b := b) (x := w.1) hw.work).snd.fst.uc 0 le_top
  row := jac_row.mono fun h y => h (align b y)

lemma base_scale (x : ℋ (X 4)) :
    Ev (Raw.z ((base b g).fr.a x) = -dtCov) := by
  evt [front_marked b, Desk.fir.now] with hj ht
  rw [base, snap_fr, frozen_zero ht]
  change (jac (front b) x).tp.mv (Raw.z _) = _
  rw [ht.z, Mat.mv_neg, Mat.tp_mv_dtCov, (hj x).row]

variable [Store]

/-- Pull damping; pull the norms with subpower bounds, also on their inverses. -/
lemma Safe.pull (hw : Safe b g w) :
    Ev ((base b g).fr.Damped (base b g).g (norms b) w.1) ∧
      Ev (DifferentiableAt ℝ (norms b) w.1) ∧ K.Bd 0 (norms b w.1) ∧
      K.Bd 0 (invTen (norms b w.1).1) ∧ K.Bd 0 (invTen (norms b w.1).2) := by
  have hn := Store.climate.temper .interior
  have hN := hn.norms.low (front b w.1)
  have hφ := (front_drive b w.1).high.uc 2 le_top
  refine ⟨?_, ?_, ?_⟩
  · evt [Desk.fir.now, hw.damping, hw.smooth, hw.compact.temporal,
        hN.uc 1 le_top, hφ, front_marked b] with hf hd hr ht hn hφ hj
    rw [base, snap_fr, snap_g, frozen_zero hf]
    exact hd.pull hr ht.lorentz.det hn hφ (hj _).det (hj _).row
  · evt [hN.uc 1 le_top, hφ, front_marked b] with hn hφ hj
    have hJ := jac_reg (k := 1) hφ
    have hn' := CAt.chain (k := 1) hn (CAt.lower hφ (by decide))
    apply CAt.diff1
    exact CAt.chain (f := fun x => (jac (front b) x, Region.interior.norms (front b x)))
      ((pullNorm_smooth (hj _).det _).lower le_top) (hJ.prodMk hn')
  · obtain ⟨j, hj, hd⟩ := jac_limit (align b w.1)
    have hj' : Cv (jac (front b) w.1) j := by simpa only [jac_front] using hj
    obtain ⟨_, hv⟩ := hN.val.exists_cv
    obtain ⟨C, hC⟩ := hn.inv
    refine ⟨?_, ?_, ?_⟩
    · have hq := (cv_pair hj' hv).post (pullNorm_smooth hd.det _).continuousAt
      exact Scale.Bd.zero_iff.mpr (Gauge.Dom.of_ordinary hq.dom)
    · apply inv_act_bd hj' hd.det
      refine Gauge.Dom.trans (Gauge.Dom.of_le ?_) (Gauge.Dom.const C)
      evt [hC, hw.work] with hC hx
      exact (hC _ hx).1.trans (le_abs_self _)
    · apply inv_act_bd (hj'.mat_inv hd.det).tp (by simp [hd.det])
      refine Gauge.Dom.trans (Gauge.Dom.of_le ?_) (Gauge.Dom.const C)
      evt [hC, hw.work] with hC hx
      exact (hC _ hx).2.trans (le_abs_self _)

structure InFlight (b : ℋ Origin) (g : ℋ TenF) (D : ℋ ℝ) (path : ℋ (ℝ → Z4)) (r : ℋ ℝ) :
    Prop where
  safe : Safe b g (path r)
  ray : Ev (HasDerivAt path ((base b g).path (path r)) r ∧ CAt 0 path r)
  upper : ordinary.Dom (Glass.n (path r)) (D * Real.exp (-κ*r))
  lower : ordinary.Dom (D * Real.exp (-κ*r)) (Glass.n (path r))

lemma damped {path : ℋ (ℝ → Z4)} {s t D : ℋ ℝ}
    (hw : K.Bd 0 (t-s))
    (hr : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) → InFlight b g D path r) :
    Damped (base b g) path s t where
  width := hw
  path r hx := (hr r hx).ray.mono fun h => h.1
  reg r hx := (hr r hx).safe.light.reg.mono fun h => h.1
  scale _ _ := base_scale _
  norms := ⟨norms b, fun r hx => (hr r hx).safe.pull⟩
  continuity r hx := by
    have h := hr r hx
    evt [h.safe.light.turn_reg, h.ray] with ht hc
    exact (ht.chain hc.2).sub contDiffAt_const
  ordinary_bound r hx := (hr r hx).safe.light.turn.sub (.const _)
  redshift u v hu hv := by
    have he : Ev (Real.exp (-κ*v) * Real.exp (-|v-u|) ≤ Real.exp (-κ*u)) := by
      apply Ev.all
      intro _
      rw [← Real.exp_add, Real.exp_le_exp]
      have h₁ : (u-v) * κ ≤ |v-u| :=
        (mul_le_mul_of_nonneg_right (by simpa using neg_le_abs (v-u) : u-v ≤ |v-u|)
          κ_pos.le).trans (mul_le_of_le_one_right (abs_nonneg _) (by price only))
      linarith only [h₁]
    dominance only [(hr v hv).upper, (hr u hu).lower, he]

/-! ## Transfer of focus -/

section
omit [Store]
variable {x y : ℋ (X 4)} {ξ η : ℋ (X 3)}

omit [Desk] [Ladder] [Epoch] in
lemma cv_transfer {E : Type} [NormedAddCommGroup E] {v v' : ℋ E} {a : E}
    (h : Cv v a) (hd : Cv (v'-v) 0) : Cv v' a := by
  simpa only [sub_add_cancel, zero_add] using hd.add h

lemma front_sub {c : ℝ} (h : K.Bd c (x-y)) : K.Bd c (front b x - front b y) := by
  simpa only [neg_add_cancel, zero_add] using
    h.wander_lip (fun x _ => (front_drive b x).zCap)

lemma Focus.transfer (h : Focus x ξ) (hy : Cv (y-x) 0)
    (hη : Cv (dir η - dir ξ) 0) : Focus y η := by
  obtain ⟨j, p, hj, hd, hp, hp0, hh⟩ := h
  refine ⟨j, p, cv_transfer hj ?_, hd, cv_transfer hp hη, hp0, hh⟩
  apply (Gauge.Dom.self_norm.one_segment (fun z _ =>
    (chart_stock z).jac.low.drift.lower depth_ge)).cv_zero
  simpa only [norm_zero] using hy.norm

omit [Epoch] [Desk] [Ladder] in
lemma cv_heading {J : ℋ (Mat 4)} {j : Mat 4} {p : X 3} (hj : Cv J j)
    (hd : Marked j) (hp : Cv ξ p) :
    Cv (heading J ξ) (heading j p) := by
  have hξ : Cv (X.cons 0 ξ) (X.cons 0 p) := cv_const.xcons hp
  exact Cv.post ((hj.mat_inv hd.det).tp.mv hξ) (continuous_apply 1).continuousAt

omit [Epoch] [Desk] [Ladder] in
lemma cv_negative {r : ℋ ℝ} {s : ℝ} (h : Cv r s) (hneg : Ev (r < 0))
    (hn : ordinary.Dom (1 : ℋ ℝ) ‖r‖) : s < 0 := by
  have hne : s ≠ 0 := fun he => cv_zero_iff.mp (he ▸ h) hn
  exact lt_of_le_of_ne (le_of_tendsto h (hneg.mono fun h => h.le)) hne

/-- Test focus without normalizing first. -/
lemma focus_of (hp : Ev (ξ 0 < 0)) (hd : ordinary.Dom ξ (ξ 0))
    (hh : Ev (heading (jac chart x) ξ < 0))
    (he : ordinary.Dom (ξ 0) (heading (jac chart x) ξ)) :
    Focus x ξ := by
  have hn : Ev (ξ ≠ 0) := hp.mono fun h he => by simp [he] at h
  have hnorm : ordinary.Dom (dir ξ) 1 := by unfold dir; dominance only
  obtain ⟨p, hv⟩ := hnorm.exists_cv
  obtain ⟨j, hj, hj'⟩ := jac_limit x
  refine ⟨j, p, hj, hj', hv, ?_, ?_⟩
  · have hv' : Cv (‖ξ‖⁻¹ * ξ 0) (p 0) := hv.post (continuous_apply 0).continuousAt
    refine cv_negative hv' ?_ (by dominance only [hn, hd])
    evt [hn, hp]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr (norm_pos_iff.mpr hn)) hp
  · have hv' := cv_heading hj hj' hv
    simp only [dir, heading_smul] at hv'
    refine cv_negative hv' ?_ (by dominance only [hn, hd, he])
    evt [hn, hh]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr (norm_pos_iff.mpr hn)) hh

end

/-! ## Detector probe

Use the geometry obtained by Third.Tune. In particular the patch and pixel
estimates: the two longitudinal components pass the direction test; the
metric has low jet control along the flight. -/

omit [Desk] [Ladder] [Store] in
lemma print_base [Cur] (a : Bool) (i : ℤ) :
    printGlass a i 0 = base (center a i) (metric 0) :=
  congrFun (print_record a i) 0

variable (e : ℋ Fifth.Probe) {t : ℋ ℝ}

omit [Desk] [Ladder] in
lemma flight : ProbeFlight e := Store.photo.flight e

omit [Desk] [Ladder] in
lemma frequency (ht : Ev (t ∈ probeWindow e)) :
    ordinary.Dom (probePoint e t).2 ((probePoint e t).2 0) ∧
    ordinary.Dom (Glass.n (probePoint e t)) (K.val ^ q * Real.exp (-κ*t)) ∧
    ordinary.Dom (K.val ^ q * Real.exp (-κ*t)) (Glass.n (probePoint e t)) := by
  obtain ⟨_, _, hlow, high, _⟩ := (flight e).patch t ht
  change ordinary.Dom ((K.val ^ (-q)) • (probePoint e t).2) _ at hlow
  change ordinary.Dom _ ((K.val ^ (-q)) * (probePoint e t).2 0) at high
  have hp : ordinary.Dom ((probePoint e t).2 0) ‖(probePoint e t).2‖ := by
    apply Gauge.Dom.of_le
    exact Ev.all ((norm_le_pi_norm _ _).trans (le_abs_self _))
  unfold Glass.n
  refine ⟨?_, ?_, ?_⟩ <;> dominance! only [hlow, high, hp]

lemma probe_focus (i : ℋ ℤ) (ht : Ev (t ∈ probeWindow e)) :
    Focus ((probePoint e t).1 + vertexAt false i) (probePoint e t).2 := by
  let ξ : ℋ (X 3) := (probePoint e t).2
  let x : ℋ (X 4) := (probePoint e t).1
  obtain ⟨hp, _, _, _, he⟩ := (flight e).patch t ht
  have hh : Ev (printEu false x ξ 1 = heading (jac chart (x + vertexAt false i)) ξ) := by
    evt [Store.photo.data, chart_marked] with hd hm
    have hj : jac chart (x + vertexAt false i) = printJacobian false x :=
      (jac_front (center false i) x).symm.trans (hd.jac_from false i x)
    rw [printEu, ← hj]
    exact (hm _).heading _ _
  refine focus_of (hp.mono fun h => h.1) (frequency e ht).1 ?_ (he.congr_right hh)
  evt [hp, hh]
  exact hh ▸ hp.2

lemma probe_valid (ht : Ev (t ∈ probeWindow e))
    (hx : K.Bd (-0.01*q) (w.1 - (probePoint e t).1))
    (hdir : Cv (dir w.2 - dir (probePoint e t).2) 0) :
    PrintValid false w := by
  simp only [PrintValid, print_base]
  refine base_valid ((probe_focus e 0 ht).transfer ?_ hdir) (base_compact _)
  simpa only [center, align, add_sub_add_right_eq_sub] using hx.cv_of_neg (by price only)

omit [Desk] [Ladder] in
lemma pixel (ht : Ev (t ∈ probeWindow e)) :
    ClearPixel (print0 false) (probePoint e t).1 ∧ PrintIn 51 false (probePoint e t).1 := by
  apply (flight e).pixel _ (Ray.event t (probeRay e t)) ht
  exact Scale.Bd.sub_diag

lemma probe_patch (ht : Ev (t ∈ probeWindow e))
    {P : Patch qScope} (hd : z ≤ P.d)
    (hx : K.Bd (-0.01*q) (P.z.1 - (probePoint e t).1))
    (hdir : Cv (dir P.z.2 - dir (probePoint e t).2) 0) :
    PrintPatch 55 false P ∧
      ((¬ K.Lo 0 (max 0 (t - probeEnd))) → PrintPatch 20 false P) := by
  have H {u v : ℝ} (hu : u ∈ levels) (hv : v ∈ levels) (hlt : u < v)
      (hh : PrintIn u false (probePoint e t).1) : PrintPatch v false P := by
    refine ⟨hd, probe_valid e ht hx hdir, fun y hy => Ev.forall_iff.mpr fun i => ?_⟩
    have hy' : K.Bd (-0.01*q) (y-(probePoint e t).1) := by
      change K.Bd (-0.02*q) _ at hy
      exact (hy.mono (by price only)).sub_tri hx
    exact Store.margins.work_near hu hv hlt (Ev.mono hh fun h => h i)
      (front_sub (b := center false i) hy') (by price only)
  refine ⟨H ?_ ?_ ?_ (pixel e ht).2, fun hs => H ?_ ?_ ?_ (Store.extra.core e _ ht hs)⟩ <;>
    norm_num [levels]

lemma probe_safe (i : ℋ ℤ) (ht : Ev (t ∈ probeWindow e)) :
    Safe (center false i) (metric 0) (probePoint e t) := by
  obtain ⟨hp, hx⟩ := pixel e ht
  have hx' : Ev (front (center false i) (probePoint e t).1 ∈ work 55) :=
    Ev.mono hx (fun h => mono_work (by norm_num) (h i))
  refine ⟨probe_focus e i ht, hx'.mono fun h => h.1, base_compact _, ?_, ?_, ?_⟩
  · simp only [metric_zero]
    exact (g0_sym _).uc 1 le_top
  · simp only [metric_zero]
    evt [Store.low, hx'] with h hx
    exact (h _ hx).2
  · have hg : ordinary.Sym 1 (print0 false) (probePoint e t).1 1 1 := by
      refine Gauge.Sym.of_one_cost (hp.cap.uc.lower le_top) (fun w hw _ => ?_)
      let i : TapeIdx (Fin 4) 16 :=
        ⟨w, le_trans (by exact_mod_cast hw : w.length ≤ 1) (by decide)⟩
      exact hp.low.clm (ContinuousLinearMap.proj i)
    simp only [← print_base]
    refine (hg.clm packCLM).congr ?_
    evt [data] with hd
    rw [← hd.tensor false i]
    exact Eventually.of_forall fun y => (pack_unpack _).symm

lemma probe_path (i : ℋ ℤ) (ht : Ev (t ∈ interior (probeWindow e))) :
    Ev (HasDerivAt (probePoint e) ((printGlass false i 0).path (probePoint e t)) t ∧
      CAt 0 (probePoint e) t) := by
  evt [ht, (flight e).sol, data] with ht hs hd
  have h (r : ℝ) (hr : r ∈ interior (probeWindow e)) :
      HasDerivAt (probePoint e) ((printGlass false i 0).path (probePoint e r)) r := by
    have hr := (hs.deriv r (interior_subset hr)).hasDerivAt (mem_interior_iff_mem_nhds.mp hr)
    have h' := (hasDerivAt_id r).xcons hr.fst
    unfold Glass.path
    rw [hd.tensor]
    simp only [probePoint, Ray.event, X.cons_zero, X.tail_cons, Prod.mk.eta]
    exact h'.prodMk hr.snd
  exact ⟨h t ht, contDiffAt_zero.mpr ⟨_, isOpen_interior.mem_nhds ht,
    fun r hr => (h r hr).continuousAt.continuousWithinAt⟩⟩

lemma probe_damped (i : ℋ ℤ) {s : ℋ ℝ}
    (hs : Ev (s ∈ interior (probeWindow e))) (ht : Ev (t ∈ interior (probeWindow e))) :
    Damped (printGlass false i 0) (probePoint e) s t := by
  simp only [print_base]
  have hb {u : ℋ ℝ} (h : Ev (u ∈ interior (probeWindow e))) : K.Bd 0 u :=
    Store.photo.time (h.mono fun h => interior_subset h)
  apply damped (D := K.val ^ q) ((hb ht).sub (hb hs))
  intro r hr
  have hu : Ev (r ∈ interior (probeWindow e)) := by
    evt [hs, ht, hr]
    rw [probeWindow, interior_Icc] at hs ht ⊢
    exact ordConnected_Ioo.uIcc_subset hs ht hr
  have hv := hu.mono fun h => interior_subset h
  refine ⟨probe_safe e i hv, ?_, (frequency e hv).2.1, (frequency e hv).2.2⟩
  simp only [← print_base]
  exact probe_path e i hu

end General

section Axis
variable [Epoch]

/-! ## Longitudinal heading on axis

At unit axis direction, the heading reads off the ray frequency set by
the pose, hence is negative and bounded away from zero.
-/

omit [Epoch] in
lemma dir_axis : dir axisCov = axisCov := by
  simp [dir, axisCov, X.norm_cons]

section
variable [Desk] [Ladder]

-- Because the heading ignores the time component, we can compute it via
-- full momentum transformation; any temporal metric would do, take low.

lemma axis_heading (t : ℋ ℝ) :
    Ev (0 < (uframe t).1.slope ∧
      heading (jac chart (axisEvent t)) axisCov = -(uframe t).1.slope⁻¹) := by
  evt [maps.valid, chart_marked, (chart_stock (axisEvent t)).drive.high.uc 1 le_top,
    low.temporal] with hv hm hc hg
  let a := Source.lift Source.pole
  have hp : Ray.ChartAt 0 chart (Ray.event t a) :=
    ⟨hc, .of_forall (Source.chart_time _), (hm _).det⟩
  let μ := (0 : X 4 → ℝ)
  let P := Ray.momentum (pullMetric chart (tensor g0)) (μ ∘ chart) t a
  have H : (jac chart (axisEvent t)).inv.tp.mv P =
      Ray.momentum (tensor g0) μ t (Ray.cot chart t a) := by
    rw [show axisEvent t = Ray.event t a from rfl]
    rw [show P = _ from hp.momentum_pull (hg _) μ, Mat.tp_inv, Mat.inv_mv_mv]
    simpa using hp.det
  have hs : Ray.slice chart t = (uframe t).1.fwd := by
    unfold chart chartOn
    funext y
    simp [Ray.slice, Source.chart]
  rw [Ray.cot, hs] at H
  have he : axisCov = a.2 := by simp [a, Source.lift, Source.pole, axisCov, ← X.cons_neg]
  refine ⟨(hv t).pos, ?_⟩
  rw [he, ← (hm _).heading _ (P 0)]
  exact (congrFun H 1).trans (hv t).ray_vert

lemma focus_axis (t : ℋ ℝ) : Focus (axisEvent t) axisCov := by
  have hs : ordinary.Dom (uframe t).1.slope 1 := ((maps.low t).fst.apply _).val
  apply focus_of (Ev.all (by simp [axisCov]))
  · unfold axisCov
    simp only [X.cons_zero]
    dominance only
  · evt [axis_heading t] with h
    exact h.2.trans_lt (neg_lt_zero.mpr (inv_pos.mpr h.1))
  · have ⟨hp, he⟩ := Ev.and_iff.mp (axis_heading t)
    dominance only [hs, hp, he]

lemma focus_box {t : ℋ ℝ} {x : ℋ (X 4)} (hx : AxisBox t x) {ξ : ℋ (X 3)}
    (hξ : AxisDirected ξ) : Focus x ξ := by
  refine (focus_axis t).transfer (Scale.Bd.cv_of_neg hx (by price only)) ?_
  change Cv (dir ξ) axisCov at hξ
  simpa only [dir_axis, sub_self] using hξ.sub (cv_const (a := axisCov))

end

/-! ## Worksets and patches -/

variable {t : ℋ ℝ} {x : ℋ (X 4)} {w : ℋ Z4}
variable {r : ℝ} {P : Patch ⟨K, r⟩}

lemma axis_center (t : ℋ ℝ) : AxisBox t (axisEvent t) :=
  Scale.Bd.sub_diag

omit [Epoch] in
lemma axis_tail {c : ℝ} (hx : K.Bd c x) : K.Bd c (X.tail x) :=
  .of_dom (hx.dom.clm (X.tailL _))

lemma print_box (a : ℋ Bool) (i : ℋ ℤ) (hx : K.Bd (-0.8*l) (X.tail x)) :
    AxisBox ((x + vertexAt a i) 0) (x + vertexAt a i) := by
  let d : ℋ (X 4) := x + vertexAt a i - axisEvent ((x + vertexAt a i) 0)
  have h : Ev (‖d‖ = ‖X.tail x‖) := by
    apply Ev.all
    intro _
    rw [← X.cons_tail d, X.norm_cons]
    simp [d, axisEvent, vertexAt, X.tail_add, X.tail_sub]
  change K.Bd _ d
  dominance only [hx, h]

section
variable [Ladder]

lemma patch_bd (hr : q ≤ r) (hx : P.near x) : K.Bd (-0.8*l) (x-P.z.1) :=
  (show K.Bd (-0.02*r) _ from hx).mono (by price only [hr])

lemma patch_box (hp : AxisPatch t P) (hx : P.near x) : AxisBox t x :=
  (patch_bd hp.freq hx).sub_tri hp.center

lemma regular [Store] (hx : AxisBox t x) : AxisRegular (chart x) := by
  have h := axis_tail hx
  simp only [X.tail_sub, axisEvent, X.tail_cons] at h
  exact Store.tube.regular_aligned x (by dominance only [h])

variable [Desk]

lemma print_valid (a : ℋ Bool) (hx : K.Bd (-0.8*l) (X.tail w.1)) (hdir : AxisDirected w.2) :
    PrintValid a w := by
  simp only [PrintValid, print_base]
  exact base_valid (focus_box (print_box a 0 hx) hdir) (base_compact _)

lemma valid_none (hx : AxisBox t w.1) (hdir : AxisDirected w.2) :
    Glass.Valid (record none 0) w :=
  base_valid (b := none) (focus_box hx hdir) (base_compact _)

variable [Store]

omit [Desk] in
lemma work_of {u : ℝ} (hu : 1 ≤ u) (hx : AxisBox t x) : Ev (chart x ∈ work u) :=
  (regular hx).work.mono fun h => mono_work hu h

omit [Desk] in
lemma axis_work (hx : AxisBox t x) : Ev (chart x ∈ work 20) :=
  work_of (by norm_num) hx

lemma print_axis (hr : q ≤ r) (hd : z ≤ P.d)
    (hx : K.Bd (-0.8*l) (X.tail P.z.1)) (hdir : AxisDirected P.z.2)
    (a : ℋ Bool) : PrintPatch 20 a P := by
  refine ⟨hd, print_valid a hx hdir, fun y hy => Ev.forall_iff.mpr fun i =>
    axis_work (print_box a i ?_)⟩
  simpa only [X.tail_sub, sub_add_cancel] using (axis_tail (patch_bd hr hy)).add hx

lemma axis_suitable (hp : AxisPatch t P) : Suitable none 20 P :=
  ⟨hp.slope, valid_none hp.center hp.dir, fun _ hx => axis_work (patch_box hp hx)⟩

end

variable {f : ℋ LF} {c : ℝ}

lemma glass_record [Cur] : glass = record none := rfl

lemma axis_diff [Desk] [Ladder] (hf : AxisLow t c f) (hx : AxisBox t x) :
    K.Sym z (-c) ((glass f).film - (glass 0).film) x := by
  simp only [glass_record]
  exact diff (b := none) (hf x hx)

/-! ## Precision

Use ordinary depth-(N+1) calculus, through all the derivatives
needed by the source alignment test. Difference with regular
part can be tracked at precision `fog`.
-/

abbrev fog : ℋ ℝ := K.val ^ (-2*p)

section
variable {E F G ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

structure Gap (f g : ℋ (E → F)) (x : ℋ E) : Prop where
  low : ordinary.Sym depth g x 1 1
  diff : ordinary.Sym depth (fun y => f y - g y) x 1 fog

variable {f g : ℋ (E → F)} {x : ℋ E}

lemma Gap.same (hg : ordinary.Sym depth g x 1 1) : Gap g g x :=
  ⟨hg, by simp only [sub_self]; exact .zero⟩

lemma Gap.pair (h : Gap f g x) {a b : ℋ (E → G)} (hh : Gap a b x) :
    Gap (fun y => (f y, a y)) (fun y => (g y, b y)) x :=
  ⟨h.low.prodMk hh.low, h.diff.prodMk hh.diff⟩

lemma Gap.pre {D κ : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [Axes D κ] [Fintype ι]
    {x : ℋ D} {a : ℋ (D → E)}
    (h : Gap f g (a x)) (ha : ordinary.Drift depth a x 1 1) :
    Gap (fun y => f (a y)) (fun y => g (a y)) x :=
  ⟨h.low.comp ha.fits_one, h.diff.comp ha.fits_one⟩

omit [NormedSpace ℝ F] in
lemma of_fog {a : ℋ F} (ha : ordinary.Dom a fog) : K.Bd (-2*p) a :=
  .of_dom (.of_ordinary ha)

omit [NormedSpace ℝ F] in
lemma cv_fog {a : ℋ F} (ha : ordinary.Dom a fog) : Cv a 0 :=
  (of_fog ha).cv_of_neg (mul_neg_of_neg_of_pos (by norm_num) (Epoch.tiny_pos _))

lemma Gap.cv (h : Gap f g x) {v : F} (hv : Cv (g x) v) : Cv (f x) v :=
  cv_transfer hv (cv_fog h.diff.val)

lemma Gap.first (h : Gap f g x) : ordinary.Sym depth f x 1 1 := by
  simpa only [sub_add_cancel] using (h.diff.mono (cv_fog .refl).dom).add h.low

lemma Gap.after [FiniteDimensional ℝ F] [CompleteSpace G] (h : Gap f g x) {v : F}
    (hv : Cv (g x) v) {q : F → G} (hq : CAt ⊤ q v) :
    Gap (fun y => q (f y)) (fun y => q (g y)) x :=
  ⟨h.low.drift.post_smooth_cv hv (hq.lower le_top),
   h.diff.compare_cv h.first.drift h.low.drift (h.cv hv) hv (hq.lower le_top)⟩

lemma fog_after [FiniteDimensional ℝ F] [CompleteSpace G] {a b : ℋ F} {v : F}
    (ha : ordinary.Dom (a-b) fog)
    (hv : Cv b v) {q : F → G} (hq : CAt ⊤ q v) : ordinary.Dom (q a - q b) fog :=
  have h : Gap (fun _ : ℝ => a) (fun _ => b) 0 := ⟨.const hv.dom, .const ha⟩
  (h.after hv hq).diff.val

lemma Gap.pd_diff (h : Gap f g x) (i : ι) :
    ordinary.Dom (pd i f x - pd i g x) fog := by
  apply (h.diff.bound_one [i] (by simp)).congr
  evt [h.first.uc 1 depth_ge, h.low.uc 1 depth_ge] with hf hg
  exact pd_sub i (CAt.diff1 hf) (CAt.diff1 hg)

/-- Pay depth-many z losses with the smallness margin. -/
lemma fee [Ladder] (h : K.Sym z (-(100*p)) f x) :
    ordinary.Sym depth f x 1 fog := by
  let n := Epoch.num alpha_stage + 1
  rw [show depth = (n : ℕ∞) from by simp [n, depth, cfg]]
  refine ((h.lower le_top).cash_out (by dominance only)).bank ?_
  unfold fog n
  dominance only

end

lemma Gap.grad_diff {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : ℋ (X 4 → F)} (h : Gap f g x) :
    ordinary.Dom (grad4 f x - grad4 g x) fog :=
  Gauge.Dom.pi fun i => h.pd_diff i

/-! ## Eulerian metric comparison and damping

Between low and regular part on the axis, gap via Third.Tune. Thus
equal limits (also first jets); hence constraint still going to
zero and strict damping still applies. -/

abbrev here [Cur] (t : ℝ) : X 4 := chart (axisEvent t)
abbrev part [Cur] : TenF := gPartOn tuned

lemma book [Store] : PartBook tuned :=
  (Store.tape tuned (Ev.all tuned_norm)).part

lemma zone [Store] [Desk] (t : ℋ ℝ) :
    Ev (chartInv (here t) ∈ Spool.plain.slow.zone) := by
  evt [maps.left, (Spool.plain_ok.good Store.margins).zone_axis] with h hz
  rw [here, h]
  exact interior_subset (hz _)

section
open scoped ER.PolyRel.Tactic
variable [Desk] [Store] [Ladder] (t : ℋ ℝ)

lemma part_smooth : Smooth part (here t) :=
  smooth_of ((book.low_lab (zone t)).lower (le_self_add.trans count_le))
    (book.high_lab (zone t)) (by dominance only)

lemma gap_nominal : Gap g0 part (here t) :=
  ⟨(part_smooth t).low,
    ((Store.tube.part t).lower depth_le).bank (by unfold fog; dominance only)⟩

lemma part_limit :
    ∃ m, Cv (part (here t)) m ∧ Cv (g0 (here t)) m ∧ Temporal (unpack m) := by
  obtain ⟨m, hm, ht⟩ := g0_compact (here t)
  refine ⟨m, ?_, hm, ht⟩
  simpa only [sub_sub_cancel, sub_zero] using hm.sub (cv_fog (gap_nominal t).diff.val)

lemma grad_limit :
    ∃ d, Cv (grad4 part (here t)) d ∧ Cv (grad4 g0 (here t)) d := by
  have h := gap_nominal t
  have hd : ordinary.Dom (grad4 part (here t)) 1 := .pi fun i =>
    h.low.bound_one [i] (by simp)
  obtain ⟨d, hd⟩ := hd.exists_cv
  exact ⟨d, hd, cv_transfer hd (cv_fog h.grad_diff)⟩

omit [Epoch] [Desk] [Store] [Ladder] in
lemma constraint_cv {g : ℋ TenF} {m : Ten ℝ} {d : Four (Ten ℝ)} {s : ℋ Frozen} {a : Aux ℝ}
    (hm : Cv (g x) m) (ht : Temporal (unpack m)) (hd : Cv (grad4 g x) d)
    (ha : Cv (s.a x) a) : Cv (s.C g x) (Raw.C m (invTen m) d a) := by
  have hi := ((hm.post continuous_unpack.continuousAt).post
    (Mat.continuousAt_inv ht.lorentz.det)).post continuous_pack.continuousAt
  have h : CAt ⊤ (fun p => Raw.C p.1 p.2.1 p.2.2.1 p.2.2.2) (m, invTen m, d, a) := by
    polysmooth
  exact (cv_pair hm (cv_pair hi (cv_pair hd ha))).post h.continuousAt

omit [Desk] in
lemma here_work : Ev (here t ∈ work 55) :=
  work_of (by norm_num) (axis_center t)

omit [Desk] in
lemma here_tube : Ev (here t ∈ Cyl.tube 1) :=
  (here_work t).mono fun h => h.1

lemma constraint_part : Cv (frozenStar.C part (here t)) 0 := by
  have hc : Cv (frozenStar.C g0 (here t)) 0 := by
    have h : K.g.Dom (frozenStar.C g0 (here t)) (1 * K.val ^ (-50 * theta)) :=
      (Store.nominal.2.1 _ (here_work t)).val
    simp only [one_mul] at h
    exact Scale.Bd.cv_of_neg (.of_dom h) (by price only)
  obtain ⟨m, hm, hm', ht⟩ := part_limit t
  obtain ⟨d, hd, hd'⟩ := grad_limit t
  obtain ⟨a, ha⟩ := (Desk.fir.a_ord _ (here_tube t)).exists_cv
  rw [tendsto_nhds_unique hc (constraint_cv hm' ht hd' ha)]
  exact constraint_cv hm ht hd ha

lemma part_damped :
    Ev (frozenStar.Damped part Region.interior.norms (here t)) := by
  obtain ⟨δ, hδ, h⟩ := Store.strict
  have hm := Metric.tendsto_nhds.mp (cv_fog (gap_nominal t).diff.val) δ hδ
  have hc := Metric.tendsto_nhds.mp (constraint_part t) δ hδ
  evt [h, here_work t, hm, hc] with h hx hm hc
  rw [dist_zero_right, ← dist_eq_norm, dist_comm] at hm
  rw [dist_zero_right] at hc
  exact h _ hx _ _ hm.le hc.le

end

/-! ## In chart coordinates -/

section
variable [Desk] [Store] [Ladder] (t : ℋ ℝ)

lemma axis_optic : Smooth axisGlass.optic (axisEvent t) := by
  have s := chart_stock (axisEvent t)
  exact ((s.jac.pair (s.drive.post (part_smooth t))).then actTen_smooth).pair
    (s.jac.pair (angle_smooth _))

/-- Pull the gap to the two metrics in aligned coordinates. -/
lemma nominal_optic : Gap (glass 0).optic axisGlass.optic (axisEvent t) := by
  have s := chart_stock (axisEvent t)
  have hj := Gap.same s.jac.low
  have ha := Gap.same (angle_smooth (axisEvent t)).low
  have hh := hj.pair ((gap_nominal t).pre (a := chart) s.drive.low)
  obtain ⟨_, hv⟩ := hh.low.val.exists_cv
  unfold glass
  simp only [metric_zero]
  exact (hh.after hv actTen_smooth.contDiffAt).pair (hj.pair ha)

lemma axis_aux : K.Sym z 0 axisGlass.fr.a (axisEvent t) :=
  (nominalTube (b := none) (x := axisEvent t) (here_tube t)).snd.fst

variable {t}

/-- The gap persists under the allowed local LF perturbation. -/
lemma optic_gap (hf : AxisLow t (100*p) f) :
    Gap (glass f).optic axisGlass.optic (axisEvent t) := by
  have hp : ordinary.Sym depth (fun y => (glass f).optic y - (glass 0).optic y)
      (axisEvent t) 1 fog := fee (axis_diff hf (axis_center t)).fst
  have h := nominal_optic t
  exact ⟨h.low, by simpa only [sub_add_sub_cancel] using hp.add h.diff⟩

lemma jet_fog (hf : AxisLow t (100*p) f) :
    ordinary.Dom ((glass f).jet (axisPole t) - axisGlass.jet (axisPole t)) fog := by
  have h := optic_gap hf
  have ha := (fee (axis_diff hf (axis_center t)).snd.fst).val
  have hz : ordinary.Dom (axisCov-axisCov) fog := by
    simp only [sub_self]
    exact .zero
  exact (h.diff.val.prodMk hz).prodMk (h.grad_diff.prodMk ha)

end

/-! ## The central direction and its transport -/

omit [Epoch] in
lemma axis_directed : AxisDirected axisCov := by
  change Cv (dir axisCov) axisCov
  simp only [dir_axis]
  exact cv_const

lemma axis_exp (t : ℝ) :
    axisPoint t = ((axisPole t).1, Real.exp (-κ*t) • (axisPole t).2) := by
  simp [axisPoint, axisPole, axisCov, ← X.cons_smul]

lemma axisPoint_dir (t : ℋ ℝ) : AxisDirected (axisPoint t).2 := by
  refine cv_const.congr_ev (Ev.all ?_)
  intro _
  have he : ‖(axisPoint t).2‖ = Real.exp (-κ*t) := by
    simp [axisPoint, X.norm_cons, (Real.exp_pos _).le]
  change axisCov = ‖(axisPoint t).2‖⁻¹ • (axisPoint t).2
  rw [he, axis_exp]
  dsimp only
  rw [inv_smul_smul₀ (Real.exp_pos _).ne']
  rfl

section
variable [Desk] [Store] [Ladder] (t : ℋ ℝ)

lemma safe_axis {ξ : ℋ (X 3)} (hξ : AxisDirected ξ) :
    Safe none part (axisEvent t, ξ) where
  focus := focus_box (axis_center t) hξ
  work := here_tube t
  compact := by
    obtain ⟨m, hm, _, ht⟩ := part_limit t
    exact ⟨m, hm, ht⟩
  smooth := (part_smooth t).high.uc 1 le_top
  damping := part_damped t
  low := (axis_optic t).low.fst.lower depth_ge

lemma light_axis : Light axisGlass (axisPole t) :=
  (safe_axis t axis_directed).light

lemma reg_axis : Ev (axisGlass.Reg (axisPole t)) :=
  (light_axis t).reg.mono fun h => h.1

lemma limit_axis : ∃ s, Cv (axisGlass.jet (axisPole t)) s ∧ Glass.good s.1 := by
  simpa only [axisPole, dir_axis] using (light_axis t).limit

lemma view_axis : ∃ v, Cv (axisGlass.view (axisPole t)) v ∧ Glass.good v := by
  obtain ⟨s, hs, hg⟩ := limit_axis t
  exact ⟨s.1, hs.post continuous_fst.continuousAt, hg⟩

-- Take advantage of homogeneity to work with axisPole (fixed frequency).

lemma center_rep :
    Ev (axisMatrix t = Glass.jetFn Glass.turn (axisGlass.jet (axisPole t)) - 1) := by
  evt [reg_axis t] with h
  change axisGlass.turn (axisPoint t) - 1 = _
  rw [axis_exp, Glass.turn_ofJet.dil₀ h (Real.exp_pos _), Glass.turn_ofJet.eq h]

lemma center_eq :
    Ev (axisMatrix = fun s => Glass.jetFn Glass.turn (axisGlass.jet (axisPole s)) - 1) :=
  (Ev.forall_iff.mpr center_rep).mono fun h => funext h

variable {t}

lemma perturbed_reg (hf : AxisLow t (100*p) f) : Ev ((glass f).Reg (axisPole t)) := by
  obtain ⟨s, hs, hg⟩ := limit_axis t
  have hj := cv_transfer hs (cv_fog (jet_fog hf))
  have hr := (hj.post continuous_fst.continuousAt).ev (Glass.good_near hg)
  evt [hr, jac_row, (optic_gap hf).first.uc 1 depth_ge] with hr hj hd
  exact ⟨Glass.good_view.mp (hr (hj _)), hd, Eventually.of_forall hj⟩

lemma axis_turn (hf : AxisLow t (100*p) f) :
    K.Bd (-2*p) ((glass f).turn (axisPole t) - 1 - axisMatrix t) := by
  obtain ⟨s, hs, hg⟩ := limit_axis t
  apply (of_fog (fog_after (jet_fog hf) hs (Glass.turn_ofJet.reg hg))).congr
  evt [center_rep t, perturbed_reg hf] with he hr
  rw [he, Glass.turn_ofJet.eq hr, sub_sub_sub_cancel_right]

end

section
variable [Desk] [Store] [Ladder]

lemma jet_sym (t : ℋ ℝ) :
    K.Sym z 0 (fun s => axisGlass.jet (axisPole s)) t := by
  have hd : K.Wander z (-z) axisEvent t :=
    (drive_id t).zCap.xcons (.const Cyl.focus)
  have ho := axis_optic t
  have hg : K.Sym z 0 (grad4 axisGlass.optic) (axisEvent t) :=
    .pi fun i => ho.pd i
  have hc : K.Sym z 0 (fun _ => axisCov) t := .kconst (by dominance only)
  exact ((hd.kthen ho.zCap).prodMk hc).prodMk (hd.kthen (hg.prodMk (axis_aux t)))

lemma axis_sym (t : ℋ ℝ) : K.Sym z 0 axisMatrix t := by
  obtain ⟨s, hs, hg⟩ := limit_axis t
  have hj := zpost (jet_sym t) hs (Glass.turn_ofJet.reg hg)
  exact (hj.sub (.kconst (y := 1) (by dominance only))).congr
    (center_eq.mono fun h => h ▸ EventuallyEq.rfl)

omit [Ladder] in
lemma axis_coeff_periodic :
    Ev (Cyl.Periodic axisGlass.optic Δ ∧ Cyl.Periodic axisGlass.fr.a Δ) := by
  evt [maps.periodic_chart, maps.periodic, book.per_gPart, Desk.fir.now, low.periodic]
    with hc hu hp h hg
  obtain ⟨ha, he⟩ := periodic_geometry hc hu
  constructor
  · change Cyl.Periodic (fun x => (actTen (aperture x).1
      (gPartOn tuned (chart x)), (extra x).1)) Δ
    intro x
    dsimp only
    rw [ha, he, chart_add hc, hp]
  · intro x
    exact congrArg (fun z => z.2.1) (nominal_periodic hc hu h hg x)

lemma axis_periodic : Ev (Function.Periodic axisMatrix Δ) := by
  evt [axis_coeff_periodic, center_eq] with hp he
  obtain ⟨ho, ha⟩ := hp
  rw [he]
  intro t
  have hx : axisEvent (t+Δ) = axisEvent t + X.cons Δ 0 := by
    simp [axisEvent, ← X.cons_add]
  have hh : Cyl.Periodic (grad4 axisGlass.optic) Δ :=
    fun x => funext fun i => Function.Periodic.pd ho i x
  simp only [Glass.jet, Glass.view, axisPole, hx]
  rw [ho, ha, hh]

end

/-! ## Alignment: path -/

lemma alignment [Store] (t : ℋ ℝ) :
    Ev (Wedge.skew cfg rates (fun y => tensor axisGlass.g (X.cons t y)) = 0) := by
  evt [book.part_tracks.aligned] with ha
  change Wedge.skew _ _ (fun y => tensor (pullTen chart part) (X.cons t y)) = _
  simp only [tensor_pullTen]
  exact ha t

lemma point_deriv (t : ℝ) :
    HasDerivAt axisPoint (X.cons 1 0, Real.exp (-κ*t) • X.cons κ 0) t := by
  have hd : HasDerivAt (fun t => -Real.exp (-κ*t)) (Real.exp (-κ*t)*κ) t := by
    simpa using! ((hasDerivAt_id' t).const_mul (-κ)).exp.neg
  rw [← X.cons_smul, smul_zero]
  exact ((hasDerivAt_id' t).xcons (hasDerivAt_const t Cyl.focus)).prodMk
    (hd.xcons (hasDerivAt_const t 0))

section
variable [Desk] [Ladder] [Store]

lemma axis_path (t : ℋ ℝ) : Ev (HasDerivAt axisPoint (axisGlass.path (axisPoint t)) t) := by
  evt [alignment t, reg_axis t] with ha hr
  have hv := Wedge.rhs_axis ha hr.clear.temporal
  have he : axisGlass.path (axisPole t) = (X.cons 1 0, X.cons κ 0) := by
    simp only [Glass.path, axisPole, axisEvent, axisCov, X.cons_zero, X.tail_cons, hv]
    rw [Store.kappa]
  rw [axis_exp, Glass.path_dil _ _ (Real.exp_pos _), he]
  exact point_deriv t

lemma axis_damped {s : ℋ ℝ} (hw : K.Bd 0 (t-s)) :
    Damped axisGlass axisPoint s t := by
  refine damped (b := none) (g := part) (D := 1) hw (fun r _ => ?_)
  refine ⟨safe_axis r (axisPoint_dir r), (axis_path r).mono fun h => ⟨h, ?_⟩, ?_, ?_⟩
  · exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr (fun y =>
      (point_deriv y).continuousAt)) |>.contDiffAt
  · simp only [axisPoint, Glass.n, X.cons_zero, neg_neg, one_mul]
    exact .refl
  · simp only [axisPoint, Glass.n, X.cons_zero, neg_neg, one_mul]
    exact .refl

end

/-! ## Alignment: source read

The contact Hamiltonian on a slice has a finite read whose vanishing
difference from target expresses alignment. We transfer the exact
condition on the regular part: because it's a depth-jet test and we
still have the gap after taking the contact Hamiltonian.
-/

def slice (t : ℝ) (u : Source.Stage) : X 4 := X.cons t u.1

def freq (u : Source.Stage) : X 3 := -X.cons 1 u.2

def sight (G : Glass) (t : ℝ) (u : Source.Stage) : Glass.View :=
  (G.optic (slice t u), freq u)

def contact (G : Glass) (t : ℝ) (u : Source.Stage) : ℝ :=
  Wedge.contact (tensor G.g (slice t u)) u.2

omit [Epoch] in
lemma freq_pole : freq Source.pole = axisCov := by simp [freq, Source.pole, axisCov, ← X.cons_neg]

omit [Epoch] in
lemma sight_pole (G : Glass) (t : ℝ) :
    sight G t Source.pole = G.view (axisPole t) := by
  rw [sight, freq_pole]
  rfl

omit [Epoch] in
lemma contact_at (G : Glass) (t : ℝ) :
    (fun u => -G.ham (FVec.testAt (axisEvent t) u)) = contact G t := by
  funext u
  change -G.ham (_, _) = -G.ham (slice t u, freq u)
  rw [axisEvent, ← X.cons_add, add_zero, add_sub_cancel]
  rfl

section
variable [Desk] [Store] [Ladder]

lemma sight_gap (hf : AxisLow t (100*p) f) :
    Gap (sight (glass f) t) (sight axisGlass t) Source.pole := by
  have hi := (CvJet.id (k := depth) (cv_const (a := Source.pole))).sym
  have hd : ordinary.Drift depth (slice t) Source.pole 1 1 :=
    (Gauge.Drift.const t).xcons hi.drift.fst
  have hc : ordinary.Sym depth freq Source.pole 1 1 :=
    ((Gauge.Sym.const (.const (1 : ℝ))).xcons hi.snd).neg
  have hg : Gap (glass f).optic axisGlass.optic (slice t Source.pole) := optic_gap hf
  exact (hg.pre hd).pair (.same hc)

lemma contact_gap (hf : AxisLow t (100*p) f) :
    Gap (contact (glass f) t) (contact axisGlass t) Source.pole := by
  obtain ⟨v, hv, hg⟩ := view_axis t
  simp only [← sight_pole] at hv
  exact (sight_gap hf).after hv (Glass.ham_ofPoint.reg hg).neg

lemma axis_read (hf : AxisLow t (100*p) f) :
    K.Bd (-2*p) (Source.read cfg (fun u => -(glass f).ham (FVec.testAt (axisEvent t) u))
      - (Source.target cfg rates).1) := by
  simp only [contact_at]
  apply of_fog
  apply Gauge.Dom.pi
  intro i
  have h := contact_gap hf
  have hi : i.word.length ≤ depth := by exact_mod_cast i.word_len
  apply (h.diff.bound_one _ hi).congr
  let n := cfg.N + 1
  have hn : (n : ℕ∞) = depth := by simp [depth, n]
  evt [alignment t, h.first.uc n hn.le, h.low.uc n hn.le] with he h₁ h₂
  rw [hn] at h₁ h₂
  have he' : Source.read cfg (contact axisGlass t) = (Source.target cfg rates).1 :=
    sub_eq_zero.mp he
  rw [← he', ← Source.read_sub cfg h₁ h₂]
  exact (Source.read_pds cfg (h₁.sub h₂) i).symm

end

/-! ## Nondegenerate cross coefficient

In the near-axis box, the glass metric has the same limit as the
regular part on the axis. There axial velocity is zero by alignment,
so the normalized wave time-longitudinal cross entry is nonzero by
positivity of axial E.
-/

section
variable [Desk] [Store] [Ladder]

lemma box_base (hx : AxisBox t x) :
    Cv ((glass 0).optic x - (glass 0).optic (axisEvent t)) 0 := by
  simp only [glass_record]
  refine (Scale.Bd.wander_lip (a := 0) (d := z) hx (fun y hy => ?_)).cv_of_neg (by price only)
  exact (nominal (b := none) (x := y) (axis_work hy)).fst.drift

lemma axis_axial (t : ℋ ℝ) :
    Ev (Wedge.axialV (tensor axisGlass.g (axisEvent t)) = 0) := by
  evt [alignment t, reg_axis t] with ha hr
  exact Wedge.axialV_axis ha hr.clear.temporal

lemma box_metric (hf : AxisLow t c f) (hc : 0 < c) (hx : AxisBox t x) :
    ∃ m, Cv (tensor (glass f).g x) m ∧ Temporal m ∧ Wedge.axialV m = 0 := by
  obtain ⟨v, hv, hg⟩ := view_axis t
  let m := unpack v.1.1
  have ht : Temporal m := hg.metric
  have hw := hv.post continuous_fst.continuousAt
  have hm : Cv (tensor axisGlass.g (axisEvent t)) m :=
    (hw.post continuous_fst.continuousAt).post continuous_unpack.continuousAt
  refine ⟨m, ?_, ht, ?_⟩
  · have h₁ := cv_transfer ((nominal_optic t).cv hw) (box_base hx)
    have h₂ : Cv ((glass f).optic x) v.1 :=
      h₁.perturb_bd (axis_diff hf hx).fst.kval (neg_neg_of_pos hc)
    exact (h₂.post continuous_fst.continuousAt).post continuous_unpack.continuousAt
  · exact tendsto_nhds_unique
      ((hm.post (Wedge.axialV_reg ht).continuousAt).congr_ev (axis_axial t))
      cv_const

lemma box_drift (hf : AxisLow t c f) (hc : 0 < c) (hx : AxisBox t x) :
    K.Mag 0 (((glass f).wave x).p.d 0) := by
  obtain ⟨m, hm, ht, he⟩ := box_metric hf hc hx
  have he' : Wedge.contact m 0 = 0 := congrFun he 0
  have hp := Wedge.axialE_pos ht
  rw [Wedge.axialE, he', sub_zero] at hp
  have hw := hm.post ht.cAt_wpOf.continuousAt
  have hj : Continuous (fun p : Wave.WP => p.d 0) :=
    (continuous_apply 0).comp continuous_snd
  change K.Mag 0 ((Wave.wpOf (tensor (glass f).g x)).d 0)
  have hcv := hw.post hj.continuousAt
  exact Scale.Mag.of_tendsto hcv (neg_ne_zero.mp hp.ne')

lemma axis_content (hf : AxisLow t c f) (hc : 0 < c) : AxisContent t f where
  field y hx := by
    simp only [glass_record]
    exact field (b := none) (x := y) (axis_work hx) (hf _ hx) hc
  time := jac_row
  valid _ hx hd := by
    simp only [glass_record]
    exact valid (valid_none hx hd) (hf _ hx) hc
  drift _ hx := box_drift hf hc hx
  fits hp := by
    simp only [glass_record]
    exact fits (axis_suitable hp) (fun x hx => hf x (patch_box hp hx)) hc

/-! ## Invocation -/

lemma flight_result : FlightFilm where
  toFilmKit := result
  axis_work := axis_work
  axis_diff hf _ hx := axis_diff hf hx
  axis_content := axis_content
  axis_plot {t y} hx f hp := by
    simp only [glass_record]
    exact plot (b := none) (x := y) (f := f) (axis_work hx) hp
  axis_arc hp _ _ hf hc hplot := by
    simp only [glass_record]
    exact arc (axis_suitable hp)
      (fun s hs x hx => hf s hs x (patch_box hp hx)) hc
      (fun x hx => hplot x (patch_box hp hx))
  axis_clean hp _ _ _ hf hc he := by
    simp only [glass_record]
    exact clean fun x hx =>
      let hx := patch_box hp hx
      pure (b := none) (x := x) (axis_work hx) (hf x hx) hc he
  axis_read := axis_read
  axis_turn := axis_turn
  axis_sym := axis_sym
  axis_periodic := axis_periodic
  axis_damped := axis_damped
  print_axis := print_axis
  print_valid a _ hx hd := print_valid a hx hd
  probe_damped i e _ _ hs ht := probe_damped e i hs ht
  probe_patch := probe_patch
  probe_valid e _ ht _ hx hd := probe_valid e ht hx hd

end

end Axis

end FilmWork

end

-- end internal

open scoped Tactic.Generic
open FilmWork -- internal

/-- Branch patch applicability, central transport and alignment
on axis and probe flights. -/
public theorem flightFilm : Usually FlightFilm := /-impl-/ by
  generic e =>
    have : Ladder := demand% ladder
    have : Desk := demand% Desk.usually
    have : Store := demand% Store.usually
    exact flight_result

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
