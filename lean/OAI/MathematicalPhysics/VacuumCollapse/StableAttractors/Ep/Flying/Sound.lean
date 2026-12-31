module

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.ComFlip
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Flying.Pose
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpaceSlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Shell.ShellHam
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.ShellCov
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.CoordsCot
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.X.CalcXTime
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCholesky
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeCenter

/-!
# Comoving shells for trajectory inputs

This is the ordinary and high forward shell calculus used on a Dive
(nominal) and Flight (plotted).

All charts here are centered in time. Geometry factors into
`com` (“keel” here), the pose chart (called the chart), their
composition (ship), and the packed field with indices still
referring to the master chart. We always form the pulled-back
metric used as input to `Wedge.Shell` in aligned. The skin/weave
setup lets us evaluate it without using the inverse chart.

* Dive: through 300 ordinary derivatives at negative times.
  On a small tube, all aligned inputs have ordinary cost 1.
  For shells cold in this ordinary test, use these also along
  the chord. Exact skew cancellation from station.
* Track: as a result, the nominal reference bounds. Movement
  from the starting key is negligible at freezing depths.
* Three shells: the respective tiers use caps 1, R, large
  and prices already discounted. For aligned inputs we can
  estimate at all tiers using a Net and free derivatives
  (Crew).
* Flight: estimates that do not require the split of the host
  field. Pose machinery keeps us over a dry or iced input point.
* Packet: split estimates to be verified from queries of the
  host field. Net estimates of real field and witness field,
  through the middle comparison field; exact skew cancellation.
  This is all we need: we pin down the witness metric to a
  compact range on cold chords using the depth gain. We can
  assemble `Shell` inputs through the tiers, and conclude
  TailGear and input estimates for the trajectories.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Flying

set_option autoImplicit false
open scoped Accelerate
open Set Function Filter Topology

open scoped Dominance Price
open Ribbon Ribbon.Launch Gauge Wedge Cyl Rail ER

attribute [local instance] Wheel.sb Wheel.ready' Wheel.ladder

variable [Epoch] {n : ℕ} {D : Reed n} {A : ℋ Rail}
  {x y : ℋ (X 4)} {t r : ℋ ℝ}

section equations

abbrev keel : X 4 → X 4 := com focus rates 0
abbrev floorD (t : ℝ) := depth rates 0 t
abbrev root (x : X 4) := X.cons (x 0) focus
abbrev cloth (L : Loom) : GField := tensor L.aligned

/-- Form an aligned metric from the cloth (the components in master
evaluated in aligned). -/
abbrev weave (f : GField) (L : Loom) : GField :=
  fun y => (f y).pull (jac L.chart y)
abbrev skin (L : Loom) : GField := weave (cloth L) L

def shear (a : X 3) : Mat 4 :=
  Mat.prepend 1 (rates.κ • (wt rates * (a - focus))) (Mat.one 3)

abbrev posts (L : Loom) (y : X 4) : Mat 4 :=
  (jac L.chart y).mm (shear (X.tail y))

lemma keel_reg (x) : CAt ⊤ keel x := com_reg _ _ _ _
lemma keel_det (x : X 4) : (jac keel x).det ≠ 0 :=
  (chart_com (k := ⊤) ..).det

variable {A : Rail} {L : Loom} {x : X 4}

lemma moving (hp : DifferentiableAt ℝ (L.center A.c.center).chart (keel x)) :
    (A.launch L).moving x = pullMetric keel (skin (L.center A.c.center)) x := by
  simp only [Launch.moving, Rail.launch, Rail.map, pullMetric]
  rw [jac_comp hp ((keel_reg x).diff le_top), Mat.pull_mm]
  rfl

lemma columns (hd : floorD (x 0) = A.c.s.d (x 0))
    (hp : DifferentiableAt ℝ (L.center A.c.center).chart (keel x)) :
    A.columns L x = posts (L.center A.c.center) (keel x) := by
  ext i j
  have h (k) : jac keel x k j =
      shear (X.tail (keel x)) k j * A.columnScale (x 0) j := by
    cases k using Fin.cases <;> cases j using Fin.cases <;>
      simp [shear, Mat.prepend, Mat.one_apply, jac_apply, keel, columnScale, pd_com_time,
        pd_com_succ, ← hd, Pi.single_apply]
  have p : A.columnScale (x 0) j ≠ 0 := by
    cases j using Fin.cases
    · simp [columnScale]
    · rw [columnScale, X.cons_succ, Span.d]
      positivity
  apply (div_eq_iff p).mpr
  rw [Rail.map, jac_comp hp ((keel_reg x).diff le_top)]
  simp only [posts, Mat.mm, h, Finset.sum_mul, mul_assoc]

lemma cross : A.crossSection L (x 0) = posts (L.center A.c.center) (root x) := by
  simp [crossSection, posts, root, shear, Mat.prepend_one, Mat.mm_one]

abbrev scale := scaledCov rates 0

lemma model (h : A.c.s.κ = rates.κ ∧ A.c.s.α = αs rates)
    (hp : DifferentiableAt ℝ (L.center A.c.center).chart (keel x)) :
    A.model L x = scale (skin (L.center A.c.center)) x := by
  have e : A.c.s.d (x 0) = depth rates 0 (x 0) := by simp [depth, Span.d, h]
  have q : A.q (x 0) = sVec rates (depth rates 0 (x 0)) := by
    unfold Rail.q sVec tVec Span.ti
    rw [e, h.2, show (0.5 : ℝ) = 1 / 2 by norm_num]
  ext i j
  simp only [Rail.model, scale, scaledCov, e, q, moving hp, keel]
  ring

end equations

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [Epoch] in
@[elab_without_expected_type]
lemma post [FiniteDimensional ℝ E]
    {f : ℋ (X 4 → E)} {k : ℕ∞} (h : ordinary.Sym k f x 1 1)
    {g : E → F} (d : ContDiff ℝ (⊤ : ℕ∞) g) :
    ordinary.Sym k (fun y => g (f y)) x 1 1 := by
  obtain ⟨z, c⟩ := h.val.exists_cv
  let := Axes.ofBasis (Module.finBasis ℝ E)
  exact pass h.drift ((CvJet.fixed d.contDiffAt c).sym.lower le_top)

def Basin (g : ℋ (Mat 4)) := ∃ g₀, Temporal g₀ ∧ Cv g g₀

namespace Basin
variable {g : ℋ (Mat 4)} (h : Basin g)
include h

lemma pull [Wheel] {L : ℋ Loom} (b : Poised L) :
    Basin (g.pull (jac L.chart x)) := by
  obtain ⟨J, u, w, j⟩ := b.jac_range x
  obtain ⟨a, o, c⟩ := h
  have v := Oriented.pull o u
  rw [w] at v
  exact ⟨_, v, Cv.post (c.prodMk_nhds j) Mat.smooth_pull.continuous.continuousAt⟩

omit [Epoch]

lemma size : ordinary.Dom (temporalSize g) 1 := by
  obtain ⟨_, o, c⟩ := h
  exact (c.post o.temporalSize_cont).dom

lemma temporal (p : Ev g.Symm) : Ev (Temporal g) := by
  obtain ⟨_, o, c⟩ := h
  evt [p, c.ev o.eventually] with s f
  exact f s

lemma near {f : ℋ (Mat 4)} (d : Fleck f g) : Basin f := by
  obtain ⟨a, o, c⟩ := h
  exact ⟨a, o, d.cv_of c⟩

lemma det : ordinary.Dom (1 : ℋ ℝ) g.det := by
  obtain ⟨_, o, c⟩ := h
  exact Cv.lower_dom (c.post Mat.smooth_det.continuous.continuousAt) o.1.det

omit h in
lemma nbhd {x : ℋ E} {f : ℋ (E → Mat 4)} {k : ℕ∞}
    (h : Basin (f x)) (p : UCAt k f x) (q : Ev (∀ z, (f z).Symm)) :
    Ev (∀ᶠ z in 𝓝 x, Temporal (f z)) := by
  evt [h.temporal (q.mono (fun s => s _)), p 0 (by simp), q] with t c s
  filter_upwards [c.continuousAt.eventually t.eventually] with z e using e (s z)

end Basin

/-! ## Centering -/

section

variable (L : Loom) (c : ℝ)

lemma jac_shift (x : X 4) :
    jac (L.center c).chart x = jac L.chart (x + X.cons c 0) := by
  rw [show (L.center c).chart = fun z => L.chart (z + X.cons c 0) - X.cons c 0 from
    funext fun z => eq_sub_of_add_eq (L.chart_center c z).symm]
  unfold jac
  rw [fderiv_sub_const, fderiv_comp_add_right]

lemma aligned_shift (x : X 4) :
    (L.center c).aligned x = L.aligned (x + X.cons c 0) :=
  congrArg L.G (L.chart_center c x).symm

lemma skin_shift (t : ℝ) (a : X 3) :
    skin (L.center c) (X.cons t a) = skin L (X.cons (t + c) a) := by
  simp only [skin, weave, cloth, tensor, aligned_shift, jac_shift, ← X.cons_add_time]

end

variable [Wheel]

abbrev basis (A : ℋ Rail) : ℋ Loom := baseLoom.center A.c.center

lemma poise (A : ℋ Rail) : Poised (basis A) := poised.center _

lemma skew_here (A : ℋ Rail) :
    Ev (∀ t, skew cfg rates (fun a => skin (basis A) (X.cons t a)) = 0) := by
  evt [Wheel.winds, Wheel.vs] with h r
  intro t
  simp only [basis, skin_shift]
  rw [← r]
  exact h.skew_zero _

def Cove (x : ℋ (X 4)) : Prop := Ev (rad x < 0.75)
namespace Cove
variable (h : Cove x) (A : ℋ Rail)
include h

section
omit [Epoch] [Wheel]

lemma abs : Cove (x + A.c.offset) := by
  unfold Cove
  evt [h]
  change rad (echo .inner A.c.center _) < _
  rw [rad_echo]; assumption

lemma tube_mem : Ev (x ∈ tube 1) := by
  evt [h] with i
  exact i.le.trans (by norm_num)

lemma clock : Ev (mix .inner =ᶠ[𝓝 x] fun _ => dtCov) := by
  evt [h] with i
  exact (continuous_rad.continuousAt.eventually (gt_mem_nhds i)).mono fun _ j =>
    mix_inner j.le

end

lemma sym : ordinary.Sym level (basis A).ambient.metric x 1 1 :=
  (StationBounds.G .inner _ (h.abs A).tube_mem).translate

lemma basin : Basin ((basis A).ambient.metric x) :=
  (StationBounds.safe .inner _ (h.abs A).tube_mem).exists_cv

lemma germ : Ev (A.nominal.G =ᶠ[𝓝 x] (basis A).ambient.metric) := by
  evt [h.abs A] with i
  filter_upwards [(continuousAt_id.add_const A.c.offset).eventually (base_germ i)]
    with z e using congrArg unpack e

lemma nominal : Basin (A.nominal.G x) := by
  obtain ⟨a, o, c⟩ := h.basin A
  exact ⟨a, o, c.congr' ((h.germ A).mono (fun i => i.self_of_nhds.symm))⟩

lemma temporal : Ev (TemporalAt 3 A.nominal.G x) := by
  have p := (h.sym A).congr (h.germ A)
  evt [p.uc 3 ((by decide : (3 : ℕ∞) ≤ 4).trans lev4),
    (h.nominal A).nbhd p.uc (.all (fun _ => unpack_symm _))]
  exact ⟨‹_›, ‹_›⟩
end Cove

abbrev steps : ℕ∞ := ↑(cfg.N + 500)
lemma steps_ok : steps + 1 ≤ level := by
  unfold steps
  exact_mod_cast (by have := level_ge; omega : cfg.N + 500 + 1 ≤ level)
lemma steps_level : steps ≤ level := le_self_add.trans steps_ok
omit [Wheel] in
lemma step300 : 300 ≤ steps := by
  unfold steps
  exact_mod_cast (by omega : 300 ≤ cfg.N + 500)

def Road (A : ℋ Rail) (y : ℋ (X 4)) : Prop := Cove ((basis A).chart y)

namespace Road
variable (h : Road A y)
include h

omit [Wheel] in
lemma cove : Cove ((basis A).chart y) := h

lemma fabric : ordinary.Sym level (cloth (basis A)) y 1 1 :=
  pass ((poise A).fw y) (h.cove.sym A)

lemma basin : Basin (skin (basis A) y) :=
  (h.cove.basin A).pull (poise A)

lemma metric : ordinary.Sym steps (skin (basis A)) y 1 1 :=
  post ((h.fabric.lower steps_level).prodMk (drift_jac ((poise A).fw y) steps_ok))
    Mat.smooth_pull

lemma temporal : Ev (∀ᶠ z in 𝓝 y, Temporal (skin (basis A) z)) :=
  h.basin.nbhd h.metric.uc (.all fun _ => (unpack_symm _).pull _)

end Road

/-! ## The plain (ordinary) shell -/

def buoy (x : ℋ (X 4)) : Shell 0 where
  G := ordinary
  k := 301
  c := cfg
  b := rates
  τc := 0
  p := 0
  x := x
  pc := 1
  R := 1
  cap := 1

abbrev On (x y : ℋ (X 4)) := (buoy x).On y

abbrev boost (x : ℋ (X 4)) : ℋ ℝ := dep x ^ shellGain rates
lemma slope_ord : shellGain rates ≤ αs rates 0 := by
  obtain ⟨p, r, _⟩ := gains
  unfold shellGain at *
  linarith

namespace Dive
variable (h : Dive A t x)
include h

lemma ok : (buoy x).Ok where
  rates := Wheel.rg
  depth := by change ordinary.Dom (dep x) 1; dominance only [h.dpos, h.dle]
  position := h.tight
  reg := .refl
  bound _ := .refl

lemma slope_pays : ordinary.Dom (dep x ^ αs rates 0) (boost x) := by
  unfold boost; dominance only [h.dpos, h.dle, slope_ord]

lemma keel_gap :
    ordinary.Sym ⊤ (fun z => keel z - root z) x 1 (boost x) :=
  h.ok.map_gap.mono h.slope_pays

lemma boost_le : ordinary.Dom (boost x) 1 := by
  unfold boost; dominance only [h.dpos, h.dle, gains.1.trans gains.2.1]

lemma chord_dist (hy : On x y) : ordinary.Dom (y - root x) (boost x) := by
  have p : Ev (‖y - root x‖ ≤ ‖keel x - root x‖) := by
    evt [hy.dist] with i
    rw [dist_eq_norm, dist_eq_norm] at i
    exact i
  exact h.keel_gap.val.mono_left p

lemma chord_tight (hy : On x y) : Tight y := by
  have q := ((h.chord_dist hy).trans h.boost_le).clm (X.tailL 3)
  have p : ordinary.Dom (X.tail (root x)) 1 := by simp only [root, X.tail_cons]; exact .const _
  change ordinary.Dom (X.tail y - X.tail (root x)) 1 at q
  simpa using q.add p

lemma keel_tight : Tight (keel x) := h.chord_tight (buoy x).on_y

omit [Epoch] [Wheel] h in
lemma root_drift : ordinary.Drift ⊤ root x 1 1 :=
  ((Drift.id.apply 0).prodMk (.const focus)).clm glue

lemma keel_drift : ordinary.Drift ⊤ keel x 1 1 := by
  simpa using ((h.keel_gap.mono h.boost_le).drift.add root_drift)

lemma map_drift : ordinary.Drift level A.nominal.C x 1 1 :=
  passing (h.keel_drift.lower le_top) ((poise A).fw (keel x))

omit [Wheel] in
lemma isDeep : Ev (A.nominal.Deep t A.key) :=
  (h.toPilot.deep _ h.reach h.early).1.mono fun i => i.1

lemma map_halo : Fleck (A.nominal.C x) (point A t) := by
  have p := fleck_move h.fleck.symm fun _ hz => (h.near hz).map_drift.lower lev1
  refine p.symm.trans (.of_eq ?_)
  evt [h.isDeep] with d
  exact (congrArg Prod.fst d.push).symm

lemma r61 : Ev (rad (A.nominal.C x) ≤ 0.61) :=
  rad_near (Dive.inner h) h.map_halo (by norm_num)

lemma road : Road A (keel x) :=
  h.r61.mono fun i => i.trans_lt (by norm_num)

lemma cold_road (c : ¬ (buoy x).Warm) (hy : On x y) : Road A y := by
  have gap (z : ℋ (X 4)) (hz : On x z) : Cv (z - root x) 0 := by
    apply cv_zero_iff.mpr
    simpa only [dist_eq_norm] using! h.ok.cold hz c
  have d : Cv (y - keel x) 0 := by
    simpa using! (gap _ hy).sub (gap _ (buoy x).on_y)
  refine rad_lt h.r61 ?_ (by norm_num)
  exact (dom_seg (x := y) (y := keel x) (fun z _ => ((poise A).fw z).lower lev1)).cv_zero
    (by simpa using d.norm)

omit h in
abbrev innerSkin (A : ℋ Rail) : ℋ GField := skin (basis A)

lemma main (c : ¬ (buoy x).Warm) : (buoy x).Main (fun _ => innerSkin A) := by
  apply Shell.plainMain h.ok
  · intro z hz
    have p := h.cold_road c hz
    refine ⟨p.metric.lower ?_, p.temporal, p.basin.size⟩
    change 301 + (cfg.N : ℕ∞) + 2 ≤ steps
    unfold steps
    exact_mod_cast (by omega : 301 + cfg.N + 2 ≤ cfg.N + 500)
  exact (skew_here A).mono fun f => Eventually.of_forall f

lemma clean : (buoy x).Pass 1 (fun _ => innerSkin A) where
  tame := ⟨h.road.temporal.mono (fun e =>
    (show ContinuousAt Prod.snd ((buoy x).p, keel x) from continuousAt_snd).eventually e),
    h.road.basin.size⟩
  fine := by
    refine Shell.fine_of_sym (s := 1) h.ok 1 .refl .refl ?_ ?_
    · exact Shell.sym_lift (h.road.metric.lower (by
        change (301 : ℕ∞) + 1 ≤ steps
        unfold steps
        exact_mod_cast (by omega : 301 + 1 ≤ cfg.N + 500)))
    simp only [one_pow, mul_one]
    exact .refl
  cold c := ⟨_, (h.main c).input 1⟩

section
omit h
variable (A x)
lemma pose_germ : Ev (∀ᶠ z in 𝓝 x, DifferentiableAt ℝ (basis A).chart (keel z)) := by
  evt [((poise A).fw (keel x)).uc 1 lev1] with f
  exact (keel_reg x).continuousAt.eventually
    (f.ev_nat.mono fun _ d => d.diff1)

lemma jac_map : Ev (StableAttractors.jac A.nominal.C x =
    (StableAttractors.jac (basis A).chart (keel x)).mm (StableAttractors.jac keel x)) := by
  evt [pose_germ A x] with p
  exact jac_comp p.self_of_nhds ((keel_reg x).diff le_top)

end

lemma chart : Ev (A.nominal.Chart x) := by
  obtain ⟨j, u, _, cv⟩ := (poise A).jac_range (keel x)
  evt [h.map_drift.uc 4 lev4, h.road.cove.temporal A, h.road.cove.clock, jac_map A x,
    (cv.post Mat.smooth_det.continuous.continuousAt).ev (eventually_ne_nhds u)] with f g c m d
  refine ⟨f, ?_, Eventually.of_forall fun _ => rfl, g, c⟩
  rw [m, Mat.det_mm]
  exact mul_ne_zero d (keel_det _)

lemma moving_germ :
    Ev (A.nominal.moving =ᶠ[𝓝 x] pullMetric keel (innerSkin A)) := by
  evt [pose_germ A x, h.chart, h.road.cove.germ A] with p c g
  filter_upwards [p, c.smooth.continuousAt.eventually g] with z hp e
  calc
    _ = (A.launch baseLoom).moving z := congrArg (fun f => Mat.pull f _) e
    _ = _ := moving hp

end Dive

omit [Epoch] [Wheel] in
lemma zero_slot {i j : Fin 4} (h : Reed.Fading i j) (m : Mat 4) :
    covModel m i j = 0 := by
  unfold Reed.Fading at h
  fin_cases i <;> fin_cases j <;> first | exact rfl | exfalso; revert h; decide

namespace Dive

abbrev baseScale (A : ℋ Rail) : ℋ GField := scale (innerSkin A)

variable (h : Dive A t x)
include h

lemma scaled : ordinary.Sym 301 (baseScale A) x 1 1 :=
  ((h.clean.lower (Nat.zero_le _)).scm h.ok).at_param

lemma fading {i j} (f : Reed.Fading i j) :
    ordinary.Sym 301 (fun z => baseScale A z i j) x 1 (boost x) :=
  ((h.clean.lower (Nat.zero_le _)).scm_slot h.ok (zero_slot f)).at_param

omit [Wheel] h in
lemma shear_smooth : ContDiff ℝ (⊤ : ℕ∞) shear :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    Mat.prepend_reg contDiffAt_const (by unfold CAt; fun_prop) contDiffAt_const

omit [Wheel] h in
lemma shear_sym (hy : Tight y) :
    ordinary.Sym ⊤ (fun z => shear (X.tail z)) y 1 1 :=
  post ((Drift.id.clm (X.tailL 3)).sym hy) shear_smooth

omit h in
lemma posts_sym (A : ℋ Rail) (hy : Tight y) : ordinary.Sym 302 (posts (basis A)) y 1 1 := by
  have q : (302 : ℕ∞) ≤ steps := by unfold steps; exact_mod_cast (by omega : 302 ≤ cfg.N + 500)
  exact post (((drift_jac ((poise A).fw y) steps_ok).lower q).prodMk
    ((shear_sym hy).lower le_top)) Mat.smooth_mm

lemma posts_bound : ordinary.Sym 302 (fun z => posts (basis A) (keel z)) x 1 1 :=
  pass (h.keel_drift.lower le_top) (posts_sym _ h.keel_tight)

lemma posts_model :
    ordinary.Sym 301 (fun z => posts (basis A) (keel z) - posts (basis A) (root z))
      x 1 (boost x) := by
  have p : (buoy x).Regular 1 (fun _ => posts (basis A)) 1 :=
    Shell.regular_of_sym (s := 1) h.ok 1 .refl .refl
      (fun y hy => Shell.sym_lift (posts_sym _ (h.chord_tight hy)))
      (by simp only [one_pow, mul_one]; exact .refl)
  apply (p.advance h.ok).at_param.mono
  simp only [one_mul]
  exact h.slope_pays

end Dive

/-! ## Phase estimates -/

abbrev Z := ℝ × Ray.Phase 3
abbrev ZZ := X 4 × X 3
abbrev Index := Unit ⊕ Fin 3 ⊕ Fin 3
abbrev Index' := Fin 4 ⊕ Fin 3

def foldL : Z →L[ℝ] ZZ :=
  (glue.prodMap (.id ..)).comp
    (ContinuousLinearEquiv.prodAssoc ℝ ℝ (X 3) (X 3)).symm.toContinuousLinearMap

def reorder : Index → Index' :=
  Sum.elim (fun _ => .inl 0) (Sum.elim (fun i => .inl i.succ) Sum.inr)

omit [Epoch] [Wheel] in
lemma fold_axis (i) : foldL (axis Z i) = axis ZZ (reorder i) := by
  rw [show ∀ a : Z, foldL a = (Ray.event a.1 a.2, a.2.2) from fun _ => rfl]
  rcases i with (_|i|i) <;>
    simp [reorder, Ray.event, axis_inl, axis_inr, X.axis_zero, X.axis_succ]

variable {z : ℋ (Ray.Phase 3)}

omit [Epoch] [Wheel] in
@[elab_without_expected_type]
lemma fold_sym {T : Shell n} {f : ℋ (X n → ZZ → E)} {s : ℋ ℝ}
    (eq : (@T.x) = (Ray.event t z : ℋ (X 4))) (h : T.PhaseSym z.2 f s)
    (c : ℋ (Index → ℝ)) (hc : ∀ i, T.G.Dom (Sum.elim T.cap 1 (reorder i)) (c i)) :
    T.G.Sym T.k (fun a : X n × Z => f a.1 (foldL a.2)) (T.p, t, z)
      (Sum.elim T.pc c) s T.M.left := by
  let L := (ContinuousLinearMap.id ℝ (X n)).prodMap foldL
  let σ := @Sum.map (Fin n) _ _ _ id reorder
  unfold Shell.PhaseSym at h
  rw [eq] at h
  apply Sym.pullAxes (A := L) (x := (T.p, t, z)) h (some ∘ σ)
  · refine .all (.of_linear _ ?_)
    rintro (i | i) <;> simp [L, σ, axis_inl, axis_inr, fold_axis]
  · rintro (i|i) j e <;> cases e
    · exact .refl
    · exact hc i
  · intro w hw _
    change (w.filterMap _).filterMap (Sum.elim some fun _ => none) ∈ T.M
    rw [List.filterMap_filterMap]
    change w.filterMap (Sum.elim some fun _ => none) ∈ T.M at hw
    convert hw using 3
    rename_i i _; cases i <;> rfl

/-- Hamiltonian RHS in phase order, matching kernel after folding. -/
def wind (g : GField) (a : Z) : Ray.Phase 3 :=
  Ray.rhs (pullMetric keel g) 0 ((foldL a).1 0) (X.tail (foldL a).1, (foldL a).2)

omit [Wheel] in
lemma wind_eq (L : Launch) (g : GField) (a : Z)
    (h : L.moving =ᶠ[𝓝 (foldL a).1] pullMetric keel g) :
    L.shell a = wind g a := by
  have e : Ray.H L.moving 0 a.1 =ᶠ[𝓝 a.2] Ray.H (pullMetric keel g) 0 a.1 := by
    have d : ContinuousAt (fun z => (foldL (a.1, z)).1) a.2 :=
      (foldL.continuous.comp (continuous_const.prodMk continuous_id')).fst.continuousAt
    filter_upwards [d.eventually h] with z hz
    exact congrArg (fun m => Ray.ham m _ _) hz
  have b : wind g a = Ray.rhs (pullMetric keel g) 0 a.1 a.2 := by
    unfold wind
    rw [show foldL a = (Ray.event a.1 a.2, a.2.2) from rfl]
    simp [Ray.event]
  rw [b]
  unfold Launch.shell uncurry Ray.rhs Ray.hamil pd
  rw [e.fderiv_eq]

abbrev lateral (z : Ray.Phase 3) := X.tail z.1

namespace Dive
variable (h : Dive A t (Ray.event t z))
include h

lemma shell_germ :
    Ev (A.nominal.shell =ᶠ[𝓝 (t, z)] wind (innerSkin A)) := by
  evt [h.moving_germ] with m
  filter_upwards [foldL.continuous.fst.continuousAt.eventually (eventually_eventually_nhds.mpr m)]
    with a e using wind_eq _ _ _ e

lemma wind_bound (mom : (buoy (Ray.event t z)).Momentum z.2) :
    ordinary.Sym 301 (wind (innerSkin A)) (t, z) 1 (boost (Ray.event t z)) ∧
    ordinary.Sym 301 (fun a => lateral (wind (innerSkin A) a)) (t, z) 1 (floorD t ^ (0.9 : ℝ)) := by
  have p (i) : ordinary.Dom (Sum.elim (buoy (Ray.event t z)).cap 1 (reorder i)) (1 : ℋ ℝ) := by
    cases reorder i <;> exact .refl
  have f := fold_sym (t := t) (z := z) rfl (h.clean.rhs h.ok mom) 1 p
  have y := fold_sym (t := t) (z := z) rfl (h.clean.angular h.ok mom) 1 p
  exact ⟨Shell.sym_freeze f, Shell.sym_freeze y⟩

end Dive

omit [Epoch] [Wheel] in
/-- Integrating forward against an exponential bound retains the gain.
Allow also backward by bounded time, as our Reach condition has a halo. -/
lemma exp_dom {F₀ : Type} [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
    {f : ℋ (ℝ → F₀)} (f' : ℋ (ℝ → F₀))
    {a : ℝ} (ha : 0 < a) {s : ℋ ℝ} (p : Ev (s ≤ t + 1)) (b : Ev (f s = 0))
    (h : ∀ r : ℋ ℝ, Ev (r ∈ uIcc s t) →
      Ev (HasDerivAt f (f' r) r) ∧ ordinary.Dom (f' r) (Real.exp (a * r))) :
    ordinary.Dom (f t) (Real.exp (a * t)) := by
  -- Use exp(a t) as new clock: derivative bounded.
  let w (r : ℝ) := Real.exp (a * r)
  let g (u : ℝ) := Real.log u / a
  have e (r) : g (w r) = r := by simp [g, w, ha.ne']
  have d : ordinary.Dom ((f ∘ g) (w t) - (f ∘ g) (w s)) (1 * ‖w t - w s‖) := by
    apply delta_of_deriv (fun u => (u⁻¹ / a) • f' (g u))
    intro u hu
    have i : Ev (g u ∈ uIcc s t ∧ Real.exp (a * g u) = u ∧ 0 < u) := by
      evt [hu]
      obtain ⟨x, m, xu⟩ := intermediate_value_uIcc (f := w) (by unfold w; fun_prop) ‹_›
      rw [← xu, e]
      exact ⟨m, rfl, Real.exp_pos _⟩
    obtain ⟨p, d⟩ := h (g u) (i.mono And.left)
    constructor
    · evt [p, i]
      exact HasDerivAt.scomp _ ‹_› ((Real.hasDerivAt_log (by grind)).div_const _)
    · have r := d.congr_right (i.mono fun k => k.2.1)
      dominance only [r, ha, i.mono fun k => k.2.2]
  simp only [comp_apply, e, one_mul] at d
  have pay : ordinary.Dom (w s) (w t) := by
    apply Dom.apply (.const (Real.exp a))
    evt [p]
    unfold w
    price +logs
  exact (d.trans (Dom.refl.sub pay).norm).congr (b.mono fun e => by rw [e, sub_zero])

namespace Track
variable (h : Pilot A)
include h

omit [Wheel] in
lemma momentum (ht : Rail.Reach A t) (he : Ev (t ≤ A.mast + 2)) (hz : Fleck z (A.zed t)) :
    (buoy (Ray.event t z)).Momentum z.2 := by
  obtain ⟨n, b, u⟩ := h.deep _ ht he
  obtain ⟨a, c⟩ := b.snd.exists_cv
  have d := hz.snd.cv_of c
  have f := c.post (continuous_apply (0 : Fin 3)).continuousAt
  have g := d.post (continuous_apply (0 : Fin 3)).continuousAt
  have neg : a 0 < 0 := by
    apply (le_of_tendsto f (n.mono fun p => p.2.le)).lt_of_ne
    intro e
    rw [e] at f
    exact cv_zero_iff.mp f (by dominance only [u])
  exact ⟨g.ev (gt_mem_nhds neg), Cv.lower_dom g neg.ne, d.dom⟩

omit h in
def clockRate := shellGain rates * rates.κ

lemma shell (ht : Rail.Reach A t) (he : Ev (t ≤ A.mast + 2)) (hz : Fleck z (A.zed t)) :
    ordinary.Sym 3 A.nominal.shell (t, z) 1 (Real.exp (clockRate * t)) := by
  have p := phase_dive h ht he hz
  have b := (p.wind_bound (momentum h ht he hz)).1.congr p.shell_germ
  simp only [boost, dep, depth_rpow, sub_zero] at b
  exact b.lower (by decide)

omit h in
lemma clockRate_pos : 0 < clockRate :=
  mul_pos (gains.1.trans gains.2.1) Wheel.rg.pos

lemma deepRef (ht : Rail.Reach A t) (he : Ev (t ≤ A.mast + 2)) :
    DeepRef K A.nominal t A.key := by
  have p := dive h ht he
  refine ⟨?_, (duration h ht).sub h.lo, p.isDeep, ?_, ?_, clockRate, clockRate_pos, ?_⟩
  · change Ev (A.c.s.lo ≤ t + 1 ∧ t ≤ 0 ∧ A.c.s.lo ≤ 0)
    evt [h.order, reach_range ht, he]
    price
  · intro r hr
    obtain ⟨a, b⟩ := p.past hr
    obtain ⟨_, d, u⟩ := h.deep r a b
    exact ⟨d, u.trans
      (.of_le (.all (by intro; rw [abs_norm]; exact norm_le_pi_norm (A.zed r).2 _)))⟩
  · intro r hr z hz
    obtain ⟨a, b⟩ := p.past hr
    exact (phase_dive h a b hz).chart
  · intro r hr z hz
    obtain ⟨a, b⟩ := p.past hr
    exact shell h a b hz

lemma frozen (ht : Rail.Reach A t) (hf : Frost A t) : Fleck (A.zed t) A.key := by
  have he : Ev (t ≤ A.mast + 2) := by
    by_contra b
    apply warm h ht _ hf
    evt [Ev.not_iff.mpr b]
    linarith
  have p := deepRef h ht he
  have d := dive h ht he
  have u : K.g.Dom (A.zed t - A.key) (dep (Ray.event t (A.zed t)) ^ shellGain rates) := by
    simp only [dep, depth_rpow, sub_zero]
    apply Dom.of_ordinary
    apply exp_dom (f := fun r => A.zed r - A.key) (fun r => A.nominal.shell (r, A.zed r))
      clockRate_pos (p.time.mono fun i => i.1) (by simp [zed, Launch.Z])
    intro r hr
    obtain ⟨a, b⟩ := d.past hr
    exact ⟨(dive h a b).isDeep.mono fun i => i.flows.hasDerivAt.sub_const _,
      (shell h a b (.refl _)).val⟩
  intro big
  apply d.frost_iff.mp hf
  dominance only [u, big, d.dpos, gains.1.trans gains.2.1]

end Track

omit [Epoch] [Wheel] in
lemma hull {P : Gauge} (a : P.Dom (x 0) 1) (b : P.Dom (X.tail x) 1) : P.Dom x 1 := by
  simpa using a.cons b

namespace Dive
variable (h : Dive A t x)
include h

lemma map_sym {P : Gauge} (p : P.Dom (x 0) 1) :
    P.Sym level A.nominal.C x 1 1 :=
  h.map_drift.of_ordinary.sym (hull p (tight_rad h.r61).of_ordinary)

lemma knot (p : ordinary.Dom (x 0) 1) :
    ordinary.Dom (1 : ℋ ℝ) (jac A.nominal.C x).det ∧ ordinary.Dom (jac A.nominal.C x).inv 1 := by
  obtain ⟨j, n, _, a⟩ := (poise A).jac_range (keel x)
  obtain ⟨z, c⟩ := (hull p h.tight).exists_cv
  have b := c.post (jac_reg (k := ⊤) (by simpa using keel_reg z)).continuousAt
  have d := (Cv.post (a.prodMk_nhds b) Mat.smooth_mm.continuous.continuousAt).congr'
    ((jac_map A x).mono Eq.symm)
  have nz : (j.mm (jac keel z)).det ≠ 0 := by
    rw [Mat.det_mm]; exact mul_ne_zero n (keel_det z)
  exact ⟨Cv.lower_dom (Cv.post d Mat.continuous_det.continuousAt) nz,
    (Cv.post d (Mat.continuousAt_inv nz)).dom⟩
end Dive

namespace Track
variable (h : Pilot A)
include h

abbrev load (A : ℋ Rail) (t : ℋ ℝ) : ℋ (X 4) :=
  Ray.momentum A.nominal.moving 0 t (A.zed t)

lemma load_up (ht : Rail.Reach A t) (he : Ev (t ≤ A.mast + 2)) :
    ordinary.Dom (load A t) 1 := by
  have d := dive h ht he
  have m := momentum h ht he (.refl _)
  have b := (((d.clean.lower (Nat.zero_le _)).ham d.ok m).val.trans d.boost_le).neg
  apply hull
  · apply b.congr
    evt [d.moving_germ] with g
    exact congrArg (fun a => -Ray.ham a 0 (A.zed t).2) g.self_of_nhds.symm
  · simpa [load, Ray.momentum, Ray.cov] using! m.upper

lemma seam_load (ht : Rail.Reach A t) (he : Ev (t ≤ A.mast + 2)) (p : ordinary.Dom t 1) :
    ordinary.Dom (covector A t) 1 ∧ ordinary.Dom (1 : ℋ ℝ) ‖covector A t‖ := by
  have d := dive h ht he
  let J : ℋ (Mat 4) := jac A.nominal.C (Ray.event t (A.zed t))
  have e : Ev (covector A t = J.inv.tp.mv (load A t)) :=
    d.isDeep.mono fun g => congrArg Prod.snd g.push
  constructor
  · have b := (d.knot p).2.tp.mv (load_up h ht he)
    exact (b.trans (by rw [mul_one]; exact .refl)).congr (e.mono Eq.symm)
  · have f : Ev (J.tp.mv (covector A t) = load A t) := by
      evt [e, d.chart] with eq c
      have j : J.det ≠ 0 := c.det
      rw [eq, ← Mat.mm_mv, ← Mat.tp_mm, Mat.inv_mm_self j, Mat.tp_one, Mat.one_mv]
    have j : ordinary.Dom J 1 := (drift_jac (l := 0) d.map_drift lev1).val
    have b : ordinary.Dom (load A t) ‖covector A t‖ := by
      simpa using (j.tp.mv Dom.self_norm).congr f
    exact (h.deep _ ht he).2.2.trans (b.clm (ContinuousLinearMap.proj 1))

omit [Epoch] [Wheel] h in
lemma mast_le (A : ℋ Rail) : Ev (A.mast ≤ A.mast + 2) := by evt []; linarith

lemma arcRef (ht : Rail.Reach A t) (he : Ev (A.mast ≤ t)) :
    ArcRef K A.nominal t A.key := by
  have r := mast h
  have e := mast_le A
  obtain ⟨u, l⟩ := seam_load h r e h.mast
  apply arc_ref h ht he (deepRef h r e) u l
  intro z hz
  have d := phase_dive h r e hz
  exact ⟨(d.map_sym h.mast).lower lev4, (d.knot h.mast).1⟩

end Track

/-! ## Three shells

For both regular estimates and fine ones. At tier i, each of the fields
through i admits an absolute estimate. Also (negative) the difference
between i and i−1 admits an improved estimate. -/

open Mesh

abbrev Stack (n : ℕ) (E : Type) := Mesh.Fields n (X 4) E

namespace Mesh
variable {B : Ledger n} {M : Mesh B (Fin 4)} {f : ℋ (Stack n E)} {s : ℋ ℝ}

def cost (M : Mesh B (Fin 4)) (i : Fin 3) : ℋ (X 4) :=
  if i = 0 then 1 else if i = 1 then B.Cap else M.cap

def bonus (M : Mesh B (Fin 4)) (i : Fin 2) : ℋ ℝ := if i = 0 then M.a else M.b

omit [Wheel]

lemma Net.atTier (h : M.Net x f s) {i j : Fin 3} (le : j ≤ i) : B.J (M.cost i) x (f j) s := by
  fin_cases i
  · have : j = 0 := by change j ≤ 0 at le; omega
    subst j; exact h.base
  · have : j = 0 ∨ j = 1 := by change j ≤ 1 at le; omega
    rcases this with rfl | rfl
    · exact h.origin
    · exact h.mid
  · exact h.any _

lemma Net.atEdge (h : M.Net x f s) (i : Fin 2) :
    B.J (M.cost i.succ) x (f i.succ - f i.castSucc) (M.bonus i * s) := by
  fin_cases i
  · exact h.step
  · exact h.tail

end Mesh

def mmL : Mat 4 →L[ℝ] Mat 4 →L[ℝ] Mat 4 :=
  LinearMap.toContinuousBilinearMap (LinearMap.mul ℝ (Matrix (Fin 4) (Fin 4) ℝ))

abbrev unkeel := uncom focus rates 0

namespace Flight

variable (h : Flight D A t x)

def spot : Spot h.ledger (X 4) (Fin 4) := ⟨h.mesh, x, keel, unkeel, com_flip⟩

abbrev slim := regular h.ledger (Fin 4)
abbrev narrow := h.meshFor (ι := Fin 4) h.ledger.Cap fun _ => .refl

def tier (i : Fin 3) : Shell n where
  G := K.g
  k := ⊤
  c := cfg
  b := rates
  τc := 0
  p := D.p
  x := x
  pc := h.ledger.pc
  R := if i = 0 then 1 else D.R
  cap := h.mesh.cost i
  M := Mask.simple

lemma validTier (i) : (h.tier i).Ok where
  rates := Wheel.rg
  depth := h.ok.depth.of_ordinary
  position := h.ok.position.of_ordinary
  reg := by
    fin_cases i
    · exact .refl
    · exact h.ledger.spend.unit
    · exact h.ledger.spend.unit
  bound j := by
    fin_cases i
    · exact .refl
    · exact .refl
    · exact h.cap_lo _

variable {f : ℋ (Stack n E)} {s : ℋ ℝ}
variable {h}

lemma widen (p : h.slim.Net y f s) (w : List (Fin 4)) (hw : w.length ≤ cfg.N + 500) :
    h.narrow.Net y (fun i q => pds w (f i q)) s := by
  apply p.shift (N := h.narrow) w fun _ => .refl
  · exact h.ledger.spend.get _ (by omega) (by norm_num)
  · change K.g.Dom (0 * _) _
    simp only [zero_mul]; exact .zero

lemma widen_crew (p : h.slim.Net (keel x) f s) : h.spot.Crew 300 f s := by
  intro w hw
  apply Net.pre keel (N := h.mesh) (widen p w (by omega))
  · exact (h.validTier 0).map_fits
  · exact (h.validTier 1).map_fits
  · exact (h.validTier 2).map_fits
  · exact .refl
  · exact .refl

lemma narrow_cost (h : Flight D A t x) (i) :
    @Eq (ℋ (X 4)) (h.narrow.cost i) (fun _ => (h.tier i).R : ℋ (X 4)) := by fin_cases i <;> rfl

lemma regular (p : ∀ y : ℋ (X 4), On x y → h.slim.Net y f s)
    {i j} (le : j ≤ i) {k : ℕ} (hk : k ≤ cfg.N + 500) :
    (h.tier i).Regular k (f j) s where
  uc y hy := ((p y hy).any j).uc.lower le_top
  bound y hy w hw := by
    have b := (widen (p y hy) (w.map Fin.succ) (by simpa using hw.trans hk)).atTier le
    rw [h.narrow_cost] at b
    exact b

omit [Wheel] in
lemma germ_sub {g j : ℋ (X n → X 4 → E)}
    (u : UCAt ⊤ (uncurry g) (D.p, y)) (v : UCAt ⊤ (uncurry j) (D.p, y)) (w : List (Fin 4)) :
    Ev (∀ᶠ z in 𝓝 (D.p, y), pds w ((g - j) z.1) z.2 =
      pds w (g z.1) z.2 - pds w (j z.1) z.2) := by
  evt [slices u w.length, slices v w.length] with p q
  filter_upwards [p, q] with z using pds_sub w

lemma edge_regular (p : ∀ y : ℋ (X 4), On x y → h.slim.Net y f s)
    (i : Fin 2) {k : ℕ} (hk : k ≤ cfg.N + 500) :
    (h.tier i.succ).Regular k (f i.succ - f i.castSucc) (h.mesh.bonus i * s) where
  uc y hy := ((p y hy).atEdge i).uc.lower le_top
  bound y hy w hw := by
    have b := (widen (p y hy) (w.map Fin.succ) (by simpa using hw.trans hk)).atEdge i
    rw [h.narrow_cost] at b
    exact b.congr (germ_sub (D := D) ((p y hy).any _).uc ((p y hy).any _).uc _)

lemma fine (p : h.spot.Crew 1 f s) {i j} (le : j ≤ i) :
    (h.tier i).Fine 1 (f j) s where
  uc := (p.uc j).lower le_top
  bound w hw := (p (w.map Fin.succ) (by simpa)).atTier le

lemma edge_fine (p : h.spot.Crew 1 f s) (i : Fin 2) :
    (h.tier i.succ).Fine 1 (f i.succ - f i.castSucc) (h.mesh.bonus i * s) where
  uc k _ := by
    evt [p.uc i.succ k le_top, p.uc i.castSucc k le_top] with a b
    exact a.sub b
  bound w hw := by
    apply ((p (w.map Fin.succ) (by simpa)).atEdge i).congr
    evt [germ_sub (D := D) (p.uc i.succ) (p.uc i.castSucc) (w.map Fin.succ),
      h.spot.flip.limit] with g c
    exact c.eventually g

lemma advance (p : ∀ y : ℋ (X 4), On x y → h.slim.Net y f 1) :
    h.mesh.Net x (fun i q z => f i q (keel z) - f i q (root z)) (boost x) := by
  apply Net.mono _ h.slope_pays.of_ordinary
  have c (i : Fin 2) := (edge_regular p i (by omega : 1 ≤ _)).advance (h.validTier _)
  have b (i : Fin 2) : h.ledger.J (h.mesh.cost i.succ) x (fun q z =>
        (f i.succ q (keel z) - f i.succ q (root z)) -
        (f i.castSucc q (keel z) - f i.castSucc q (root z)))
        (h.mesh.bonus i * dep x ^ αs rates 0) := by
    specialize c i
    simp only [mul_one] at c
    exact c.congr (.all (Eventually.of_forall fun _ => sub_sub_sub_comm ..))
  have a := (regular p (le_refl 0) (by omega : 1 ≤ _)).advance (h.validTier _)
  simp only [one_mul] at a
  exact ⟨a, b 0, b 1⟩

end Flight

/-! ## Flight rigging -/

abbrev loom (D : Reed n) (A : ℋ Rail) : ℋ (X n → Loom) := fun q => (D.L q).center A.c.center
abbrev riggings (D : Reed n) (A : ℋ Rail) : ℋ (Fin 3 → X n → Loom) :=
  two (fun _ => basis A) (loom D A)
abbrev charts (D : Reed n) (A : ℋ Rail) : ℋ (Stack n (X 4)) :=
  fun i q => (riggings D A i q).chart
abbrev backs (D : Reed n) (A : ℋ Rail) : ℋ (Stack n (X 4)) :=
  fun i q => (riggings D A i q).back

abbrev ship (D : Reed n) (A : ℋ Rail) : ℋ (X n → X 4 → X 4) :=
  fun q => A.map (D.L q)

namespace Flight
variable (h : Flight D A t x)
include h

lemma pose : D.Pose (x 0 + A.c.center) :=
  Ticket.pose h.eligible h.reach h.early h.time

abbrev fund := Fund.standard h.valid (t + A.c.center)

lemma rich (g : Fleck r t) : h.fund.rich (r + A.c.center) :=
  Fund.standard_rich _ (.near h.valid (g.add (.refl _)))

lemma rig (g : Fleck r t) :
    Rig h.ledger (basis A) (loom D A) r :=
  Rig.center (h.fund.rig (h.rich g) (Ticket.pose h.eligible h.reach h.early g))

lemma chord_rig (hy : On x y) : Rig h.ledger (basis A) (loom D A) (y 0) :=
  h.rig ((Fleck.of_eq hy.time).trans h.time)

lemma here : Rig h.ledger (basis A) (loom D A) (keel x 0) :=
  h.chord_rig (buoy x).on_y

lemma chart_flip (i) : Flip D.p (keel x) (charts D A i) (backs D A i) := by
  fin_cases i
  · exact ((poise A).rig h.ledger (keel x 0)).flip (x := keel x)
  · exact h.here.flip (x := keel x)
  · exact h.here.flip (x := keel x)

lemma ship_twin : h.ledger.Twin x A.nominal.C (ship D A) (pinch 0.8) :=
  (h.here.fw (x := keel x)).pull keel h.keel_drift.of_ordinary

lemma halo : Fleck (ship D A D.p x) (point A t) :=
  (h.ship_twin.halo (pin_small (by norm_num))).trans h.map_halo

lemma cove : Cove (ship D A D.p x) :=
  rad_lt (Dive.inner h.toDive) h.halo.cv (by norm_num)

lemma ship_stitch :
    h.ledger.Stitch 300 x (fun _ => D.R) (fun _ => A.nominal.C) (ship D A) 1 :=
  (regular_twin h.ship_twin (by dominance only [salt_pos, salt_lt])
    (h.map_sym h.short).val).finish (regular_reserve _ _)

lemma map_gear : ordinary.Drift 214 (ship D A D.p) x 1 1 ∧
    D.Coated A t x (fun _ => D.R) (ship D A) 1 := by
  refine ⟨?_, h.ship_stitch.lace.coat .refl (fun _ => .refl) (fun _ => .refl) (by decide)⟩
  have a := h.ship_stitch.real_low (l := 214) (by decide)
  have b := h.map_drift.lower (((by decide : (214 : ℕ∞) ≤ 300).trans step300).trans steps_level)
  simpa using! a.drift.add b

lemma ship_flip : Flip D.p x (ship D A) (fun q => A.unmap (D.L q)) := by
  have b := h.here.flip (x := keel x)
  refine ⟨h.ship_twin.uc, UCAt.comp (g := unkeel) ?_ b.back, ?_, ?_⟩
  · intro k m
    exact .all ((uncom_reg _ _ _ _).of_le (WithTop.coe_le_coe.mpr m))
  · evt [h.spot.flip.limit, b.left] with c l
    filter_upwards [c.eventually l] with z e
    exact (congrArg unkeel e).trans (uncom_com ..)
  · evt [b.right] with m
    filter_upwards [m] with z e
    exact (congrArg (loom D A z.1).chart (com_uncom ..)).trans e

lemma jac_payload :
    h.ledger.Twin (keel x) (jac (basis A).chart)
      (fun q => jac (loom D A q).chart) (pinch 0.75) :=
  h.here.jac_twin (x := keel x)

lemma jac_safe :
    ordinary.Dom (1 : ℋ ℝ) (jac (loom D A D.p).chart (keel x)).det := by
  obtain ⟨j, n, _, c⟩ := (poise A).jac_range (keel x)
  exact Cv.lower_dom (((h.jac_payload.halo (pin_small (by norm_num))).cv_of c).post
    Mat.continuous_det.continuousAt) n

lemma pose_germ :
    Ev (∀ᶠ z in 𝓝 (D.p, x), DifferentiableAt ℝ (loom D A z.1).chart (keel z.2)) := by
  evt [h.spot.flip.limit, slices (h.here.fw (x := keel x)).uc 1] with c g
  exact (c.eventually g).mono fun _ d => d.diff1

lemma det_germ :
    Ev (∀ᶠ z in 𝓝 (D.p, x), (jac (ship D A z.1) z.2).det ≠ 0) := by
  have nz : Ev ((jac (loom D A D.p).chart (keel x)).det ≠ 0) := by
    dominance only [h.jac_safe]
  evt [h.pose_germ, h.spot.flip.limit, h.jac_payload.uc.continuous, nz] with p m u b
  have nb := (Mat.continuous_det.continuousAt.comp u).eventually (eventually_ne_nhds b)
  filter_upwards [p, m.eventually nb] with z d e
  change (jac ((loom D A z.1).chart ∘ keel) z.2).det ≠ 0
  rw [jac_comp d ((keel_reg _).diff le_top), Mat.det_mm]
  exact mul_ne_zero e (keel_det _)

lemma moving_germ :
    Ev (∀ᶠ z in 𝓝 (D.p, x), (D.plot A z.1).moving =ᶠ[𝓝 z.2]
      pullMetric keel (skin (loom D A z.1))) := by
  evt [h.pose_germ] with p
  filter_upwards [eventually_eventually_nhds.mpr p] with z e
  exact ((continuousAt_const.prodMk_nhds continuousAt_id).eventually e).mono fun _ d => moving d

lemma model_germ :
    h.ledger.Germ x (fun q => A.model (D.L q)) (fun q => scale (skin (loom D A q))) := by
  evt [h.rates, h.pose_germ] with r g
  exact g.mono fun _ d => model r d

lemma columns_germ :
    h.ledger.Germ x (fun q => A.columns (D.L q))
      (fun q z => posts (loom D A q) (keel z)) := by
  evt [h.rates, h.pose_germ] with r g
  exact g.mono fun _ d => columns (by simp [Span.d, floorD, depth, r]) d

lemma columns_det : ordinary.Dom (1 : ℋ ℝ) (A.columns (D.L D.p) x).det := by
  apply h.jac_safe.congr_right
  evt [h.columns_germ] with g
  have e := g.self_of_nhds
  change A.columns (D.L D.p) x = posts (loom D A D.p) (keel x) at e
  simp [e, posts, Mat.det_mm, shear, Mat.prepend_det]

lemma jac_net (hy : On x y) : h.slim.Net y (fun i q => jac (charts D A i q)) 1 := by
  obtain ⟨_, _, _, c⟩ := (poise A).jac_range y
  have j := regular_twin ((h.chord_rig hy).jac_twin (x := y))
    (by dominance only [salt_pos, salt_lt]) c.dom.of_ordinary
  exact ⟨j.base, j.step, j.tail⟩

lemma posts_net (hy : On x y) :
    h.slim.Net y (fun i q => posts (riggings D A i q)) 1 := by
  exact ((h.jac_net hy).bilinear
    (Net.enter (Dive.shear_sym (h.chord_tight hy)).of_ordinary) mmL).mono
      (by rw [mul_one]; exact .refl)

lemma coating {k : ℕ} {f g g' : ℋ (X n → X 4 → E)} {s u : ℋ ℝ}
    (p : h.ledger.Stitch k x h.cap f g s) (m : ordinary.Sym 214 (f D.p) x 1 s)
    (e : h.ledger.Germ x g' g) (b : ordinary.Dom s u) (l : 214 ≤ k := by decide) :
    D.Coating A t x g' u := by
  have w := p.congr (Ev.all (Eventually.of_forall fun _ => rfl)) e
  exact ⟨(w.restore l m).mono b, w.lace.coat .refl h.cap_tail
    (fun i => (h.cap_lo i).trans (h.cap_tail i)) (by omega) b.of_ordinary⟩

lemma gain : ordinary.Dom (boost x) (A.c.s.d t ^ liftGain) := by
  apply Dom.trans _ (h.gain_pay gains.1.le)
  unfold boost; dominance only [h.dpos, h.dle, gains.2.1]

lemma columnsGear : D.Coating A t x (fun q => A.columns (D.L q)) 1 :=
  h.coating
    ((widen_crew (h.posts_net (buoy x).on_y)).net.finish h.reserve)
    (h.posts_bound.lower (by decide)) h.columns_germ .refl

lemma postsGear : D.Cooling A t x
    (fun q z => A.columns (D.L q) z - A.crossSection (D.L q) (z 0)) := by
  apply h.coating ((advance (fun _ => h.posts_net)).finish h.reserve)
    (h.posts_model.lower (by decide)) _ h.gain
  evt [h.columns_germ] with g
  filter_upwards [g] with z e
  exact congrArg₂ (· - ·) e (cross (A := A) (L := D.L z.1) (x := z.2))

/-! ## Querying and the remaining nonsplit fields -/

lemma hot (w : ¬ Frost A t) :
    D.Warm (ship D A D.p x + A.c.offset) ∧ Dry (ship D A D.p x + A.c.offset) :=
  Ticket.warm h.eligible h.reach h.early w (h.halo.add (.refl _))

lemma cold (c : Frost A t) :
    D.Cold A (x + A.c.offset) ∧ Iced A (x + A.c.offset) := by
  apply Ticket.cold h.eligible h.reach h.early c
  have f := Track.frozen h.toPilot h.reach c
  exact (h.fleck.add (.refl _)).trans ((Fleck.of_eq (.all (X.cons_add_time ..).symm)).trans
    (Fleck.cons (.refl _) f.fst))

lemma fixed : D.Fixed (ship D A D.p x + A.c.offset) := by
  by_cases c : Frost A t
  · simpa only [Rail.map_center] using! (h.cold c).1.fixed
  exact (h.hot c).1.fixed

lemma pot : Pot D A (ship D A D.p x) := Flying.pot h.fixed.pot

lemma aligned_fw :
    h.ledger.Twin (keel x) (basis A).chart (charts D A 2) (pinch 0.8) :=
  h.here.fw (x := keel x)

omit h in
lemma base_config (c : Cove y) (A : ℋ Rail) : ordinary.Sym ⊤ (basis A).a y 1 1 :=
  (base_aux (c.abs A).tube_mem).translate

lemma config :
    h.ledger.Twin (keel x) (fun y => (basis A).a ((basis A).chart y))
      (fun q y => (loom D A q).a (charts D A 2 q y)) (pinch 0.8) := by
  apply h.aligned_fw.join (h.ledger.spend.pays (by norm_num))
  · intro y hy
    have f := h.aligned_fw.halo (pin_small (by norm_num))
    exact (base_config (rad_lt h.r61 (f.symm.seg hy).cv (by norm_num)) A).of_ordinary
  exact Ledger.shift (ship D A D.p x) A.c.offset
    (h.fund.config (x := ship D A D.p x + A.c.offset)
      (h.rich h.time) h.fixed (h.cove.abs A).tube_mem).diff

lemma inv_crew (j : Fin 4) : h.spot.Crew 300
    (fun i q z => pd j (backs D A i q) (charts D A i q z)) 1 := by
  have d := ((poise A).back ((basis A).chart (keel x))).pd (l := 0) j lev1
  simp only [Pi.one_apply, mul_one] at d
  have b := regular_twin (h.here.inverse_pd (x := keel x) j)
    (by dominance only [salt_pos, salt_lt]) d.val.of_ordinary
  exact widen_crew ⟨b.base, b.step, b.tail⟩

lemma layer {f : ℋ (Stack n E)} {k : ℕ∞}
    (crew : h.spot.Crew 300 (fun i q z => f i q (charts D A i q z)) 1)
    (base : ordinary.Sym k (f 0 D.p) (A.nominal.C x) 1 1) (hk : k ≤ 300) :
    D.Layer A t x (D.tailCap A t) (ship D A) (f 2) k := by
  have p (w) (hw : w.length ≤ 300) :
      h.ledger.Stitch 300 x h.cap (fun q z => pds w (f 0 q) (A.nominal.C z))
        (fun q z => pds w (f 2 q) (ship D A q z)) 1 :=
    (crew.master (l := 0) h.chart_flip h.inv_crew w (by omega)).net.finish h.reserve
  have u := (h.chart_flip 2).undo (crew.uc 2)
  refine ⟨u, ⟨?_, ?_⟩, fun w hw => (p w (by omega)).lace.coat .refl h.cap_tail
    (fun i => (h.cap_lo i).trans (h.cap_tail i)) (by decide)⟩
  · exact fun k _ => (slices u k).mono fun i => i.self_of_nhds
  · intro w hw _
    have a := base.bound w hw
    have d := ((p w (by exact_mod_cast hw.trans hk)).real_low le_rfl).val
    simp only [show (1 : X 4) = fun _ => 1 from rfl, cost_const, one_pow, mul_one] at a ⊢
    exact (d.add a).congr (.all (sub_add_cancel ..))

lemma settings_layer : D.Layer A t x (D.tailCap A t) (ship D A) (settings D A) 60 := by
  have a := base_config h.road.cove A
  apply h.layer (f := fun i q => (riggings D A i q).a) _ (a.lower le_top) (by decide)
  have b := regular_twin h.config (by dominance only [salt_pos, salt_lt]) a.val.of_ordinary
  exact widen_crew ⟨b.base, b.step, b.tail⟩

lemma chart_cove (i) : Cove (charts D A i D.p (keel x)) := by
  fin_cases i
  · exact h.road.cove
  · exact h.cove
  · exact h.cove

lemma clock_layer : D.Layer A t x (D.tailCap A t) (ship D A) (clock D A) 214 := by
  apply h.layer (f := fun _ => clock D A) _ _ (by decide)
  · apply widen_crew
    apply (Net.enter (a := fun _ => dtCov) (Sym.const (.const _))).congr
    intro i
    evt [(h.chart_cove i).clock, (h.chart_flip i).limit] with g t
    exact t.snd_nhds.eventually g
  · exact (Sym.const (.const _)).congr h.road.cove.clock

lemma clock_germ :
    Ev (∀ᶠ z in 𝓝 (D.p, ship D A D.p x), (D.plot A z.1).T z.2 = dtCov) := by
  evt [h.cove.clock] with g
  exact (show ContinuousAt Prod.snd (D.p, ship D A D.p x) from continuousAt_snd).eventually g

lemma settings_axis : Ev (Raw.z (settings D A D.p (ship D A D.p x)) = -dtCov) := by
  evt [h.fixed.base, Wheel.good] with b g
  apply (congrArg Raw.z b.self_of_nhds).trans
  change grad4 (station.par .inner).ell _ = _
  rw [g.bg.setup.ell]
  ext i
  change pd i (fun y : X 4 => -y 0) _ = _
  rw [pd_neg, pd_apply i (f := fun y => y) differentiableAt_id]
  simp [pd, dtCov, Pi.single_apply, eq_comm]

end Flight

/-! ## Running on split estimates

The regular witness is internal to a particular cold flight; we needn't
patch such witnesses. Here, we encapsulate the estimates we will prove by
splitting in the next file. Then we do the main shell applications.
-/

def tpL : Mat 4 →L[ℝ] Mat 4 :=
  LinearMap.toContinuousLinearMap ⟨⟨Mat.tp, fun _ _ => rfl⟩, fun _ _ => rfl⟩

namespace Flight
variable (h : Flight D A t x)

def triple {E : Type} (a b c : E) (i : Fin 3) : E :=
  if i = 0 then a else if i = 1 then b else c

abbrev Cloth (n : ℕ) := Stack n (Ten ℝ)

/-- Triple of aligned fields, with typed endpoints. -/
def outfit (D : Reed n) (A : ℋ Rail) (m : ℋ (X n → TenF)) : ℋ (Cloth n) :=
  triple (fun _ => (basis A).aligned) m (fun q => (loom D A q).aligned)

def fabric (D : Reed n) (A : ℋ Rail) (f : ℋ (Cloth n)) : ℋ (Stack n (Mat 4)) :=
  fun i q => weave (tensor (f i q)) (riggings D A i q)

structure Packet where
  mid : ℋ (X n → TenF)
  reg : ℋ (Cloth n)
  estimate : h.spot.Crew 300 (outfit D A mid) 1
  fine (c : Frost A t) : h.spot.Crew 300 (outfit D A mid - reg) (dep x ^ 2)
  regular (c : Frost A t) (y : ℋ (X 4)) (hy : On x y) : h.slim.Net y reg 1
  skew (c : Frost A t) (i : Fin 3) : Ev (∀ᶠ z : X n × ℝ in 𝓝 (D.p, x 0),
    Wedge.skew cfg rates (fun a => fabric D A reg i z.1 (X.cons z.2 a)) = 0)

variable {h} {f : ℋ (Cloth n)} {s : ℋ ℝ}

lemma fabric_crew (u : h.spot.Crew 300 f s) : h.spot.Crew 300 (fabric D A f) s := by
  have j := widen_crew (h.jac_net (buoy x).on_y)
  exact ((j.clm tpL).bilinear ((u.clm unpackCLM).bilinear j mmL) mmL).mono
    (by simp only [mul_one, one_mul]; exact .refl)

omit [Wheel] in
lemma symmetry (i : Fin 3) :
    Ev (∀ z : X n × X 4, (fabric D A f i z.1 z.2).Symm) :=
  .all fun _ => (tensor_symm _ _).pull _

namespace Packet

variable (p : h.Packet)
abbrev full : ℋ (Cloth n) := outfit D A p.mid
abbrev whole : ℋ (Stack n (Mat 4)) := fabric D A p.full
abbrev lining : ℋ (Stack n (Mat 4)) := fabric D A p.reg

lemma crew : h.spot.Crew 300 p.whole 1 := fabric_crew p.estimate

lemma defect (c : Frost A t) : h.spot.Crew 300 (p.whole - p.lining) (dep x ^ 2) :=
  (fabric_crew (p.fine c)).congr fun _ =>
    .all (Eventually.of_forall fun _ => (Mat.sub_pull ..).symm)

lemma liner (c : Frost A t) (y : ℋ (X 4)) (hy : On x y) : h.slim.Net y p.lining 1 := by
  have j := h.jac_net hy
  exact ((j.clm tpL).bilinear (((p.regular c y hy).clm unpackCLM).bilinear j mmL) mmL).mono
    (by simp only [mul_one]; exact .refl)

lemma basin (i) : Basin (p.whole i D.p (keel x)) :=
  h.road.basin.near (p.crew.net.halo h.reserve i)

lemma liner_basin (c : Frost A t) (hy : On x y) (i) : Basin (p.lining i D.p y) := by
  apply Basin.near _ ((p.liner c y hy).halo (regular_reserve _ _) i)
  apply (p.basin 0).near
  have a : K.g.Dom (p.whole 0 D.p (keel x) - p.lining 0 D.p (keel x)) (dep x ^ 2) :=
    (p.defect c).net.base.val
  have fr := h.frost_iff.mp c
  have rootbound (y : ℋ (X 4)) (hy : On x y) : Fleck y (root x) := by
    simpa only [Fleck, dist_eq_norm] using! (h.validTier 0).cold hy fr
  have gap : Fleck y (keel x) := (rootbound y hy).trans (rootbound _ (buoy x).on_y).symm
  have pace (z : ℋ (X 4)) (hz : Ev (z ∈ segment ℝ (keel x) y)) :
      K.g.Drift 1 (p.lining 0 D.p) z 1 1 := by
    have w : On x z := by
      evt [hy, hz, (buoy x).on_y] with u v k
      exact (convex_segment ..).segment_subset k u v
    exact (Shell.sym_freeze (p.liner c _ w).base).drift.lower le_top
  apply (gap.dom (dom_seg pace)).trans
  apply Fleck.symm
  intro d; apply fr
  dominance only [a, d, h.dpos]

lemma tame (i j) : (h.tier i).Tame (p.whole j) (keel x) where
  temporal := (p.basin j).nbhd (f := uncurry (p.whole j)) (x := (D.p, keel x))
         (p.crew.uc j) (symmetry _)
  bounded := (p.basin j).size

lemma input (c : Frost A t) {i j} (le : j ≤ i) :
    (h.tier i).Input 1 (p.whole j) (p.lining j) where
  main := {
    regular := Flight.regular (p.liner c) le (by change cfg.N + 2 ≤ _; omega)
    tame := fun y hy => by
      have b := p.liner_basin c hy j
      exact ⟨b.nbhd (f := uncurry (p.lining j)) (x := (D.p, y))
         ((p.liner c y hy).any j).uc (symmetry _), b.size⟩
    aligns := Shell.aligns_of_eventually (p.skew c j)
  }
  precision := {
    fine := Flight.fine ((p.defect c).lower (by decide)) le
    tame := p.tame _ _
  }

lemma pair (c : Frost A t) (i : Fin 2) :
    (h.tier i.succ).Pair 1 (p.whole i.succ) (p.lining i.succ)
      (p.whole i.castSucc) (p.lining i.castSucc) (h.mesh.bonus i) where
  left := p.input c le_rfl
  right := p.input c (by fin_cases i <;> decide)
  regular := (edge_regular (p.liner c) i (by change cfg.N + 2 ≤ _; omega)).mono
    (by simp only [mul_one]; exact .refl)
  fine := edge_fine ((p.defect c).lower (by decide)) i

lemma pass {i j} (le : j ≤ i) : (h.tier i).Pass 1 (p.whole j) where
  tame := p.tame _ _
  fine := Flight.fine (p.crew.lower (by decide)) le
  cold c := ⟨_, p.input (h.frost_iff.mpr c) le⟩

lemma compare (i : Fin 2) : (h.tier i.succ).Compare 1
    (p.whole i.succ) (p.whole i.castSucc) (h.mesh.bonus i) where
  left := p.pass le_rfl
  right := p.pass (by fin_cases i <;> decide)
  fine := (edge_fine (p.crew.lower (by decide)) i).mono (by simp only [mul_one]; exact .refl)
  cold c := ⟨_, _, p.pair (h.frost_iff.mpr c) i⟩

abbrev form : ℋ (Stack n (Mat 4)) := fun i q => scale (p.whole i q)

lemma net : h.mesh.Net x p.form 1 := by
  have base := ((p.pass (le_refl 0)).lower (Nat.zero_le _)).scm (h.validTier _)
  have edge (i) := ((p.compare i).lower (Nat.zero_le _)).scm (h.validTier _)
  exact ⟨base, (edge 0).mono (by simp only [mul_one]; exact .refl),
    (edge 1).mono (by simp only [mul_one]; exact .refl)⟩

lemma net_slot {i j} (r : Reed.Fading i j) :
    h.mesh.Net x (fun k q z => p.form k q z i j) (boost x) := by
  have z := zero_slot r
  have base := ((p.pass (le_refl 0)).lower (Nat.zero_le _)).scm_slot (h.validTier _) z
  have edge (k) := ((p.compare k).lower (Nat.zero_le _)).scm_slot (h.validTier _) z
  exact ⟨base, edge 0, edge 1⟩

include p

lemma metric_det : ordinary.Dom (1 : ℋ ℝ) (A.model (D.L D.p) x).det := by
  apply (p.basin 2).det.congr_right
  evt [h.model_germ] with g
  have e : A.model (D.L D.p) x = scale (p.whole 2 D.p) x := g.self_of_nhds
  rw [e]
  exact (scaledCov_det ..).symm

lemma modelGear : D.Coating A t x (fun q => A.model (D.L q)) 1 :=
  h.coating (p.net.finish h.reserve) (h.scaled.lower (by decide)) h.model_germ .refl

lemma fading {i j} (r : Reed.Fading i j) : D.Cooling A t x
    (fun q z => A.model (D.L q) z i j) := by
  apply h.coating ((p.net_slot r).finish h.reserve) ((h.fading r).lower (by decide)) _ h.gain
  evt [h.model_germ] with v
  exact v.mono fun _ c => congrArg (fun m : Mat 4 => m i j) c

/-- Packed master. -/
abbrev garb : ℋ (Cloth n) :=
  triple (fun _ => (basis A).G) (fun q => p.mid q ∘ backs D A 1 q)
    (fun q => (loom D A q).G)

lemma garb_crew : h.spot.Crew 300 (fun i q z => p.garb i q (charts D A i q z)) 1 := by
  apply p.estimate.congr
  intro k; fin_cases k
  · exact .all (.refl ..)
  · evt [(h.chart_flip 1).left] with l
    exact l.mono fun z e => congrArg (p.mid z.1) e
  · exact .all (.refl ..)

lemma metric_layer : D.Layer A t x (D.tailCap A t) (ship D A) (metric D A) 214 := by
  exact h.layer (f := fun i q => tensor (p.garb i q)) (p.garb_crew.clm unpackCLM)
    ((h.road.cove.sym A).lower
      (((by decide : (214 : ℕ∞) ≤ 300).trans step300).trans steps_level)) (by decide)

lemma base_basin : Basin (metric D A D.p (ship D A D.p x)) :=
  h.road.cove.basin A |>.near ((p.estimate.clm unpackCLM).net.halo h.reserve 2)

lemma clear : Clear D A (ship D A D.p x) := by
  obtain ⟨a, o, c⟩ := p.base_basin
  apply mk_clear _ p.metric_layer.uc h.clock_layer.uc h.pot
  exact ⟨_, _, o, c, cv_const.congr' (h.cove.clock.mono fun e => e.self_of_nhds.symm)⟩

lemma chart :
    Ev (∀ᶠ z in 𝓝 (D.p, x), (D.plot A z.1).Chart z.2) := by
  evt [h.ship_flip.limit, slices h.ship_flip.fw 4, h.det_germ,
       slices p.metric_layer.uc 3, p.clear.2, h.clock_germ] with c ch d m o g
  filter_upwards [ch, d, c.eventually m, c.eventually (eventually_eventually_nhds.mpr o),
    c.eventually (eventually_eventually_nhds.mpr g)] with z ch d m o g
  have s : ContinuousAt (fun y => (z.1, y)) (ship D A z.1 z.2) :=
    continuousAt_const.prodMk_nhds continuousAt_id
  refine ⟨ch, d, Eventually.of_forall fun _ => rfl, ⟨m, ?_⟩, s.eventually g⟩
  filter_upwards [s.eventually o, s.eventually g] with y v e
  change clock D A z.1 y = dtCov at e
  rw [Temporal, ← e]
  exact v.1

lemma tail : D.TailGear A t x where
  metric := p.metric_layer
  clock := h.clock_layer
  settings := h.settings_layer
  regular := p.clear.2
  compact := p.clear.1.margin
  price i := ⟨h.price_in i, Pays.near h.valid (h.time.symm.add (.refl _)) i⟩
  pose := h.pose
  halo := h.halo
  map := h.map_gear
  unmap := h.ship_flip.back
  move := by evt [p.chart, h.ship_flip.left] with a b; exact a.and b
  inverse := h.ship_flip.right
  settings_axis := h.settings_axis
  columns := h.columnsGear
  columns_det := h.columns_det
  columns_model := h.postsGear
  model := p.modelGear
  model_det := p.metric_det
  model_slot := fun w => p.fading w

end Packet

def phCost (h : Flight D A t x) : ℋ (Index → ℝ) :=
  fun i => Sum.elim h.cap (fun _ => D.R) (reorder i)

variable (h)

lemma ph_lo (i) : K.g.Dom D.R (h.phCost i) := by
  unfold phCost
  cases reorder i
  · exact h.cap_lo _
  · exact .refl

def phMesh := h.meshFor h.phCost h.ph_lo

lemma ph_reserve : h.phMesh.Reserve 300 := by
  apply h.reserveFor
  intro i
  unfold phCost
  cases reorder i
  · exact h.cap_hi _
  · exact (h.cap_lo 0).trans (h.cap_hi 0)

lemma ph_hi (r : ℋ ℝ) (i) :
    K.g.Dom (h.phCost i) ((D.high A r).cap ((D.high A r).ν (x 0)) i) := by
  rcases i with (_|i|i)
  · exact .refl
  · cases i using Fin.cases with
    | zero => exact .refl
    | succ i => exact h.cap_nu (s := r) i.succ.succ
  · exact .refl

include h in
lemma ph_low_meter (r : ℋ ℝ) (i) :
    K.g.Dom (1 : ℋ ℝ) ((D.low A r).cap ((D.low A r).ν (x 0)) i) := by
  rcases i with (_|i|i)
  · exact .refl
  · cases i using Fin.cases with
    | zero => exact .refl
    | succ i =>
      change K.g.Dom _ (min (1 / Real.exp (rates.κ * x 0) ^ (0.5 : ℝ)) 1⁻¹)
      apply Dom.of_le
      evt [h.dle] with e
      rw [dep, depth, sub_zero] at e
      rw [norm_one, inv_one]
      refine (le_min ?_ le_rfl).trans (le_abs_self _)
      rw [le_div_iff₀ (by positivity), one_mul]
      exact Real.rpow_le_one (by positivity) e (by norm_num)
  · exact .refl

end Flight
namespace Flight

variable {h : Flight D A t (Ray.event t z)}

lemma net_phase {f : ℋ (Mesh.Fields n ZZ E)} {s : ℋ ℝ}
    (b : (h.tier 0).PhaseSym z.2 (f 0) s)
    (edge : ∀ i : Fin 2, (h.tier i.succ).PhaseSym z.2 (f i.succ - f i.castSucc)
      (h.mesh.bonus i * s)) :
    h.phMesh.Net (t, z) (fun i q a => f i q (foldL a)) s where
  base := fold_sym rfl b 1 (by intro i; cases reorder i <;> exact .refl)
  step := fold_sym rfl (edge 0) h.ledger.Cap (by
    intro i
    cases reorder i
    · exact .refl
    · exact h.ledger.spend.unit)
  tail := fold_sym rfl (edge 1) h.phCost (by
    intro i
    unfold phCost
    cases reorder i
    · exact .refl
    · exact h.ledger.spend.unit)

abbrev Momentum (t : ℋ ℝ) (z : ℋ (Ray.Phase 3)) :=
  (buoy (Ray.event t z)).Momentum z.2

lemma at_momentum (h : Flight D A t (Ray.event t z)) (mom : Momentum t z) (i) :
    (h.tier i).Momentum z.2 :=
  ⟨mom.neg, mom.lower.of_ordinary, mom.upper.of_ordinary⟩

abbrev roll (D : Reed n) (A : ℋ Rail) : ℋ (X n → Z → Ray.Phase 3) :=
  fun q => (D.plot A q).shell

abbrev launch0 (n : ℕ) (A : ℋ Rail) : ℋ (X n → Z → Ray.Phase 3) := fun _ => A.nominal.shell

lemma roll_germ (h : Flight D A t (Ray.event t z)) :
    h.ledger.Germ (t, z) (roll D A) (fun q => wind (skin (loom D A q))) := by
  evt [h.moving_germ] with g
  have c : Continuous (fun a : X n × Z => (a.1, (foldL a.2).1)) :=
    continuous_fst.prodMk ((foldL.continuous.comp continuous_snd).fst)
  filter_upwards [(c.continuousAt (x := (D.p, t, z))).eventually g] with a e using wind_eq _ _ _ e

lemma launch0_germ (h : Flight D A t (Ray.event t z)) :
    h.ledger.Germ (t, z) (launch0 n A) (fun _ => wind (Dive.innerSkin A)) := by
  evt [h.shell_germ] with g
  exact (show ContinuousAt Prod.snd (D.p, t, z) from continuousAt_snd).eventually g

namespace Packet
variable (p : h.Packet) (mom : Momentum t z)
include p mom

lemma rhs : h.ledger.Stitch 300 (t, z) h.phCost (launch0 n A) (roll D A)
    (boost (Ray.event t z)) := by
  have u := net_phase (h := h) (f := fun i => (h.tier 0).rhs (p.whole i))
    ((p.pass le_rfl).rhs (h.validTier _) (h.at_momentum mom _))
    (fun i => (p.compare i).rhs (h.validTier _) (h.at_momentum mom _))
  exact (u.finish h.ph_reserve).congr h.launch0_germ h.roll_germ

lemma angular : h.ledger.Stitch 300 (t, z) h.phCost
    (fun q a => lateral (launch0 n A q a))
    (fun q a => lateral (roll D A q a))
    (floorD t ^ (0.9 : ℝ)) := by
  have u := net_phase (h := h) (f := fun i q a => lateral ((h.tier 0).rhs (p.whole i) q a))
    ((p.pass le_rfl).angular (h.validTier _) (h.at_momentum mom _))
    (fun i => (p.compare i).angular (h.validTier _) (h.at_momentum mom _))
  refine (u.finish h.ph_reserve).congr
    (h.launch0_germ.mono fun g => g.mono fun _ e => congrArg lateral e)
    (h.roll_germ.mono fun g => g.mono fun _ e => congrArg lateral e)

lemma ordinary_wind :
    ordinary.Sym 3 (roll D A D.p) (t, z) 1 (boost (Ray.event t z)) ∧
    ordinary.Sym 3 (fun a => lateral (roll D A D.p a)) (t, z) 1 (floorD t ^ (0.9 : ℝ)) := by
  have g := h.wind_bound mom
  exact ⟨(p.rhs mom).restore (l := 3) (by decide)
    ((g.1.congr h.shell_germ).lower (by decide)),
    (p.angular mom).restore (l := 3) (by decide) ((g.2.lower (by decide)).congr
      (h.shell_germ.mono fun j => j.mono fun _ e => congrArg lateral e))⟩

lemma mist_wind :
    K.g.Sym 3 (fun a => roll D A D.p a - A.nominal.shell a) (t, z) 1 mist :=
  ((p.rhs mom).low.lower (by decide)).mono (by dominance only [h.boost_le.of_ordinary (G := K.g)])

abbrev tailBound (D : Reed n) (A : ℋ Rail) (t : ℋ ℝ) (z : ℋ (Ray.Phase 3))
    (M : Meter n) := M.TailBound K D.p (roll D A) (t, z) (M.cap (M.ν t)) t

lemma meters (pay : Pays D (t + A.c.center) (r + A.c.center)) :
    tailBound D A t z (D.high A r) ∧ tailBound D A t z (D.low A r) := by
  have d {a b : ℝ} (le : b ≤ a) :
      K.g.Dom (floorD t ^ a) (Real.exp (rates.κ * t) ^ b) := by
    have i : Ev (0 < floorD t) := h.dpos
    have j : Ev (floorD t ≤ 1) := h.dle
    have u : K.g.Dom (floorD t ^ a) (floorD t ^ b) := by dominance only [le, i, j]
    simpa only [floorD, depth, sub_zero] using u
  have g := d gains.2.1.le
  have l := d (by norm_num : (0.8 : ℝ) ≤ 0.9)
  have c := h.ph_hi r
  have b := fun i => (h.ph_lo i).trans (c i)
  have e := h.ph_low_meter r
  exact ⟨⟨(p.rhs mom).lace.high_out pay c b (by decide) g,
    (p.angular mom).lace.high_out pay c b (by decide) l⟩,
    (p.rhs mom).lace.low_out pay e (by decide) g,
    (p.angular mom).lace.low_out pay e (by decide) l⟩

end Packet

end Flight

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Flying
