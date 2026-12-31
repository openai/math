module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pigment.Ex
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.World
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Beams
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.GentleFixed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Change
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Beat.Gauges
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Sky.Flight
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Rings
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.IVPairTemporal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping.Block
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GeometrySectorAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GeometryHorizonCrossing
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pigment

open Stabilization

/-!
# Transport of joint measurements to the expanding chamber

This proves `Ex.API`. Think of looking at the same chamber
in two orientations, *west* = shrinking (toward increasing shrinking
clock), and *east* = expanding (toward increasing expanding clock and
decreasing shrinking clock). The measurements are phase variations
from the past and tester evaluations against outgoing stress sends;
taken jointly on balanced stencils, they tell us about bilinear forms
on pairs of modes (illumination). Given the Ward matching (`ThreadEq`)
connecting modes in the two orientations, we can switch orientation
and still see all such bilinear forms.

* Parts I (geometry) and II (continuity): expanding measurements.
  We enter through an artificial collar section and integrate to
  the event; for the outgoing arcs we go all the way to the future,
  benefitting from the exponential factor in the stress send which
  in this orientation is *decaying*. In particular it beats growth
  of wave momentum.
* Part III (endpoint identity): contract the thread with ray stress.
  Schematically
```
 phase variation + endpoint gauge jump = factor × dual measurement in opposite clock .
```
  The factor is nonzero depending only on orientation and event time.
  Indeed on pulling back to the same chamber we have the metric
  variation plus a Lie derivative on one side, and on the other
  the tester after the normalization dual to sending stress. The
  contraction with ray stress ignores pure traces; the Lie term
  contributes an exact time derivative. And the physical scaling
  along the ray is exactly what's needed for outgoing stress weights.
* Part IV (application): the identity works over actual reading ranges.
  This needs entry geometry, matching of finite cutoffs, and integrability
  and decay on the tail. The shrinking thread gauge can be controlled
  there by the expanding stress estimate method, thanks to its twist.
  At the event use quartet balance — no requirement that gauges be
  aligned there.
* Conclusion: paired data on a quartet in west (with illumination by
  hypothesis) are, modulo nonzero scalars and invertible basis changes
  from the mode matching, paired data in *reverse order* on a quartet
  in east. This also explains using **joint** illumination.
-/

set_option autoImplicit false
noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching Stabilization.Branching.Stab

open Set Filter SmoothBranching.Stab.Port Stabilization.Branching.Stab.Port Bichar SmoothBranching.EAlg Stabilization.Branching.EAlg
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "U" => Ground (Ten ℝ)

/-!
# I. Geometry of the expanding chamber readings

The entry level can be any of the spacelike levels in the collar.
We obtain visits by first getting exit in the *reverse*, shrinking
picture. Here the sight condition gives travel across and beyond the
horizon, all the way out, while the opposite tail of the ray approaches
the horizon. We use just travel. The trajectories convert straightforwardly
between the two orientations; on that conversion we keep the part
through the collar including the tail pointing into the chamber.

* Collar level ordering, entry continuity.
* Geometry given the metric matching condition, and frequency estimate.
-/

namespace Ex

open SmoothBranching.Cyl Stabilization.Branching.Cyl Stabilization.Branching.Cal
local notation "band" => Icc (0.126 : ℝ) 0.14

variable {g : Met} {a : Sky} {s t r : ℝ}

/-! ## Collar geometry -/

abbrev core : Set (V 3) := {x | 0.126 ≤ radF x}
abbrev tube := sp ⁻¹' core
private theorem inner : (0.126 : ℝ) ∈ band := by norm_num

abbrev R (x : V 4) := radF (sp x)
abbrev curve (g : Met) (a : Sky) (t : ℝ) := R (a.atTime g t).1

theorem continuous_R : Continuous R := continuous_radF.comp continuous_sp

theorem continuous_curve (h : a.LivesTo g t) : ContinuousAt (curve g a) t :=
  continuous_R.continuousAt.comp h.deriv.continuousAt.fst

def Levels (g : Met) : Prop :=
  ∀ x, R x ∈ band → Rising (Cone.ofSlice (g x)) x R

namespace Levels

variable (l : Levels g)
include l

theorem strict (hs : a.LivesTo g s) (ht : a.LivesTo g t) (hst : s < t)
    (hr : r ∈ band) (h : r ≤ curve g a s) : r < curve g a t := by
  have lives u (hu : u ∈ Icc s t) : a.LivesTo g u :=
    hs.trans ((hs.changeStart ht).sub (by
      rw [Sky.t_atTime, uIcc_of_le hst.le]; exact hu))
  refine Geometry.Sector.after_crossing hst (fun _ hu => continuous_curve (lives _ hu)) ?_ h
  intro u hu he
  have hd := (lives _ hu).raw
  have hh : DifferentiableAt ℝ R (a.atTime g u).1 :=
    (contDiff_radF.comp contDiff_sp).differentiable (by simp) _
  change 0 < deriv (R ∘ fun v => tx v (ray g a.t a.phase v).1) u
  rw [(hh.hasFDerivAt.comp_hasDerivAt u hd.base_deriv).deriv]
  exact l _ (show curve g a u ∈ band from he.symm ▸ hr) _
    (tang_causal hd.finish.1.sliced hd.finish.2)
    (fun e => by simpa [tang] using congrFun e 0)

theorem order (hs : a.LivesTo g s) (ht : a.LivesTo g t)
    (hr : r ∈ band) (he : curve g a t = r) :
    (curve g a s ≤ r ↔ s ≤ t) ∧ (curve g a s < r ↔ s < t) := by
  rcases lt_trichotomy s t with h | rfl | h
  · have hl : curve g a s < r := lt_of_not_ge fun hn =>
      he.not_gt (l.strict hs ht h hr hn)
    exact ⟨iff_of_true hl.le h.le, iff_of_true hl h⟩
  · simp [he]
  · have hl := l.strict ht hs h hr he.ge
    exact ⟨iff_of_false hl.not_ge h.not_ge, iff_of_false hl.not_gt h.not_gt⟩

theorem build (ha : 0.14 < R a.1) {u} (hu : u ≤ a.t)
    (hl : ∀ t, u ≤ t → a.LivesTo g t)
    (he : curve g a u ≤ 0.126) : Transit g a := by
  have high : 0.14 < curve g a a.t := by simpa [curve]
  have hit r (hr : r ∈ band) : ∃ v ∈ Icc u a.t, curve g a v = r :=
    intermediate_value_Icc hu
      (fun _ h => (continuous_curve (hl _ h.1)).continuousWithinAt)
      ⟨he.trans hr.1, hr.2.trans high.le⟩
  obtain ⟨v, hv, hve⟩ := hit _ inner
  have hv' := hl _ hv.1
  have through {t} (ht : v ≤ t) : a.ThroughTo g tube t := by
    refine Sky.throughTo_iff.mpr ⟨hl _ (hv.1.trans ht), fun w hw => ?_⟩
    have vw : v ≤ w := (le_min hv.2 ht).trans hw.1
    exact not_lt.mp (((l.order (hl _ (hv.1.trans vw)) hv' inner hve).2).not.mpr vw.not_gt)
  have spec {r} (hr : r ∈ band) :
      a.ThroughTo g tube (entry g a r) ∧ curve g a (entry g a r) = r := by
    refine Classical.epsilon_spec (p := fun t => a.ThroughTo g tube t ∧ curve g a t = r) ?_
    obtain ⟨t, ht, he⟩ := hit r hr
    exact ⟨t, through ((l.order hv' (hl _ ht.1) hr he).1.mp (hve.le.trans hr.1)), he⟩
  obtain ⟨hl₁, he₁⟩ := spec inner
  have full {t} (ht : entry g a 0.126 ≤ t) : a.ThroughTo g tube t :=
    through (((l.order hv' hl₁.livesTo inner he₁).1.mp hve.le).trans ht)
  exact {
    high := ha
    ne := hv'.start.2
    entry_mem hr := by
      obtain ⟨h, e⟩ := spec hr
      refine ⟨(l.order hl₁.livesTo h.livesTo hr e).1.mp (he₁.le.trans hr.1), ?_⟩
      exact lt_of_not_ge fun hle =>
        high.not_ge (((l.order (hl _ hu) h.livesTo hr e).1.mpr hle).trans hr.2)
    hits hr := (spec hr).2
    through := full
    le ht hr := (l.order (full ht).livesTo (spec hr).1.livesTo hr (spec hr).2).1
    lt ht hr := (l.order (full ht).livesTo (spec hr).1.livesTo hr (spec hr).2).2
  }

theorem inherit {g₀ : Met} (h : Transit g₀ a) (he : ∀ x ∈ tube, g =ᶠ[𝓝 x] g₀) :
    Transit g a := by
  refine l.build h.high (h.entry_mem inner).2.le
    (fun _ ht => ((h.through ht).congr he).1.lives) ?_
  rw [curve, Sky.atTime, ((h.through le_rfl).congr he).2]
  exact (h.hits inner).le

theorem continuity (hr : r ∈ band) (he : ∀ᶠ b in 𝓝 a, Transit g b) :
    ContinuousAt (fun b => entry g b r) a := by
  let u := entry g a r
  have lives b (hb : Transit g b) : b.LivesTo g (entry g b r) :=
    (hb.through (hb.entry_mem hr).1).lives
  have h := he.self_of_nhds
  have hl : a.LivesTo g u := lives _ h
  have ev : ∀ᶠ t in 𝓝 u, a.LivesTo g t :=
    (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hl.eventually
  have ev' t (ht : a.LivesTo g t) : ∀ᶠ b in 𝓝 a, b.LivesTo g t :=
    (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually ht.eventually
  have cont t (ht : a.LivesTo g t) :
      ContinuousAt (fun b => curve g b t) a :=
    continuous_R.continuousAt.comp
      (ht.continuousAt.fst.comp (f := fun b => (b, t))
        (continuousAt_id.prodMk_nhds tendsto_const_nhds))
  apply tendsto_order.2
  constructor
  · intro s hs
    obtain ⟨t, ht, hst, htu⟩ : ∃ t, a.LivesTo g t ∧ s < t ∧ t < u :=
      ((ev.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT hs)).exists
    have cl := (l.order ht hl hr (h.hits hr)).2.mpr htu
    filter_upwards [he, ev' _ ht, (cont _ ht).eventually (gt_mem_nhds cl)]
      with b hb ht hc
    exact hst.trans ((l.order ht (lives _ hb) hr (hb.hits hr)).2.mp hc)
  · intro s hs
    obtain ⟨t, ht, hut, hts⟩ : ∃ t, a.LivesTo g t ∧ u < t ∧ t < s :=
      ((ev.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT hs)).exists
    have cl := l.strict hl ht hut hr (h.hits hr).ge
    filter_upwards [he, ev' _ ht, (cont _ ht).eventually (lt_mem_nhds cl)]
      with b hb ht hc
    have hlt : r < curve g b t := hc
    exact (lt_of_not_ge ((l.order ht (lives _ hb) hr (hb.hits hr)).1.not.mp hlt.not_ge)).trans hts

end Levels

/-! ## Through time reversal -/

def turn (a : Sky) : Sky := (revT a.1, -a.2)

@[simp] theorem turn_turn (a : Sky) : turn (turn a) = a := by simp [turn]
@[simp] theorem turn_t (a : Sky) : (turn a).t = -a.t := rfl

theorem phase_turn (a : Sky) : (turn a).phase = Damping.reversePhase a.phase := by
  simp [turn, Sky.phase, Damping.reversePhase]

theorem continuous_turn : Continuous turn :=
  (contDiff_revT.continuous.comp continuous_fst).prodMk continuous_snd.neg

structure Reversal (K : Set (V 3)) (g g' : Met) : Prop where
  reg x : sp x ∈ K → Regular g x
  target x : sp x ∈ K → Regular g' x
  germ x : sp x ∈ K → g =ᶠ[𝓝 x] revMet g'

namespace Reversal

variable {K : Set (V 3)} {g' : Met} (h : Reversal K g g')
include h

theorem rev : Reversal K g' g where
  reg := h.target
  target := h.reg
  germ x hx := by
    rw [← revMet_revMet g']
    have he := h.germ (revT x) (by simpa)
    filter_upwards [contDiff_revT.continuous.continuousAt.eventually he.symm]
      with _ he using congrArg (pull · revM) he

theorem mono {K'} (hk : K' ⊆ K) : Reversal K' g g' :=
  ⟨fun _ hx => h.reg _ (hk hx), fun _ hx => h.target _ (hk hx),
    fun _ hx => h.germ _ (hk hx)⟩

theorem congr {g₁ : Met} (he : ∀ x, sp x ∈ K → g₁ =ᶠ[𝓝 x] g) : Reversal K g₁ g' :=
  ⟨fun _ hx => (h.reg _ hx).congr (he _ hx), h.target,
    fun _ hx => (he _ hx).trans (h.germ _ hx)⟩

theorem local_eq (x) (hx : sp x ∈ K) :
    Regular g x ∧ Regular g' (revT x) ∧
    g =ᶠ[𝓝 x] fun y => pull (g' (revT y)) (jacmat revT y) :=
  ⟨h.reg x hx, h.target _ (by simpa), by simp_rw [jac_revT]; exact h.germ _ hx⟩

variable [ChangeAPI]

theorem freq {ν : ℝ} (hf : Damping.Freq ν g' K) : Damping.Freq ν g K :=
  hf.reverse_time h.local_eq

theorem through (ht : a.ThroughTo g (sp ⁻¹' K) t) :
    (turn a).ThroughTo g' (sp ⁻¹' K) (-t) ∧
      (turn a).atTime g' (-t) = turn (a.atTime g t) := by
  obtain ⟨ht, he⟩ := Damping.through_reverse h.local_eq ht
  constructor
  · rw [Sky.ThroughTo, turn_t, phase_turn]; exact ht
  · apply Sky.ext_t (by simp)
    rw [phase_turn, Sky.phase_atTime, Sky.phase_atTime, phase_turn, turn_t, he]

end Reversal

/-! ## Chamber matching -/

theorem core_subset : core ⊆ Damping.coreI := fun _ hx =>
  ((le_radF_iff (by norm_num) (by norm_num)).mp hx).trans (by norm_num [rflip])

variable [SiteCore] {φ : Farm} {b : Shell} {u : U}

namespace Matched

variable (h : Matched φ b u)
include h

theorem farm : φ.Valid := let ⟨_, hh⟩ := h.header; hh.farm
theorem pos : 0 < b.P := let ⟨_, hh⟩ := h.header; hh.P_pos

theorem high (ha : Reaches φ b a) : 0.14 < R a.1 :=
  (lt_radF_iff (by norm_num) (by norm_num)).mpr
    ((ha.small.trans h.farm.rho_lt).trans (by norm_num [rflip]))

theorem germ x (hx : sp x ∈ core) : Ha.met u =ᶠ[𝓝 x] geP b.g := by
  have hl : 0.123 < R x := lt_of_lt_of_le (by norm_num) hx
  filter_upwards [continuous_R.continuousAt.eventually (lt_mem_nhds hl)] with y hy
  exact h.met ⟨hy.le, (radF_lt _).le.trans (by norm_num)⟩

theorem levels₀ : Levels (geP b.g) :=
  let ⟨_, hh⟩ := h.header
  fun _ hx => hh.base.rad_eP ⟨le_trans (by norm_num) hx.1, hx.2⟩

theorem levels : Levels (Ha.met u) := by
  intro x hx
  rw [(h.germ x hx.1).self_of_nhds]
  exact h.levels₀ x hx

variable [HeaderWorld]

theorem around' [BeamAPI] (ha : Reaches φ b a) : ∀ᶠ e in 𝓝 a, Reaches φ b e := by
  obtain ⟨_, hh⟩ := h.header
  filter_upwards [((continuous_rad.comp continuous_sp).comp
      continuous_fst).continuousAt.eventually (gt_mem_nhds ha.small),
    continuous_turn.continuousAt.eventually (hh.rev.beams.sight_nhds ha.sight)]
    with e he h
  exact ⟨he, h (by simp only [turn, sp_revT]; exact he.le)⟩

variable [ChangeAPI]

theorem wide : Reversal Damping.coreI (geP b.g) b.rev.i := by
  obtain ⟨_, hh⟩ := h.header
  refine {
    reg := fun x hx => (hh.live.atlas_at x (hh.base.face_eP ?_)).source
    target := fun x hx => (hh.rev.live.atlas_at x
      (hh.rev.base.face_i (le_trans hx (by norm_num)))).source
    germ := fun _ _ => .of_forall (congrFun (geP_mirror b.g))
  }
  exact (le_radF_iff (by norm_num) (by norm_num)).mpr
    (le_trans hx (by norm_num [rflip]))

theorem narrow : Reversal core (Ha.met u) b.rev.i :=
  (h.wide.mono core_subset).congr h.germ

theorem freq' : Damping.Freq (1.01 / φ.θ.S) (Ha.met u) core :=
  let ⟨_, hh⟩ := h.header
  h.narrow.freq (hh.rev.ma.i.subset core_subset)

end Matched

/-! ## Reaching the collar -/

open Geometry

variable [HeaderFace] [BeamAPI] [Sheet.BasinAPI]

-- Shrinking description: travel to the wall, using fake escape.

private theorem exit (h : Header φ r b) (ha : Sight φ b a.1 a.2) :
    ∃ t, a.t ≤ t ∧ rad (sp (a.atTime b.i t).1) = 0.138 ∧
      ∀ s, s ≤ t → a.ThroughTo b.i (sp ⁻¹' Damping.coreI) s := by
  have v := h.beams.visionI ha
  have hd : b.sheet.defect a.t (normed a.phase) ≠ 0 := by
    intro he
    have hc := congrArg Prod.fst he
    rw [Sheet.defect_fst] at hc
    change b.sheet.gap (tx a.t a.phase.1) = 0 at hc
    rw [Sky.tx_phase] at hc
    exact v.vertex.gap.ne hc
  obtain ⟨t, ht, hf, he, -⟩ := h.arena_f.escape (ha.tube.trans <|
    h.farm.rho_lt.le.trans (by norm_num [Sector.R])) ha.ne hd
  have real := v.fake.mpr (RayOn.of_through hf)
  have heq := real.pos
  have alive := real.through
  rw [tx_zero] at heq alive
  rw [sp_tx] at heq
  refine ⟨t, ht, ?_, fun s hs => ?_⟩
  · rw [Sky.atTime, Sky.ofPhase, sp_tx]
    exact (congrArg rad heq).trans he
  · have ok : Through b.i (shell 0 Sector.R) a.t a.phase s := by
      rcases le_total s a.t with hh | hh
      · exact v.past hh
      · exact alive.sub (mem_uIcc_of_le hh hs)
    exact ok.mono (fun _ hx => hx.2)

namespace Matched

variable [ChangeAPI] [HeaderWorld] (h : Matched φ b u)
include h

theorem transit' (ha : Reaches φ b a) : Transit (Ha.met u) a := by
  obtain ⟨_, hh⟩ := h.header
  obtain ⟨t, ht, he, ht'⟩ := exit (a := turn a) hh.rev ha.sight
  rw [turn_t] at ht
  apply h.levels.inherit _ h.germ
  refine h.levels₀.build (h.high ha) (u := -t) (neg_le.mp ht) ?_ ?_
  · intro s hs
    have hl := h.wide.rev.through (ht' (-s) (neg_le.mp hs))
    rw [turn_turn, neg_neg] at hl
    exact hl.1.lives
  · have hc := (h.wide.rev.through (ht' t le_rfl)).2
    rw [turn_turn] at hc
    rw [curve, hc, R, turn, sp_revT]
    exact (radF_le_iff (by norm_num) (by norm_num)).mpr (le_trans (by norm_num [rflip]) he.ge)

theorem entry_continuous' (ha : Reaches φ b a) (r) (hr : r ∈ band) :
    ContinuousAt (fun e => entry (Ha.met u) e r) a :=
  h.levels.continuity hr ((h.around' ha).mono fun _ => h.transit')

end Matched
end Ex

/-!
# II. Continuity of expanding chamber readings

On normalized momenta and a period box the relevant sky quantities are
continuous. A general bound for homogeneous quantities of degree one in
momentum uses the frequency estimate and the period box. In particular
with the expanding-chamber weight, we get exponential tail control.
-/

namespace Ex
open SmoothBranching.Extensions

open MeasureTheory Stabilization.Branching.Cal Stabilization.Branching.EAlg.Reduced

variable {g : Met} {a : Sky} {u v w : U} {t : ℝ}

/-! ## Readings -/

def primal (g : Met) (u y : U) (e : Sky) (t : ℝ) : ℝ :=
  Sky.rhs g (Sky.variation u.uncurry y.uncurry) (e.atTime g t)

def dual (σ : ℝ) (g : Met) (v z : U) (e : Sky) (t : ℝ) : ℝ :=
  z.uncurry (e.atTime g t).1 ⬝ᵥ stress g v.uncurry (σ * (t - e.t)) (e.atTime g t)

/-! ## Finite intervals -/

private theorem segment {S : Set Sky} {f : Sky → ℝ → ℝ} {l r : Sky → ℝ}
    (hl : ContinuousOn l S) (hr : ContinuousOn r S)
    (he : ∀ a ∈ S, l a ≤ r a)
    (hc : ∀ a ∈ S, ∀ t ∈ Icc (l a) (r a), ContinuousAt f.uncurry (a, t)) :
    ContinuousOn (fun a => ∫ t in Icc (l a) (r a), f a t) S := by
  let k (a : S) (t : ℝ) := f a (max (l a) (min t (r a)))
  have hk : Continuous k.uncurry := continuous_iff_continuousAt.mpr fun q =>
    (hc _ q.1.2 _ ⟨le_max_left .., max_le (he _ q.1.2) (min_le_right q.2 _)⟩).comp_of_eq (x := q)
      ((continuous_subtype_val.comp continuous_fst).prodMk
        ((hl.domRestrict.comp continuous_fst).max
          (continuous_snd.min (hr.domRestrict.comp continuous_fst)))).continuousAt rfl
  have prim {L : Sky → ℝ} (h : ContinuousOn L S) :
      Continuous fun a : S => ∫ t in 0..L a, k a t :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hk h.domRestrict
  rw [continuousOn_iff_continuous_domRestrict]
  refine ((prim hr).sub (prim hl)).congr (fun a => ?_)
  have hk₁ : Continuous (k a) := hk.comp (continuous_const.prodMk continuous_id)
  simp only [Set.domRestrict_apply, Pi.sub_apply, sub_eq_iff_eq_add', integral_Icc_eq_integral_Ioc]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hk₁.intervalIntegrable 0 (l a)) (hk₁.intervalIntegrable (l a) (r a)),
    intervalIntegral.integral_of_le (he _ a.2)]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioc fun t ht => by
    simp only [k, min_eq_left ht.2, max_eq_right ht.1.le]

/-! ## Bounds for homogeneous quantities -/

structure Controlled (P : ℝ) (f : Sky → ℝ) : Prop where
  continuous (a : Sky) : sp a.1 ∈ core → a.2 ≠ 0 → ContinuousAt f a
  periodic (a : Sky) : sp a.1 ∈ core → f (a.shift P) = f a
  dilate (a : Sky) (r : ℝ) : 0 < r → f (a.dilate r) = r • f a

namespace Controlled

variable {P : ℝ} {f : Sky → ℝ} (h : Controlled P f)
include h

theorem compact (hp : 0 < P) : ∃ C : ℝ, 0 < C ∧
    ∀ a : Sky, sp a.1 ∈ core → a.2 ≠ 0 → ‖f a‖ ≤ rad a.2 * C := by
  have hk : IsCompact ((Icc 0 P ×ˢ core) ×ˢ {p : V 3 | rad p = 1}) :=
    (isCompact_Icc.prod (isCompact_le_radF (by norm_num) (by norm_num))).prod
      (isCompact_rad_eq _)
  let M (q : (ℝ × V 3) × V 3) : Sky := (tx q.1.1 q.1.2, q.2)
  have hc : Continuous M :=
    ((txCLE 3).continuous.comp continuous_fst).prodMk continuous_snd
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn (f := f ∘ M)
    (fun q hq => ((h.continuous (M q) (by simpa [M] using hq.1.2)
      (rad_pos_iff.mp (by rw [show rad q.2 = 1 from hq.2]; exact one_pos))).comp
        hc.continuousAt).continuousWithinAt)
  refine ⟨max C 1, lt_max_of_lt_right one_pos, ?_⟩
  rintro ⟨x, p⟩ hx hp₀
  let n := dir p
  have hn : rad n = 1 := rad_dir hp₀
  have hr : 0 < rad p := rad_pos_iff.mpr hp₀
  let φ (t : ℝ) := f (tx t (sp x), n)
  have hh : Function.Periodic φ P := by
    intro t
    dsimp [φ]
    simpa only [Sky.shift, ← tx_add, add_zero] using
      h.periodic (tx t (sp x), n) (by simpa)
  have eq := h.dilate (x, n) _ hr
  simp only [Sky.dilate, n, rad_smul_dir] at eq
  change ‖f (x, p)‖ ≤ rad p * _
  rw [eq, norm_smul, Real.norm_of_nonneg hr.le]
  obtain ⟨m, hm⟩ := (existsUnique_add_zsmul_mem_Ico hp (x 0) 0).exists
  rw [zero_add] at hm
  have k : ‖φ (x 0 + m • P)‖ ≤ C :=
    hC ((_, _), _) ⟨⟨⟨hm.1, hm.2.le⟩, hx⟩, hn⟩
  rw [hh.zsmul m] at k
  dsimp [φ] at k
  rw [tx_sp] at k
  exact mul_le_mul_of_nonneg_left (k.trans (le_max_left ..)) hr.le

theorem travel (hp : 0 < P) (a : Sky) (hf : Damping.Freq 1 g core) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ e : Sky in 𝓝 a, ∀ t, e.t ≤ t → e.ThroughTo g tube t →
      Real.exp (-2 * (t - e.t)) * ‖f (e.atTime g t)‖ ≤ C * Real.exp (-t) := by
  obtain ⟨L, hL, k⟩ := h.compact hp
  obtain ⟨b, hb, D, hD⟩ := hf
  let cost (e : Sky) := Real.exp e.t * rad e.2 * Real.exp D * L
  have hc : Continuous cost :=
    (((Sky.continuous_t.rexp.mul (continuous_rad.comp continuous_snd)).mul
      continuous_const).mul continuous_const)
  let C := max (cost a + 1) 1
  refine ⟨C, lt_max_of_lt_right one_pos, ?_⟩
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds
    (show cost a < C from lt_max_of_lt_left (lt_add_one _)))] with e he
  intro t ht h
  have hn₀ := rad_pos_iff.mpr h.livesTo.start.2
  have hn := rad_pos_iff.mpr h.livesTo.finish.2
  have hr : rad (e.atTime g t).2 ≤ Real.exp (D + (t - e.t)) * rad e.2 := by
    rw [← div_le_iff₀ hn₀, ← Real.log_le_iff_le_exp (div_pos hn hn₀)]
    have hlog := (abs_le.mp (hD h)).1
    rw [←neg_le_neg_iff, neg_neg, ←Real.log_inv,
      abs_of_nonneg (sub_nonneg.mpr ht), mult, inv_div] at hlog
    exact hlog.trans (add_le_add le_rfl
      (mul_le_of_le_one_left (sub_nonneg.mpr ht) hb.2.le))
  calc
    _ ≤ Real.exp (-2 * (t - e.t)) * ((Real.exp (D + (t - e.t)) * rad e.2) * L) :=
      mul_le_mul_of_nonneg_left ((k _ h.finish h.livesTo.finish.2).trans
        (mul_le_mul_of_nonneg_right hr hL.le)) (Real.exp_pos _).le
    _ = cost e * Real.exp (-t) := by
      rw [← mul_assoc, ← mul_assoc, ← Real.exp_add,
        show -2 * (t - e.t) + (D + (t - e.t)) = e.t + D + -t by ring,
        Real.exp_add, Real.exp_add]
      dsimp [cost]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right he.le (Real.exp_pos _).le

end Controlled

/-! ## Regularity -/

/-- The field is recoverable locally from its metric. -/
theorem at_field {x : V 4} (h : Regular (Ha.met u) x) :
    Good (u.uncurry x) ∧ ContDiffAt ℝ 2 u.uncurry x := by
  refine ⟨(sliced_decode _).mp h.sliced, ?_⟩
  exact (encode_cd h.cd h.sliced).congr_of_eventuallyEq
    (h.sliced_near.mono fun _ hs => (encode_decode ((sliced_decode _).mp hs)).symm)

theorem phase_continuous (h : a.LivesTo (Ha.met u) t) (hv : Continuous v.uncurry) :
    ContinuousAt (fun p : Sky × ℝ => primal (Ha.met u) u v p.1 p.2) (a, t) := by
  obtain ⟨hr, hn⟩ := h.finish
  have hu := (at_field hr).2
  have hv' : ContinuousAt (Sky.variation u.uncurry v.uncurry) (a.atTime (Ha.met u) t).1 := by
    rw [funext (Sky.variation_apply u.uncurry v.uncurry)]
    exact ((continuousAt_const (y := (2 : ℝ))).mul (size_cd hu).continuousAt).rexp.smul
      ((lift_cd hu).continuousAt.matrix_mulVec hv.continuousAt)
  exact ((Sky.cd_src hr.sliced hn hr.cd).continuousAt.dotProduct
    (hv'.comp continuousAt_fst)).neg.comp_of_eq h.continuousAt rfl

/-- At launch weight. -/
def light (u : U) (a : Sky) := stress (Ha.met u) u.uncurry 0 a

theorem light_continuous (hr : Regular (Ha.met u) a.1) (hn : a.2 ≠ 0) :
    ContinuousAt (light u) a :=
  let ⟨hg, hu⟩ := at_field hr
  (continuousAt_const (y := 2 * Real.exp (2 * 0))).smul
    ((((normE_cd hu hg).matrix_inv hg.normE_det).continuousAt.comp
      continuousAt_fst).matrix_mulVec (Sky.cd_src hr.sliced hn hr.cd).continuousAt)

theorem light_dilate (u : U) (a : Sky) {r : ℝ} (hr : 0 < r) :
    light u (a.dilate r) = r • light u a := by
  unfold light stress
  rw [Sky.src_dilate hr, Matrix.mulVec_smul, smul_comm]
  rfl

def meter (u w : U) (a : Sky) := w.uncurry a.1 ⬝ᵥ light u a

def lag (u : U) (f : Sky → ℝ) (a : Sky) (t : ℝ) :=
  Real.exp (-2 * (t - a.t)) • f (a.atTime (Ha.met u) t)

theorem test_eq (u w : U) :
    dual (-1) (Ha.met u) u w = lag u (meter u w) := by
  ext a t
  rw [dual, lag, meter, ← dotProduct_smul, light, stress, stress, smul_smul, ← mul_assoc 2 (-1),
    show (2 : ℝ) * -1 = -2 by norm_num, mul_zero, Real.exp_zero, mul_one, mul_comm 2]

/-! ## Infinite interval with exponential tails -/

structure Lagoon (f : Sky → ℝ → ℝ) (S : Set Sky) (C : ℝ) : Prop where
  continuous : ∀ a ∈ S, ∀ t, a.t ≤ t → ContinuousAt f.uncurry (a, t)
  bound : ∀ a ∈ S, ∀ t, a.t ≤ t → ‖f a t‖ ≤ C * Real.exp (-t)
  top : ∃ T, ∀ a ∈ S, a.t ≤ T

namespace Lagoon

variable {f : Sky → ℝ → ℝ} {S : Set Sky} {C : ℝ} (h : Lagoon f S C)
include h

private theorem int (ha : a ∈ S) : IntegrableOn (f a) (Ici a.t) := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  have hc : ContinuousOn (f a) (Ioi a.t) :=
    fun _ ht => ((h.continuous _ ha _ (le_of_lt ht)).comp_of_eq
      ((continuousAt_const (y := a)).prodMk continuousAt_id) rfl).continuousWithinAt
  exact ((integrableOn_exp_neg_Ioi a.t).const_mul C).mono'
    (hc.aestronglyMeasurable measurableSet_Ioi)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun _ ht => h.bound _ ha _ (le_of_lt ht))

private theorem tail (ha : a ∈ S) {T} (ht : a.t ≤ T) :
    |(∫ t in Icc a.t T, f a t) - ∫ t in Ici a.t, f a t| ≤ C * Real.exp (-T) := by
  have ha' := (h.int ha).mono_set Ioi_subset_Ici_self
  rw [integral_Icc_eq_integral_Ioc, integral_Ici_eq_integral_Ioi,
    ← intervalIntegral.integral_of_le ht,
    ← intervalIntegral.integral_interval_add_Ioi ha' (ha'.mono_set (Ioi_subset_Ioi ht)),
    sub_add_cancel_left, abs_neg, ← Real.norm_eq_abs,
    ← integral_exp_neg_Ioi T, ← integral_const_mul]
  exact norm_integral_le_of_norm_le ((integrableOn_exp_neg_Ioi T).const_mul C)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun _ ht' =>
      h.bound _ ha _ (ht.trans (le_of_lt ht')))

private theorem limit : ContinuousOn (fun a => ∫ t in Ici a.t, f a t) S := by
  obtain ⟨t, ht⟩ := h.top
  apply TendstoUniformlyOn.continuousOn
    (p := (atTop : Filter ℝ)) (F := fun T a => ∫ t in Icc a.t T, f a t)
  · refine Metric.tendstoUniformlyOn_iff.mpr (fun ε hε => ?_)
    have decay : Tendsto (fun T => C * Real.exp (-T)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C)
    filter_upwards [decay.eventually (gt_mem_nhds hε), eventually_ge_atTop t]
      with T hε hT
    intro a ha
    rw [dist_comm, Real.dist_eq]
    exact (h.tail ha ((ht _ ha).trans hT)).trans_lt hε
  · apply Eventually.frequently
    filter_upwards [eventually_ge_atTop t] with T hT using
      segment Sky.continuous_t.continuousOn continuousOn_const
        (fun _ ha => (ht _ ha).trans hT) (fun _ ha _ hu => h.continuous _ ha _ hu.1)

end Lagoon

/-! ## Readings -/

theorem gate_band : (0.12675 : ℝ) ∈ Icc 0.126 0.14 := by norm_num

theorem Transit.passage (h : Transit (Ha.met u) a) (ht : gate u a ≤ t) :
    a.ThroughTo (Ha.met u) tube t :=
  h.through ((h.entry_mem gate_band).1.trans ht)

theorem Transit.early (h : Transit (Ha.met u) a) : gate u a ≤ a.t :=
  (h.entry_mem gate_band).2.le

theorem phase_integrable (h : Transit (Ha.met u) a) (hv : Continuous v.uncurry) :
    IntegrableOn (primal (Ha.met u) u v a) (Icc (gate u a) a.t) :=
  ContinuousOn.integrableOn_Icc fun _ ht =>
    ((phase_continuous (h.passage ht.1).livesTo hv).comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

variable [SiteCore] [ChangeAPI] [HeaderWorld]

namespace Matched
open scoped Ultra.UPar

variable {φ : Farm} {b : Shell} (h : Matched φ b u)
include h

theorem freq_one : Damping.Freq 1 (Ha.met u) core := by
  have hs : (2 : ℝ) ≤ φ.θ.S := by exact_mod_cast (show 2 ≤ φ.θ.S by upar at h.farm.turf.tower)
  exact h.freq'.mono ((div_le_one (by positivity)).mpr ((by norm_num : (1.01 : ℝ) ≤ 2).trans hs))

theorem shift {x} (hx : sp x ∈ core) :
    u.uncurry (x + tx b.P 0) = u.uncurry x := by
  obtain ⟨_, hh⟩ := h.header
  have hx' : sp (x + tx b.P 0) ∈ core := by simpa [sp_add]
  have he y (hy : sp y ∈ core) : u.uncurry y = encode (Cyl.geP b.g y) := by
    rw [← (h.germ _ hy).self_of_nhds]
    exact (encode_decode (at_field (h.narrow.reg _ hy)).1).symm
  rw [he _ hx', he _ hx]
  exact congrArg encode (hh.echo.back .f _)

theorem meter_control (hw : Continuous w.uncurry) (hp : Function.Periodic w b.P) :
    Controlled b.P (meter u w) where
  continuous a hx hn := (hw.comp continuous_fst).continuousAt.dotProduct
    (light_continuous (h.narrow.reg _ hx) hn)
  periodic a hx := by
    have hp' : light u (a.shift b.P) = light u a := by
      simp only [light, stress, Sky.src, Sky.nullVec, Sky.cov, Sky.shift, Ha.met, h.shift hx]
    rw [meter, meter, hp']
    simp [Sky.shift, Ground.uncurry, sp_add, hp _]
  dilate a r hr := by
    rw [meter, meter, light_dilate _ _ hr, dotProduct_smul]; rfl

variable [HeaderFace] [BeamAPI] [Geometry.Sheet.BasinAPI]

theorem y_continuous' (ha : Reaches φ b a) (hv : Continuous v.uncurry) :
    ContinuousAt (y u v) a := by
  have g : ContinuousOn (gate u) {a | Reaches φ b a} :=
    fun _ he => (h.entry_continuous' he _ gate_band).continuousWithinAt
  exact (segment (f := primal (Ha.met u) u v) g Sky.continuous_t.continuousOn
    (fun _ he => (h.transit' he).early) (fun _ he _ ht =>
      phase_continuous ((h.transit' he).passage ht.1).livesTo hv)).continuousAt (h.around' ha)

theorem through (ha : Reaches φ b a) (ht : a.t ≤ t) :
    a.ThroughTo (Ha.met u) tube t :=
  let g := h.transit' ha
  g.passage (g.early.trans ht)

theorem lag_bound {f : Sky → ℝ} (hf : Controlled b.P f) (ha : Reaches φ b a) :
    ∃ C : ℝ, ∀ᶠ e in 𝓝 a, ∀ t, e.t ≤ t →
      ‖lag u f e t‖ ≤ C * Real.exp (-t) := by
  obtain ⟨C, -, hc⟩ := hf.travel h.pos a h.freq_one
  refine ⟨C, ?_⟩
  filter_upwards [hc, h.around' ha] with e hc he
  intro t ht
  rw [lag, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact hc t ht (h.through he ht)

private theorem lagoon (ha : Reaches φ b a) (hw : Continuous w.uncurry)
    (hp : Function.Periodic w b.P) :
    ∃ S ∈ 𝓝 a, ∃ C, Lagoon (dual (-1) (Ha.met u) u w) S C := by
  rw [test_eq]
  have m := h.meter_control hw hp
  obtain ⟨C, hC⟩ := h.lag_bound m ha
  refine ⟨_, ((Sky.continuous_t.continuousAt.eventually (gt_mem_nhds (lt_add_one a.t))).and
      (h.around' ha)).and hC, C, ?_, fun _ he => he.2, a.t + 1, fun _ he => he.1.1.le⟩
  intro e he t ht
  have hb := h.through he.1.2 ht
  exact ((continuousAt_const (y := (-2 : ℝ))).mul (continuousAt_snd.sub
    (Sky.continuous_t.comp continuous_fst).continuousAt)).rexp.smul
    ((m.continuous _ hb.finish hb.livesTo.finish.2).comp_of_eq hb.livesTo.continuousAt rfl)

end Matched

end Ex

/-!
# III. Endpoint gauge identity for lacing

Pair the `ThreadEq` relation with the null stress at a sky element.
This exchanges phase-integrand and dual-test-integrand, up to a
nonzero constant (depending on event time), and an exact derivative.
In particular along the ray this leaves just an endpoint gauge term.
This file gives versions truncated or with infinite exit time.

Clocks:
* phase integrates from entry up to event, in orientation c;
* dual test from event to exit, opposite orientation.
The ray reversal in both identities is exact.
-/

namespace Thread

open MeasureTheory SmoothBranching.Cyl Stabilization.Branching.Cyl Stabilization.Branching.Ha Stabilization Stabilization.Reflection Ex

variable {u v y z : U} {g g' : Met} {a : Ground (V 4)} {c : Ch}
    {e : Sky} {s t : ℝ}

/-! ## Algebra -/

-- Time reversal algebra as in DeckStat.Ri.Spatial.Pigment.

private theorem pull_inv (m : Mat 4 4) :
    (pull m revM)⁻¹ = pull m⁻¹ revM := by
  rw [inv_pull, inv_revM, pull, transpose_revM]

theorem wave (m : Mat 4 4) (p : V 3) :
    wav (pull m revM) p = -(revM *ᵥ wav m (-p)) := by
  have e : revM *ᵥ Pi.single 0 1 = -Pi.single 0 1 := by
    ext i
    induction i using Fin.cases <;> simp [revM, eta_mulVec_apply]
  have h : ham (pull m revM) p = ham m (-p) := by
    have d : revM *ᵥ tx 0 p = -(tx 0 (-p)) := by simp [mulVec_revM, ← tx_neg]
    simp [ham, minSpeed, pull_inv, bil_pull, d, e, bil_neg_left, bil_neg_right]
  simp [wav, mulVec_revM, h, ← tx_neg]

private theorem src_turn (he : g e.1 = revMet g' e.1) (w : Ten ℝ) :
    e.src g ⬝ᵥ (pullMat revM *ᵥ w) = (turn e).src g' ⬝ᵥ w := by
  have hv : revM *ᵥ e.nullVec g = -((turn e).nullVec g') := by
    unfold Sky.nullVec Sky.cov
    rw [he, revMet, pull_inv, wave, pull, transpose_revM, Matrix.mulVec_neg, neg_neg]
    simp only [Matrix.mulVec_neg, neg_neg, ← Matrix.mulVec_mulVec,
      show ∀ v, revM *ᵥ (revM *ᵥ v) = v from
        fun v => by rw [Matrix.mulVec_mulVec, mul_revM_sq, Matrix.one_mulVec]]
    rfl
  have hv0 : e.nullVec g 0 = (turn e).nullVec g' 0 := by
    simpa [mulVec_revM] using congrFun hv 0
  rw [Sky.src_dot, Sky.src_dot, mat_pullMat, ← pull, bil_pull, hv0, hv, bil_neg_neg]

-- The Lie derivative in the thread uses the seam, not the reference
-- shrinking-chamber factor in Beat. The null contraction is conformal.

private theorem lie_src (c : Ch) (X : V 4 → V 4)
    (hu : Ha.met u =ᶠ[𝓝 e.1] g) (hg : Bichar.Regular g e.1) (hp : e.2 ≠ 0) :
    e.src g ⬝ᵥ EAlg.lie (WJ.j1 (gland c u) e.1) (WJ.j1 X e.1) =
      Real.exp (seam c e.1) * (e.src g ⬝ᵥ Beat.gauge g X e.1) := by
  let F := fun x => Real.exp (seam c x)
  have df : DifferentiableAt ℝ F e.1 := ((seam_cd c).differentiableAt one_ne_zero).exp
  have dg := hg.cd.differentiableAt (by decide)
  have he : mat ∘ gland c u =ᶠ[𝓝 e.1] F • g := by
    filter_upwards [hu] with x hx
    rw [Function.comp_apply, mat_gland, Pi.smul_apply', ← hx]
    rfl
  have d : DifferentiableAt ℝ (mat ∘ gland c u) e.1 :=
    (df.smul dg).congr_of_eventuallyEq he
  have du : DifferentiableAt ℝ (gland c u) e.1 := by
    simpa only [Function.comp_def, ten_mat] using ten.differentiableAt.comp _ d
  have dm (v) : mat (fderiv ℝ (gland c u) e.1 v) =
      F e.1 • fderiv ℝ g e.1 v + fderiv ℝ F e.1 v • g e.1 := by
    have h := he.fderiv_eq (𝕜 := ℝ)
    rw [(mat.hasFDerivAt.comp _ du.hasFDerivAt).fderiv, fderiv_smul df dg] at h
    exact DFunLike.congr_fun h v
  have hm : mat (gland c u e.1) = F e.1 • g e.1 := he.eq_of_nhds
  have hv := tang_null hg.sliced hp
  rw [Beat.src_eq hg.sliced hp, Beat.src_eq hg.sliced hp, hamVar, hamVar,
    Beat.bil_gauge hg X hv, Beat.bil_lie, dm, hm, add_bil,
    smul_bil, smul_bil, smul_bil, hv]
  dsimp only [F]
  ring

def factor (c : Ch) (s : ℝ) : ℝ :=
  -(2 * Real.exp (2 * (c.sgn * s)))⁻¹

theorem factor_ne (c s) : factor c s ≠ 0 :=
  neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero two_ne_zero (Real.exp_ne_zero _)))

private theorem gauge (s : ℝ)
    (hu : Ha.met u =ᶠ[𝓝 e.1] g) (hg : Bichar.Regular g e.1) (hp : e.2 ≠ 0)
    (he : g e.1 = revMet g' e.1) (hr : rad (sp e.1) ≤ radius)
    (ha : DifferentiableAt ℝ a.uncurry e.1) (h : ThreadEq c u v y z a) :
    Beat.along g (Beat.qdot g a.uncurry) e =
      factor c s * (z.uncurry (turn e).1 ⬝ᵥ
        stress g' v.uncurry (c.sgn * (-e.t - -s)) (turn e)) -
      Sky.rhs g (Sky.variation u.uncurry y.uncurry) e := by
  let F := Real.exp (seam c e.1)
  have dy : dGland c u y e.1 = F • Sky.variation u.uncurry y.uncurry e.1 :=
    Mantle.dGland_eq ..
  have heq := congrArg (fun w => e.src g ⬝ᵥ w) (h _ hr)
  rw [dy, dotProduct_add, dotProduct_smul, smul_eq_mul, lie_src c _ hu hg hp, src_turn he,
    ← Matrix.transpose_nonsing_inv, ← mv_dot, dotProduct_comm (_ *ᵥ _)] at heq
  have k : factor c s * (2 * Real.exp (2 * (c.sgn * (-e.t - -s)))) = -F⁻¹ := by
    dsimp only [factor, F]
    have : 2 * (c.sgn * (-e.t - -s)) = 2 * (c.sgn * s) - seam c e.1 := by
      simp only [seam, scaleLog, Sky.t]; ring
    rw [this, Real.exp_sub]
    field_simp
  rw [Beat.along_qdot hg hp ha, stress, dotProduct_smul, smul_eq_mul, ← mul_assoc, k]
  change _ = -F⁻¹ * (z.uncurry (revT e.1) ⬝ᵥ
    ((Reduced.normE (v.uncurry (revT e.1)))⁻¹ *ᵥ (turn e).src g')) -
    -(e.src g ⬝ᵥ Sky.variation u.uncurry y.uncurry e.1)
  rw [← heq]
  rw [show Real.exp (seam c e.1) = F from rfl]
  have : F ≠ 0 := Real.exp_ne_zero _
  field_simp
  ring

/-! ## Integration -/

def along (g : Met) (a : Ground (V 4)) (e : Sky) (t : ℝ) : ℝ :=
  Beat.qdot g a.uncurry (e.atTime g t)

/-- The entry term vanishes, at finite or infinite time. -/
def Entry (q : ℝ → ℝ) (I : Set ℝ) (s : ℝ) : Prop :=
  (I = Iic s ∧ Tendsto q atBot (𝓝 0)) ∨ ∃ t ≤ s, I = Icc t s ∧ q t = 0

private theorem Entry.integral {q f : ℝ → ℝ} {I : Set ℝ} (h : Entry q I s)
    (hd : ∀ t ∈ I, HasDerivAt q (f t) t) (hf : IntegrableOn f I) :
    ∫ t in I, f t = q s := by
  rcases h with ⟨rfl, hh⟩ | ⟨t, ht, rfl, hh⟩
  · rw [integral_Iic_of_hasDerivAt_of_tendsto' hd hf hh, sub_zero]
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht]
    have hi : IntervalIntegrable f volume t s :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr (hf.mono_set Ioc_subset_Icc_self)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (by rwa [uIcc_of_le ht]) hi, hh,
      sub_zero]

variable {I J : Set ℝ}
private theorem Entry.pair {q f l : ℝ → ℝ} {k : ℝ}
    (h : Entry q I s) (hij : Neg.neg ⁻¹' J = I)
    (hd : ∀ t ∈ I, HasDerivAt q (k * l (-t) - f t) t)
    (hf : IntegrableOn f I) (hl : IntegrableOn l J) :
    (∫ t in I, f t) + q s = k * ∫ t in J, l t := by
  subst I
  have m : MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume := Measure.measurePreserving_neg _
  have b : MeasurableEmbedding (Neg.neg : ℝ → ℝ) := (Homeomorph.neg ℝ).measurableEmbedding
  have l' : IntegrableOn (fun t => l (-t)) (Neg.neg ⁻¹' J) :=
    (m.integrableOn_comp_preimage b).2 hl
  rw [← h.integral hd ((l'.const_mul k).sub hf), integral_sub (l'.const_mul k) hf,
      integral_const_mul, m.setIntegral_preimage_emb b, add_sub_cancel]

variable {d : ℕ}

private theorem dual_sum (σ : ℝ) (g : Met) (v : U) (e : Sky) (alpha : V d) (w : Fin d → U)
    (t : ℝ) :
    dual σ g v (∑ i, alpha i • w i) e t = ∑ i, alpha i * dual σ g v (w i) e t := by
  simp [dual, Ground.uncurry, Finset.sum_apply, sum_dotProduct, smul_dotProduct]

theorem endpoints [ChangeAPI] (hrev : Reversal core g g') (hu : ∀ x ∈ tube, Ha.met u =ᶠ[𝓝 x] g)
    (hij : Neg.neg ⁻¹' J = I)
    (hc : ∀ t ∈ I, e.ThroughTo g tube t ∧ rad (sp (e.atTime g t).1) ≤ radius)
    (ha : ContDiff ℝ 2 a.uncurry)
    (he : Entry (along g a e) I e.t)
    {alpha : V d} {w : Fin d → U} (h : ThreadEq c u v y (∑ i, alpha i • w i) a)
    (hf : IntegrableOn (primal g u y e) I)
    (hl : ∀ i, IntegrableOn (dual c.sgn g' v (w i) (turn e)) J) :
    (∫ t in I, primal g u y e t) + Beat.qdot g a.uncurry e =
      factor c e.t * (∑ i, alpha i * ∫ t in J, dual c.sgn g' v (w i) (turn e) t) := by
  let l := fun t => ∑ i, alpha i * dual c.sgn g' v (w i) (turn e) t
  have il : IntegrableOn l J := integrable_finsetSum _ fun i _ => (hl i).const_mul _
  have eq := he.pair (k := factor c e.t) hij ?_ hf il
  · rw [along, Sky.atTime_self] at eq
    rw [eq]
    unfold l
    rw [integral_finsetSum _ (fun i _ => (hl i).const_mul _)]
    simp_rw [integral_const_mul]
  · intro t ht
    obtain ⟨ht, hr⟩ := hc t ht
    obtain ⟨hg, hp⟩ := ht.livesTo.finish
    have ds : DifferentiableAt ℝ a.uncurry (e.atTime g t).1 :=
      ha.differentiable (by decide) _
    have hx := (hrev.germ _ ht.finish).eq_of_nhds
    have eq := gauge e.t (hu _ ht.finish) hg hp hx hr ds h
    rw [Sky.t_atTime] at eq
    dsimp only [l]
    rw [← dual_sum, dual, turn_t, (hrev.through ht).2, primal, ← eq]
    exact (Beat.diff_qdot hg hp ds).hasFDerivAt.comp_hasDerivAt _ ht.livesTo.deriv

/-! ## Summing endpoints -/

def chord (p : Chord) : Chord := ⟨revT p.x, fun i => -(p.p i)⟩

theorem chord_chord (p : Chord) : chord (chord p) = p := by simp [chord]

variable {p : Chord} {S : Stencil}

theorem valid (hp : p.Valid S g) (he : g' (revT p.x) = pull (g p.x) revM) :
    (chord p).Valid S g' := by
  have hm : (-revM).det ≠ 0 := by
    rw [Matrix.det_neg]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) det_revM_ne
  have he' : g' (chord p).x = pull (g p.x) (-revM) := by
    simpa [chord, pull] using he
  have hv : (chord p).ξ g' = fun i => (-revM)ᵀ *ᵥ p.ξ g i := by
    funext i
    simp only [Chord.ξ, chord, he, wave, neg_neg, Matrix.transpose_neg, transpose_revM,
      Matrix.mulVec_smul, Matrix.neg_mulVec]
  rw [Chord.Valid, hv, he']
  exact Stencil.IsValid.pull hp hm

private theorem balance (hp : p.Valid S g) (a : Ground (V 4)) :
    p.sum (Beat.qdot g a.uncurry) = 0 := by
  have he : (∑ i, p.ξ g i) ⬝ᵥ a.uncurry p.x = 0 := by
    rw [Stencil.IsValid.balance hp, zero_dotProduct]
  simpa only [sum_dotProduct, Chord.ξ, smul_dotProduct] using! he

theorem sum (hp : p.Valid S g) (F : Sky → ℝ) (G : Fin d → Sky → ℝ)
    (k : ℝ) (alpha : V d)
    (h : ∀ i, F (p.sky i) + Beat.qdot g a.uncurry (p.sky i) =
      k * (∑ j, alpha j * G j (turn (p.sky i)))) :
    p.sum F = k * (∑ j, alpha j * (chord p).sum (G j)) := by
  rw [← add_zero (p.sum F), ← balance hp a]
  simp only [Chord.sum, ← Finset.sum_add_distrib, ← mul_add, h, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [show turn (p.sky i) = (chord p).sky i from rfl]
  ring

theorem tests {W E : Set (V d × V d)} (h : Tests W)
    {A B : Mat d d} (ha : A.det ≠ 0) (hb : B.det ≠ 0)
    (hR : ∀ y z, (y, z) ∈ W → ∃ y' z' k l, (y', z') ∈ E ∧ l ≠ (0 : ℝ) ∧
      y = (k : ℝ) • (A *ᵥ z') ∧ y' = l • (B *ᵥ z)) :
    Tests E := by
  intro F hF
  let G := ((F.comp B.mulVecLin).flip).comp (A⁻¹).mulVecLin
  have g y z : G y z = F (B *ᵥ z) (A⁻¹ *ᵥ y) := rfl
  have zero : G = 0 := h G fun y z hmem => by
    obtain ⟨_, z', k, l, he, hl, rfl, rfl⟩ := hR y z hmem
    have h0 := hF _ _ he
    rw [map_smul, LinearMap.smul_apply, smul_eq_zero] at h0
    rw [g, Matrix.mulVec_smul, Matrix.mulVec_mulVec, mat_inv_mul ha,
      Matrix.one_mulVec, map_smul, h0.resolve_left hl, smul_zero]
  refine LinearMap.ext fun y => LinearMap.ext fun z => ?_
  have hh := g (A *ᵥ z) (B⁻¹ *ᵥ y)
  simp only [zero, Matrix.mulVec_mulVec, mat_inv_mul ha, mat_mul_inv hb,
    Matrix.one_mulVec] at hh
  exact hh.symm

end Thread

/-!
# IV. Transporting illumination

Given one shrinking-orientation test, use the quartet gauge identities:

* On the infinite side the gauge endpoint vanishes by exponential
  decay (expanding reading estimate, applied to the weighted gauge).
* On the finite side we apply the identity up to the edge of the
  active region. Our expanding phase reading starts further out, but
  has integrand supported only from that edge. Conversely the shrinking
  dual reading uses any allowed termination; it is already dark from
  there out to that edge.

What remains at the event cancels by quartet balance. Thus the readings
indeed exchange with their duals up to nonzero factors and known
invertible changes of basis.
-/

open MeasureTheory SmoothBranching.Cyl Stabilization.Branching.Cyl Stabilization.Branching.Cal Thread Stabilization Stabilization.Reflection
open Ex (Reaches Matched Transit turn core tube primal dual)

variable {φ : Farm} {b : Shell} {T : ℝ} {e : Sky} {u v : U}

private theorem reach (h : Exits φ b.rev T e) : Reaches φ b (turn e) := by
  constructor
  · simpa [Ex.turn] using h.small
  · simpa [Ex.turn] using h.sight

private abbrev G (b : Shell) := b.rev.i

private theorem core_small {x} (hx : x ∈ core) : rad x < 0.133 :=
  ((le_radF_iff (by norm_num) (by norm_num)).mp hx).trans_lt (by norm_num [rflip])

private theorem near (hw : EqOn (Ha.met u) (G b) (sp ⁻¹' Ha.ki)) :
    ∀ x ∈ tube, Ha.met u =ᶠ[𝓝 x] G b :=
  fun _ hx => ((continuous_rad.comp continuous_sp).continuousAt.eventually
    (gt_mem_nhds (core_small hx))).mono fun _ hy => hw hy.le

private theorem segment (h : Exits φ b.rev T e) (t) (ht : t ≤ T) :
    e.ThroughTo (G b) tube t ∧ rad (sp (e.atTime (G b) t).1) < radius := by
  have hh : e.ThroughTo (G b) {x | rad (sp x) < 0.12} t := h.thru t ht
  exact ⟨hh.mono fun _ hx => (le_radF_iff (by norm_num) (by norm_num)).mpr
    ((le_of_lt hx).trans (by norm_num [rflip])),
    lt_trans hh.finish (by norm_num [radius, rflip])⟩

/-! ## Decay of the gauge term -/

variable {a : Ground (V 4)}

private def weight (b : Shell) (a : Ground (V 4)) (s : Sky) :=
  Real.exp (2 * s.t) * Beat.qdot (G b) a.uncurry (turn s)

variable [SiteCore] [HeaderWorld] [ChangeAPI]

private theorem control (m : Matched φ b v)
    (ha : ContDiff ℝ 2 a.uncurry) (ht : ∀ t, a (t + b.P) = Pole.sun b.P • a t) :
    Ex.Controlled b.P (weight b a) where
  continuous s hs hn := by
    have hr := m.narrow.target (turn s).1 (by simpa [Ex.turn])
    exact ((continuousAt_const (y := (2 : ℝ))).mul Sky.continuous_t.continuousAt).rexp.mul
      ((Beat.cd_qdot hr.cd hr.sliced (neg_ne_zero.mpr hn) ha.contDiffAt).continuousAt.comp_of_eq
        Ex.continuous_turn.continuousAt rfl)
  periodic s _ := by
    obtain ⟨_, hh⟩ := m.header
    have hp : Bichar.shift b.P (G b) = G b := funext (hh.rev.echo.back .i)
    have hd (s : Sky) : Pole.sun b.P * Beat.qdot (G b) a.uncurry s =
        Beat.qdot (G b) a.uncurry (s.shift b.P) := by
      rw [Beat.qdot, Beat.qdot, Sky.cov_shift, hp]
      simp [Sky.shift, Ground.uncurry, sp_add, ht, dotProduct_smul]
    have sh : (turn (s.shift b.P)).shift b.P = turn s := by
      simp [Ex.turn, Sky.shift, revT_add, add_assoc, ← tx_add]
    rw [weight, weight, Sky.t_shift, mul_add, Real.exp_add, mul_assoc,
      show Real.exp (2 * b.P) = Pole.sun b.P from rfl, hd, sh]
  dilate s r hr := by
    have sh : turn (s.dilate r) = (turn s).dilate r := by simp [Ex.turn, Sky.dilate]
    rw [weight, weight, sh, Beat.qdot, Beat.qdot, Sky.cov_dilate hr.le, smul_dotProduct,
      smul_eq_mul, smul_eq_mul, mul_left_comm]
    rfl

private theorem decay (m : Matched φ b v)
    (hx : Exits φ b.rev T e)
    (ha : ContDiff ℝ 2 a.uncurry) (ht : ∀ t, a (t + b.P) = Pole.sun b.P • a t) :
    Tendsto (along (G b) a e) atBot (𝓝 0) := by
  obtain ⟨C, -, hc⟩ := (control m ha ht).travel m.pos (turn e) m.freq_one
  let d := Real.exp (2 * -e.t)
  have hl : Tendsto (fun t => C * Real.exp t / d) atBot (𝓝 0) := by
    simpa using ((Real.tendsto_exp_atBot.const_mul C).div_const d)
  refine squeeze_zero_norm' ?_ hl
  filter_upwards [eventually_le_atBot e.t] with t h
  obtain ⟨hk, he⟩ := m.narrow.rev.through (segment hx t (h.trans hx.future.le)).1
  have hb := hc.self_of_nhds (-t) (neg_le_neg h) hk
  rw [weight, Sky.t_atTime, he, Ex.turn_turn, Ex.turn_t, neg_neg, norm_mul,
      Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add,
      show -2 * (-t - -e.t) + 2 * -t = 2 * -e.t by ring] at hb
  rwa [le_div_iff₀ (Real.exp_pos _), mul_comm _ d]

/-! ## Finite cutoffs -/

section
omit [SiteCore] [HeaderWorld] [ChangeAPI]

-- Edge time in expanding orientation; beyond the shrinking cutoff T.

private def edge (v : U) (e : Sky) := Ex.entry (Ha.met v) (turn e) 0.130

private theorem band : (0.130 : ℝ) ∈ Icc 0.126 0.14 := by norm_num

private theorem edge_gate (r : Transit (Ha.met v) (turn e)) :
    Ex.gate v (turn e) ≤ edge v e :=
  (r.le (r.entry_mem Ex.gate_band).1 band).mp ((r.hits Ex.gate_band).le.trans (by norm_num))

private theorem off {t} {F : Type} [Zero F] {f : Ground F} (hf : Inside f)
    (r : Transit (Ha.met v) (turn e)) (ht : t ∈ Icc (Ex.gate v (turn e)) (edge v e)) :
    f.uncurry ((turn e).atTime (Ha.met v) t).1 = 0 :=
  hf _ (Ha.ki_cube (core_small (r.passage ht.1).finish).le)
    ((radF_le_iff (by norm_num) (by norm_num)).mp
      ((r.le ((r.entry_mem Ex.gate_band).1.trans ht.1) band).mpr ht.2))

private abbrev window (v : U) (e : Sky) := Icc (edge v e) (turn e).t
private abbrev stretch (v : U) (e : Sky) := Icc e.t (- edge v e)

private theorem path (r : Transit (Ha.met v) (turn e)) :
    ∀ t ∈ window v e, (turn e).ThroughTo (Ha.met v) tube t ∧
      rad (sp ((turn e).atTime (Ha.met v) t).1) ≤ radius :=
  fun _ ht => ⟨r.passage ((edge_gate r).trans ht.1),
    (le_radF_iff (by norm_num) (by norm_num)).mp (not_lt.mp
      ((r.lt ((r.entry_mem band).1.trans ht.1) band).not.mpr ht.1.not_gt))⟩

private theorem phase_east {y : U} (r : Transit (Ha.met v) (turn e)) (hy : Inside y)
    (hc : Continuous y.uncurry) :
    IntegrableOn (primal (Ha.met v) v y (turn e)) (window v e) ∧
    Ex.y v y (turn e) = ∫ t in window v e, primal (Ha.met v) v y (turn e) t := by
  have sub := Icc_subset_Icc (edge_gate r) (le_refl (turn e).t)
  refine ⟨(Ex.phase_integrable r hc).mono_set sub, ?_⟩
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc sub fun t ht => ?_
  have hz := off hy r (t := t) ⟨ht.1.1, le_of_not_ge (fun h => ht.2 ⟨h, ht.1.2⟩)⟩
  simp [Sky.rhs, Sky.variation_apply, hz]

end

variable [HeaderFace] [BeamAPI] [Geometry.Sheet.BasinAPI]

private theorem time (m : Matched φ b v) (hx : Exits φ b.rev T e) :
    T ≤ -edge v e := by
  by_contra! hl
  obtain ⟨h, hr⟩ := segment hx _ hl.le
  have r := m.transit' (reach hx)
  have he := (m.narrow.rev.through h).2
  rw [neg_neg] at he
  have ht : 0.130 < Ex.curve (Ha.met v) (turn e) (edge v e) := by
    rw [Ex.curve, he, Ex.R, Ex.turn, sp_revT]
    exact (lt_radF_iff (by norm_num) (by norm_num)).mpr hr
  exact ht.ne' (r.hits band)

private theorem test_west (m : Matched φ b v) (hx : Exits φ b.rev T e) {z : U}
    (hd : ∀ x, sp x ∈ Ha.ki → 0 < b.rev.sheet.gap x → z.uncurry x = 0)
    (hi : IntegrableOn (dual 1 (G b) u z e) (Icc e.t T)) :
    IntegrableOn (dual 1 (G b) u z e) (stretch v e) ∧
    (∫ t in stretch v e, dual 1 (G b) u z e t) =
      raytest 1 (G b) u.uncurry z.uncurry (Icc e.t T) e := by
  obtain ⟨_, hh⟩ := m.header
  have s := hh.rev.setting
  have van t (ht : t ∈ stretch v e \ Icc e.t T) : dual 1 (G b) u z e t = 0 := by
    have ht' : -t ∈ window v e := ⟨le_neg.mpr ht.1.2, neg_le_neg ht.1.1⟩
    have th := (m.narrow.through (path (m.transit' (reach hx)) _ ht').1).1
    rw [Ex.turn_turn, neg_neg] at th
    have hle : T ≤ t := le_of_not_ge fun h => ht.2 ⟨ht.1.1, h⟩
    rw [dual, hd _ (core_small th.finish).le (s.valid.pos_after s.facing
      (hx.thru T le_rfl).lives th.lives hle hx.exterior), zero_dotProduct]
  exact ⟨hi.of_forall_sdiff_eq_zero measurableSet_Icc van,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc
      (Icc_subset_Icc le_rfl (time m hx)) van⟩

/-! ## The two quartet identities -/

variable {d : ℕ} {S : Stencil} {p : Chord} {yW zW yE zE : Fin d → U}
  (m : Matched φ b v)
  (lace : Laced b.P u v yW zW yE zE)
  (h : Eligible φ b.rev u yW zW S p T)

include m h

omit [HeaderFace] [BeamAPI] [Geometry.Sheet.BasinAPI] in
private theorem eligible : Ex.Eligible φ b v S (chord p) where
  valid := by
    have hx := h.exits 0
    have hm : sp p.x ∈ core := (segment hx _ le_rfl).1.start
    apply valid h.valid
    simpa only [revMet, revT_revT] using
      (m.narrow.germ (revT p.x) (by simpa)).eq_of_nhds
  reaches i := reach (h.exits i)

include lace

private theorem west (hw : EqOn (Ha.met u) (G b) (sp ⁻¹' Ha.ki)) {A : Mat d d}
    (ha : ∀ i, Thread .i b.P u v (yW i) (∑ j, A i j • zE j)) :
    fromPast b.rev u yW p = factor .i (p.x 0) • (A *ᵥ Ex.Z v zE (chord p)) := by
  funext i
  obtain ⟨a, c, th, tw, -⟩ := ha i
  refine Thread.sum (a := a) h.valid _ (fun j => Ex.z v (zE j)) (factor .i (p.x 0)) (A i)
    (fun k => ?_)
  have hx := h.exits k
  exact endpoints (J := Ici (turn (p.sky k)).t) m.narrow.rev (near hw)
    (by ext; simp) (fun t ht =>
      let ⟨h, h'⟩ := segment hx t ((mem_Iic.mp ht).trans hx.future.le)
      ⟨h, h'.le⟩)
    c (.inl ⟨rfl, decay m hx c (tw rfl)⟩) th (h.phase k i).int
    (fun j =>
      let ⟨_, hS, _, g⟩ := m.lagoon (reach hx) (lace.zE_cd j).continuous (lace.zE_periodic j)
      g.int (mem_of_mem_nhds hS))

private theorem east {B : Mat d d}
    (dark : ∀ i x, sp x ∈ Ha.ki → 0 < b.rev.sheet.gap x → (zW i).uncurry x = 0)
    (hb : ∀ i, Thread .e b.P v u (yE i) (∑ j, B i j • zW j)) :
    Ex.Y v yE (chord p) = factor .e (-p.x 0) • (B *ᵥ toExit b.rev u zW p T) := by
  funext i
  obtain ⟨a, c, th, -, supp⟩ := hb i
  let f j := raytest 1 (G b) u.uncurry (zW j).uncurry (Icc (p.x 0) T)
  have hh := Thread.sum (a := a) (eligible m h).valid (Ex.y v (yE i)) f
    (factor .e (-p.x 0)) (B i) ?_
  · rw [chord_chord] at hh
    exact hh
  · intro k
    let e := p.sky k
    rw [show (chord p).sky k = turn e from rfl, Ex.turn_turn]
    have hx : Exits _ _ _ e := h.exits k
    have r := m.transit' (reach hx)
    obtain ⟨hi, he⟩ := phase_east r (lace.yE_inside i) (lace.yE_cd i).continuous
    have hs j := test_west m hx (dark j) (h.test k j).int
    have entry : Entry (along (Ha.met v) a (turn e)) (window v e) (turn e).t :=
      .inr ⟨edge v e, (r.entry_mem band).2.le, rfl, by
        rw [along, Beat.qdot, off (supp rfl) r ⟨edge_gate r, le_rfl⟩, dotProduct_zero]⟩
    have hh := endpoints (J := stretch v e) m.narrow (fun _ _ => .rfl)
      (by ext; simp [stretch, window])
      (path r) c entry th hi
      (fun j => by rw [Ex.turn_turn]; exact (hs j).1)
    rw [he, hh, Ex.turn_turn]
    exact congrArg _ (Finset.sum_congr rfl fun j _ => congrArg _ (hs j).2)

omit m lace h

public theorem Ex.makeAPI : Ex.API where
  around h := h.around'
  transit h := h.transit'
  entry_continuous h := h.entry_continuous'
  y_continuous h := h.y_continuous'
  z_continuous h ha hw hp := by
    obtain ⟨_, hS, _, k⟩ := h.lagoon ha hw hp
    exact k.limit.continuousAt hS
  z_tail h ha hw hp := by
    obtain ⟨_, hS, C, k⟩ := h.lagoon ha hw hp
    exact ⟨C, eventually_of_mem hS (fun _ he _ ht => k.tail he ht)⟩
  transfer m hw lace dark lit S := by
    obtain ⟨A, hA, ha⟩ := lace.west
    obtain ⟨B, hB, hb⟩ := lace.east
    apply tests (lit S) hA hB
    rintro _ _ ⟨p, T, h, he⟩
    cases he
    exact ⟨_, _, _, _, ⟨chord p, eligible m h, rfl⟩, factor_ne _ _,
      west m lace h hw ha, east m lace h dark hb⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stab.Pigment.Ex.makeAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pigment
