module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondExteriorPatch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondExteriorMount
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPull
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SecondPinnedChanges
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcPolyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTubeAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.SecondPinnedBase
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondLobbyAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondVenueAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.SecondFlightAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.Cost
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.ChartAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPullEq
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.GeoTensorSymBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Re-embedding the wedge WKB representation near the collar

Here we exploit agreement on a full collar, not just to high order
on the rim. The microlocal form in `Focus.Image` before the final
wedge correction is enough: we can update the slow component by
the negligible mismatch of corrected and uncorrected aligned
metrics. Then pulling back via the corrected chart gives exact
evaluation. We will only use this representation (not periodic)
on individual tubes at the collar. On the gaps the actual trace
itself is slowly varying (even at the limits of the cavity).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery

open scoped Accelerate FastAdditive

public section
noncomputable section

set_option autoImplicit false

open Set Filter
open scoped Topology

open Cyl ER Focus Aug Weaving

private lemma jpull {x : X 4} {y : VecF} {g h : TenF} {n : ℕ∞}
    (hy : CAt n y x) (hj : CAt n (jac y) x) (he : JEq (y x) n g h) :
    JEq x n (pullTen y g) (pullTen y h) := by
  have post : COn n (fun z : Mat 4 × Ten ℝ => pullSym z.1 z.2) univ := by
    intro z _
    simp_rw [pullSym_apply]
    exact (CAt.pull (CAt.unpack contDiffAt_snd) contDiffAt_fst).pack
  have eq (g) : pullTen y g = _ := funext (pullTen_eq y g)
  rw [eq g, eq h]
  exact ((JEq.refl hj).prodMk (he.pre hy)).post (post _ trivial)

/-- Pullback of oscillatory representation. -/
@[expose] def emboss (y : VecF) (g : Image) : Image where
  slow := pullTen y g.slow
  Φ := g.Φ ∘ y
  V z := pullSym (jac y z.1) (g.V (y z.1, z.2))

lemma emboss_wave (y g k δ) :
    (emboss y g).wave k δ = pullTen y (g.wave k δ) := by
  funext x
  simp only [Image.wave, emboss, Function.comp_apply, pullTen_eq, map_add, map_smul]

lemma emboss_eik {y g} {x} (hy : DifferentiableAt ℝ y x)
    (hd : (jac y x).det ≠ 0) (hg : DifferentiableAt ℝ (Image.Φ g) (y x)) :
    (emboss y g).eik x = g.eik (y x) := by
  simp only [Image.eik, emboss, pullTen_eq, pull_cov_grad hy hg]
  exact inv_bil_pull hd ..

lemma emboss_dark {y g} {x} (hy : ContinuousAt y x) (h : y x ∈ Image.dark g) :
    Dark (emboss y g).V x := by
  filter_upwards [hy (mem_interior_iff_mem_nhds.mp h)] with z hz θ
  exact (congrArg (pullSym (jac y z)) (hz θ)).trans (map_zero _)

/-- Data for threading the seed. -/
structure Spool {c : Source.Config} (j : Job c) where
  K : Scale
  d : Rack j
  v : j.Venue
  a : ℋ (Play c)
  p : ℋ (Play c)
  η : ℝ
  r : Rim
  f : ℋ TenF
  im : ℋ Image
  patch : Patch j v K a p η r f
  ord : j.order = 1
  ready : d.Ready r
  image : Resolves j K a im

namespace Spool
open scoped Dominance EO Source.Config

variable {c : Source.Config} {j : Job c} (S : Spool j)
local notation "k" => (S.K.val)
local notation "n" => (S.d.n)
local notation "tr" => (S.r.trace S.f)
local notation "gm" => (S.r.metric j.root.toCoreModel)
local notation "Y" => (S.r.y j)

/-- Corrected snap map to aligned coordinates. -/
@[expose] def snap : ℋ VecF := S.p.psi ∘ S.r.back

/-- The negligible mismatch goes into the slow component: now evaluation
is exact past the final wedge correction. -/
@[expose] def adjusted : ℋ Image := { S.im with slow := S.im.slow + (S.p.pull - S.a.pull) }

/-- Adjust and pull back. -/
@[expose] def shot : ℋ Image := emboss S.snap S.adjusted

/-- Point in collar with standard limit. -/
structure Seen (x : ℋ (X 4)) (z : X 4) : Prop where
  here : Ev (x ∈ S.r.collar)
  there : z ∈ S.r.collar
  cv : Cv x z

/-- Point in wedge. -/
structure Under (x : ℋ (X 4)) (z : X 4) : Prop extends S.Seen x z where
  domain : Ev (S.r.back x ∈ S.p.domain)

/-- Limit in pipe. -/
structure Flare (i : j.Id) (x : ℋ (X 4)) (z : X 4) : Prop extends S.Seen x z where
  face : z ∈ (S.d.rail i).image

lemma level [c.Ready] :
    1 ≤ n ∧ n+10 ≤ watch c ∧ watch c+1 ≤ mid c := by
  budget c [S.ready.early, S.ready.big]

local macro "sp_level" S:term:max : tactic => `(tactic|
  (obtain ⟨_, _, _⟩ := Spool.level $S; first | enat_omega | omega))

lemma atlas : S.r.Atlas j.root := S.ready.atlas

lemma eval : Ev (S.adjusted.wave k 0 = S.p.pull) := by
  evt [S.image.eval] with h
  funext y
  simp only [adjusted, Image.wave, ← h, Pi.add_apply, Pi.sub_apply]
  abel

lemma loops : Ev (Loops S.shot.V) := by
  evt [S.image.periodic] with h
  intro _ _
  exact congrArg (pullSym _) (h _ _)

lemma quarter {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℋ (X 4 → E)} {x : ℋ (X 4)} {m : ℕ} (h : S.K.g.Sym m f x 1 (j.drift k)) :
    Slow S.K (-0.25) m f x :=
  ⟨h.uc.ev_nat, fun w hw =>
    (drift_pds h w (by exact_mod_cast hw)).mono (by norm_num [gain, S.ord])⟩

variable {S} {x : ℋ (X 4)} {z : X 4} {i : j.Id}

namespace Seen

private lemma back_near {y} (hy : y ∈ S.r.collar) :
    ∀ᶠ y' in 𝓝 y, y' ∈ S.r.backSet := by
  have lo := lt_of_lt_of_le S.atlas.ample hy.1
  have hi : rad y < S.r.B := by
    unfold Rim.B
    linarith [hy.2, S.atlas.width]
  filter_upwards [continuous_rad.continuousAt (Ioo_mem_nhds lo hi)] with w hw
  exact ⟨hw.2.le, (by norm_num : (0.5:ℝ) ≤ 1).trans hw.1.le⟩

private lemma cancel {u : Play c} (hc : u.Charts 1) {y} (hy : y ∈ S.r.collar) :
    pullTen (u.psi ∘ S.r.back) u.pull =ᶠ[𝓝 y] pullTen S.r.back u.g := by
  filter_upwards [back_near hy] with w hw
  unfold Play.pull
  rw [← pullTen_comp (CAt.diff (hc.phi_reg _) le_rfl)
    ((CAt.diff (hc.psi_reg _) le_rfl).comp _ (S.atlas.back_d hw))]
  rw [show u.phi ∘ (u.psi ∘ S.r.back) = S.r.back from funext fun _ => hc.phi_psi _]

variable (h : S.Seen x z)
include h

lemma back : Ev (x ∈ S.r.backSet) := h.here.mono fun hx => S.atlas.collar_backSet hx
lemma near : Ev (S.r.back x ∈ S.r.near) := h.back.mono fun hx => S.atlas.maps_back hx
lemma core : Ev (S.r.back x ∈ S.r.core) := h.here.mono fun hx => S.atlas.collar_core hx

lemma chart : CvJet (watch c) S.r.back x S.r.back z :=
  CvJet.fixed ((S.atlas.reg_back _ (S.atlas.collar_backSet h.there)).lower le_top) h.cv

lemma back_g : Ev (pullTen S.r.back j.base.g =ᶠ[𝓝 x] gm) := by
  evt [h.here] with hy
  exact (back_near hy).mono fun _ hw => (S.atlas.g_new hw).symm

variable [c.Ready]

lemma snap_cv : CvJet (watch c) S.snap x Y z :=
  (S.patch.cv_psi h.chart.val).comp h.chart

lemma y_cv : CvJet (watch c) Y x Y z :=
  CvJet.fixed h.snap_cv.reg h.cv

lemma dif : Ev (DifferentiableAt ℝ S.snap x) := by
  evt [h.snap_cv.uc.ev_nat] with d
  exact CAt.diff d (by sp_level S)

lemma det : Ev ((jac S.snap x).det ≠ 0) := by
  evt [S.patch.companion.solves, h.back] with hc hx
  change (jac (_ ∘ _) _).det ≠ 0
  rw [jac_comp (CAt.diff (hc.charts.psi_reg _) (by sp_level S)) (S.atlas.back_d hx), Mat.det_mm]
  exact mul_ne_zero (hc.charts.psi_det (by sp_level S) _).ne' (S.atlas.det_back hx)

local notation "G" => (S.K.g)
local notation "δ" => (k ^ (-0.25 : ℝ))

lemma drift : (G).Drift (watch c) S.snap x 1 1 := h.snap_cv.sym.of_ordinary.drift

lemma drift0 : (G).Drift (watch c) Y x 1 1 := h.y_cv.sym.of_ordinary.drift

lemma diff : (G).Sym (watch c) (S.snap - Y) x 1 δ :=
  (S.quarter ((S.patch.companion.sym_psi _).comp
    h.chart.sym.of_ordinary.drift.fits_one)).sym

-- Pullback via `snap` vs. pullback via `Y`, on fields close to each other.

lemma shift {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {u : ℋ (X 4 → E)} {v : X 4 → E} (hv : CAt (n+1) v (Y z))
    (near : Slow S.K (-0.25) n (u - v) (S.snap x)) :
    (G).Sym n (u ∘ S.snap - v ∘ Y) x 1 δ := by
  have d := h.drift.lower (show (n : ℕ∞) ≤ _ by sp_level S)
  exact (near.sym.comp d.fits_one).along_trans
    ((h.diff.lower (by sp_level S)).along_sub
      (h.drift0.lower (by sp_level S)) d hv h.y_cv.val h.snap_cv.val)

lemma pull_reg : CAt (n+1) j.base.pull (Y z) := by
  apply cAt_pullTen ((S.patch.chart.phi_reg _).lower (by sp_level S))
  unfold Rim.y
  rw [Function.comp_apply, S.patch.chart.phi_psi]
  exact (S.atlas.toStationGood.inner _ (S.atlas.collar_core h.there).1).lower (by sp_level S)

lemma transfer {u : ℋ TenF}
    (close : Slow S.K (-0.25) n (u - j.base.pull) (S.snap x)) :
    Slow S.K (-0.25) n (pullTen S.snap u - gm) x := by
  have t : (G).Sym n (j.base.pull ∘ Y) x 1 1 :=
    (h.drift0.lower (by sp_level S)).along_cv
      (h.pull_reg.lower (by enat_omega)) h.y_cv.val
  refine (Slow.of_sym ((h.shift h.pull_reg close).along_pull_sub t
    h.drift h.drift0 h.diff.drift (by sp_level S) (by dominance only))).congr ?_
  evt [h.here, h.back_g] with hy hg
  exact .sub (by rfl) ((cancel (S.patch.chart.lower (by sp_level S)) hy).trans hg)

lemma cave (hd : Ev (S.r.back x ∉ S.p.domain)) :
    Slow S.K (-0.25) n (tr - gm) x := by
  have u := S.patch.cavity (by evt [hd, h.core] with a b; exact ⟨b, a⟩)
  have u' := (u.lower (show n ≤ _ from by sp_level S)).mono
    (show _ ≤ -0.25 by norm_num [reserve, S.ord])
  refine (Slow.of_sym (sym_sub_pull (S.atlas.back_drift h.back) u'.sym)).congr ?_
  evt [h.back_g] with hg
  exact .sub (by rfl) hg

end Seen

variable [c.Ready]

namespace Under

variable (h : S.Under x z)
include h

omit [c.Ready] in
lemma wedge : Ev (S.snap x ∈ j.D.wedge) := S.patch.psi_domain h.domain

lemma outer : j.Outer (S.snap x) := by
  refine ⟨?_, S.patch.away S.atlas h.near⟩
  evt [h.wedge, h.near, S.patch.punct S.atlas] with w m g
  exact ⟨w, g _ m⟩

lemma error (b : ℝ) :
    Slow S.K b n (S.p.pull - S.a.pull) (S.snap x) :=
  Slow.of_sym (S.patch.companion.pull_tiny h.wedge (by sp_level S) b)

lemma close : Slow S.K (-0.25) n (S.im.slow - j.base.pull) (S.snap x) :=
  S.quarter ((S.patch.slow S.image h.outer).lower (by sp_level S))

-- Good slow part of oscillatory representation after pullback.

lemma slow : Slow S.K (-0.25) n (S.shot.slow - gm) x := by
  refine h.transfer (((h.error _).add h.close).congr ?_)
  evt []
  exact .of_forall fun _ => by simp only [adjusted, Pi.add_apply, Pi.sub_apply]; abel

-- Evaluation captures actual solution through high jets.

lemma trace_jet : Ev (JEq x n tr (S.shot.wave k 0)) := by
  evt [h.here, h.back, S.patch.fits h.core h.domain, S.patch.companion.solves, S.eval]
    with hx hb fit hc he
  have J := jpull ((S.atlas.reg_back _ hb).lower le_top)
    ((S.atlas.reg_Jback _ hb).lower le_top) (fit.lower (show (n : ℕ∞) ≤ _ by sp_level S))
  rw [shot, emboss_wave, he]
  exact J.trans (JEq.of_eq J.right
    (Seen.cancel (hc.charts.lower (by sp_level S)) hx).symm)

lemma punct : Y z ∈ j.D.punct := by
  have pos := S.atlas.room _ (S.atlas.maps_back (S.atlas.collar_backSet h.there))
  exact S.patch.off_mark pos.ne'

lemma dark (off : Y z ∉ j.lines) : Ev (Dark S.shot.V x) := by
  suffices g : Ev (S.snap x ∈ S.im.dark) by
    evt [g, h.dif] with d e
    exact emboss_dark e.continuousAt d
  by_contra nd
  obtain ⟨-, e⟩ := S.image.support _ h.outer (Ev.not_iff.mpr nd)
  have v := S.patch.guard.toSound
  apply off
  apply v.tubes_zero S.patch.deck
  intro w hw
  apply Job.tubes_mono (min_le_left w (32 * j.w))
  exact v.tubes_closed S.patch.deck (min_le_right ..)
    ⟨mem_closure_of_tendsto h.snap_cv.val (e _ (lt_min hw (by linarith [v.pos]))), h.punct⟩

private lemma out : Ev (S.snap x ∈ S.v.exterior) := by
  obtain ⟨_, b⟩ := S.patch.central S.ord
  have v := b.toSound
  obtain ⟨d, hd, e⟩ := S.patch.separated S.atlas h.near
  evt [h.outer.1, e] with u e
  refine ⟨u, fun g => ?_⟩
  have core : S.snap x ∈ S.v.cores := interior_subset
    (v.boxes_cores S.patch.deck (by linarith [v.half_pos]) (subset_closure g))
  have neg := b.lobby.inside S.patch.deck.good (b.local_core core)
  exact (hd.trans_le (e _ neg.le)).ne (dist_self _).symm

end Under

/-- In the gaps, the trace itself is slow. -/
lemma Seen.dim (h : S.Seen x z) (off : Y z ∉ j.lines) :
    Slow S.K (-0.25) n (tr - gm) x := by
  by_cases hd : Ev (S.r.back x ∈ S.p.domain)
  · have u : S.Under x z := ⟨h, hd⟩
    apply u.slow.jeq
    evt [u.dark off, u.trace_jet, u.back] with d jx hx
    refine (JEq.sub (jx.trans (JEq.of_eq jx.right ?_))
      (JEq.refl ((S.atlas.g_reg _ hx.1).lower (by sp_level S)))).symm
    filter_upwards [d] with y dy
    simp only [Image.wave, dy, smul_zero, add_zero]
  · exact h.cave (Ev.not_iff.mpr hd)

namespace Flare

variable (h : S.Flare i x z)
include h

local notation "beam" => (j.beam i)

omit [c.Ready] in
lemma returns :
    Y z ∈ interior j.arena ∩ interior ((beam).tube j.G j.w) :=
  S.ready.pipes.returns i ⟨h.face, h.there⟩

lemma under : S.Under x z := by
  have here : Ev (S.snap x ∈ j.arena) := h.snap_cv.val (mem_interior_iff_mem_nhds.mp h.returns.1)
  refine ⟨h.toSeen, ?_⟩
  evt [here, S.patch.companion.fixed, S.patch.companion.solves] with hz f g
  apply g.charts.mem_domain.mpr
  rw [f.1]
  exact hz.1

lemma tube : Ev (S.snap x ∈ (beam).tube j.G j.w) :=
  h.snap_cv.val (mem_interior_iff_mem_nhds.mp h.returns.2)

lemma optic : j.Optic (S.snap x) := by
  apply S.patch.guard.optic_of_exterior S.patch.deck
  evt [h.under.out, h.tube] with e t
  exact ⟨e, Job.tube_tubes t⟩

lemma reg : CAt ⊤ (beam).phase (Y z) := by
  have v := S.patch.guard.toSound
  have tz := interior_subset h.returns.2
  have e := v.exterior_closed S.patch.deck
    ⟨mem_closure_of_tendsto h.snap_cv.val h.under.out, h.under.punct⟩
  exact (v.beam i).phase_reg (v.exterior_punct le_rfl
    (Veil.Beam.tube_mono (by linarith [v.pos]) tz) e)

-- Away from axis, so weights in `Image` don't cause losses.

lemma power (a : ℝ) : S.K.g.Dom (j.ρ (S.snap x) ^ a) 1 :=
  j.ρ_local S.patch.sound h.under.punct h.snap_cv.val a

lemma cost (m) : S.K.g.Dom (j.cost (S.snap x) m) 1 :=
  j.cost_local S.patch.sound h.under.punct h.snap_cv.val m

lemma original :
    Slow S.K (-0.25) n (S.im.Φ - (beam).phase) (S.snap x) ∧
    CvJet n S.im.Φ (S.snap x) (beam).phase (Y z) := by
  have u := S.image.phase _ h.optic i 0
  simp only [neg_zero, Job.echo_zero, show j.echo 0 = id from funext j.echo_zero,
    Function.comp_id] at u
  have t := ((u h.tube).lower (show (n:ℕ∞) ≤ _ from le_top)).cost (c' := 1) h.cost
  exact ⟨S.quarter t, cvjet_drift t (h.reg.lower le_top) h.snap_cv.val⟩

lemma phase : Slow S.K (-0.25) n (S.shot.Φ - (S.d.rail i).lab 0) x := by
  apply (Slow.of_sym (h.shift (h.reg.lower le_top) h.original.1)).congr
  evt [h.cv.ev (S.ready.pipes.phase i z ⟨h.face, h.there⟩).eventually_nhds] with hg
  exact .sub (by rfl) hg

lemma fast (z' : ℋ ℝ) : S.K.g.Sym n S.shot.V (x, z') 1 (k ^ (-0.25 : ℝ)) := by
  have D : S.K.g.Drift n id (x, z') 1 1 := .id
  have dy : S.K.g.Drift n (fun p => (S.snap p.1, p.2)) (x, z') 1 1 :=
    ((h.drift.lower (by sp_level S)).comp
      (f := Prod.fst) (x := (x, z')) D.fst.fits_one).prodMk D.snd
  have u := (S.image.fast _ z' h.under.outer).cost (c' := 1)
    (fun i => by cases i with | inl m => exact h.cost m | inr => exact .refl)
  rw [S.ord] at u
  have v := ((u.lower le_top).comp
    (f := fun p => (S.snap p.1, p.2)) (x := (x, z')) dy.fits_one).along_unpack
  have w := v.pull ((h.drift.along_jac (by sp_level S)).comp
    (f := Prod.fst) (x := (x, z')) D.fst.fits_one)
  refine (w.along_pack.mono (t := k ^ (-0.25 : ℝ)) ?_).congr ?_
  · simp only [Focus.a, pow_one]
    dominance only [h.power j.m]
  · evt []
    exact .of_forall fun _ => pullSym_apply ..

lemma raw_eik : S.K.Negl (S.im.eik (S.snap x)) := by
  intro b
  have t := (S.image.eik _ h.optic b).val
  obtain ⟨_, hb, cv⟩ := j.ρ_cv S.patch.sound h.under.punct h.snap_cv.val
  have inv : S.K.g.Dom (j.ρ (S.snap x))⁻¹ 1 := .of_ordinary (Cv.dom (cv.inv₀ hb.ne'))
  exact .of_dom (by dominance only [t, inv])

lemma base_det : Mat.det (unpack (j.base.pull (Y z))) ≠ 0 := by
  rw [Play.pull, pullTen_eq, unpack_pullSym, Mat.det_pull, Rim.y, Function.comp_apply,
    S.patch.chart.phi_psi]
  have t := (S.atlas.bg.geometry.geo.good.good .inner _ (S.atlas.collar_core h.there).1).temporal
  exact mul_ne_zero t.lorentz.det (pow_ne_zero _ (S.patch.chart.phi_det (by sp_level S) _).ne')

lemma eik : S.K.Negl (S.shot.eik x) := by
  have cm := Cv.perturb_bd (h.snap_cv.val.post h.pull_reg.continuousAt)
    h.under.close.val (by norm_num)
  have cp : Cv (grad4 S.im.Φ (S.snap x)) (grad4 (beam).phase (Y z)) :=
    tendsto_pi_nhds.mpr fun i => h.original.2.cv [i] (by simpa using S.level.1)
  have reg : CAt 1 (fun p : Ten ℝ × X 4 =>
      Mat.bil (unpack (invTen p.1)) p.2 p.2)
      (j.base.pull (Y z), grad4 (beam).phase (Y z)) := by
    simp_rw [invTen_unpack]
    have fst : CAt 1 Prod.fst (j.base.pull (Y z), grad4 (beam).phase (Y z)) :=
      contDiffAt_fst
    exact ((CAt.unpack fst).matInv h.base_det).bil contDiffAt_snd contDiffAt_snd
  have u : S.K.Negl (S.adjusted.slow (S.snap x) - S.im.slow (S.snap x)) := by
    intro b
    refine (h.under.error b).val.congr ?_
    evt []
    simp [adjusted]
  have e : S.K.Negl (S.adjusted.eik (S.snap x) - S.im.eik (S.snap x)) :=
    (Scale.PolyAt.of_cv reg (cm.prodMk_nhds cp)).negl le_rfl
      (y := (S.adjusted.slow (S.snap x), grad4 S.im.Φ (S.snap x))) (u.prodMk .refl)
  refine (e.add h.raw_eik).congr ?_
  evt [h.dif, h.det, h.original.2.uc.ev_nat] with dy det phi
  rw [sub_add_cancel]
  exact (emboss_eik (g := S.adjusted) dy det (phi.diff (by sp_level S))).symm

end Flare
end Spool

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Surgery
