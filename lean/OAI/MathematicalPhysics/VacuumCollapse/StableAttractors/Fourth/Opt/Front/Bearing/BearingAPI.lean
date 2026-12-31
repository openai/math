module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Bearing.Bearing
-- begin internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthMacroFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdStationBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBdRewriteMatrix
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Dom.CalcBearings
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EpochSubpower
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRaySize
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRayAdmOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SecondPinnedChanges
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorPullAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Coord.GeoGeodesicCoordNull
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Bridge
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Chart
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRaySymbol
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Install
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Launch.Geometry
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPull
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CoreModel.SecondWideAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.AtlasAPI

-- end internal

/-!
# Bearings along the axis

EOpt, through-sheet axis estimate. In builder coordinates each
axis travels on an exact null ray; the first row of the Jacobian
of the inverse tape map gives (minus) its momentum. Thus, pulled
to outer coordinates, the axis still follows the exact reduced
Hamilton field, in cylinder time, before the negligible host
perturbation. Parameter advances with the correct sign through
all the coordinate changes.
This takes us through `Test.null`.

We compare with the Hamilton field for the installed host. In the
original cylinder coordinates we have compact temporal control,
but in outer coordinates we must allow losses (the chart
determinant need not be of order 1). We apply the twin Hamilton
calculus at an enlarged scale, at which these losses are subpower
but errors are still negligible. The comparison also allows a
negligible tweak of phase point (`compare`); together these give
`Test.movement`.

In regular cylinders the lowered tangent determines momentum
direction; thus velocity calibration to shutter accuracy implies
direction calibration. This uses proximity to the station ruling
and metric proximity to the wide station metric.
This part (`aligned`) is only needed in regular cylinders,
so we don't have to absorb any chart costs here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Bearing

set_option autoImplicit false

noncomputable section

open scoped Tactic.Generic

-- begin internal

open scoped Accelerate
open Mat Filter Topology Set

section
open scoped BdRewrite Dominance EvRW Price
/-! ## Pulling a null ray back along a chart -/

/-- Negative first row stamped in master coordinates, hence pulled momentum. -/
private lemma from_launch {L : StableAttractors.Ribbon.Launch} {w : Ray.Phase 3}
    {q : ℝ → X 4} {θ : ℝ → ℝ} {F B : X 4 → X 4} {t : ℝ} {g : X 4 → Mat 4}
    (hF : CAt 2 F (q t)) (hq : DifferentiableAt ℝ q t)
    (eq : pullMetric F L.G =ᶠ[𝓝 (q t)] g) (det : (g (q t)).det ≠ 0)
    (tick : 0 < deriv θ t)
    (link : ∀ᶠ s in 𝓝 t, L.Runs (θ s) w ∧ F (q s) = L.E (θ s) w ∧
      jac B (L.E (θ s) w) 0 = -L.N (θ s) w) :
    ∃ a, 0 < a ∧ Coord.NullAt g q (fun s => -jac (B ∘ F) (q s) 0) a univ t := by
  have diff := differentiableAt_of_deriv_ne_zero tick.ne'
  have run := link.self_of_nhds.1
  refine ⟨_, mul_pos tick (inv_pos.mpr run.endReady.rate), ?_⟩
  have h := run.nullAt.comp (hasDerivWithinAt_univ.mpr diff.hasDerivAt) (mapsTo_univ _ _)
  have le : ((fun r => L.E r w) ∘ θ) =ᶠ[𝓝[univ] t] F ∘ q := by
    rw [nhdsWithin_univ]
    exact link.mono fun _ h => h.2.1.symm
  have hd : (jac F (q t)).det ≠ 0 := by
    rw [← eq.self_of_nhds, pullMetric, det_pull] at det
    intro bad
    simp [bad] at det
  have metric : MetricAt 1 L.G (F (q t)) := by
    rw [link.self_of_nhds.2.1]
    exact run.endReady.metric.lower (by decide)
  have pulled := ((h.congr trivial le (.refl _ _)).pull hq hF hd metric).congr_metric
    eq.self_of_nhds eq.fderiv_eq
  refine pulled.congr trivial (.refl _ _) ?_
  rw [nhdsWithin_univ]
  filter_upwards [link, hq.continuousAt.eventually (hF.eventually (by decide))] with s h f
  have back : DifferentiableAt ℝ B (F (q s)) := by
    -- The row being nonzero ensures we're not in fderiv's fallback branch.
    rw [h.2.1]
    by_contra bad
    have zero : -L.N (θ s) w = 0 := by
      rw [← h.2.2]
      funext i
      rw [jac, fderiv_zero_of_not_differentiableAt bad]; rfl
    apply h.1.endReady.rate.ne'
    have zer : (L.state (θ s) w).2 = 0 := neg_eq_zero.mp zero
    rw [Ribbon.Launch.rate, zer, mv_zero, dotProduct_zero]
  rw [jac_comp back (f.differentiableAt (by decide)), h.2.1, Function.comp_apply,
    ← neg_eq_iff_eq_neg.mpr h.2.2, mv_neg]
  congr 1
  funext i
  exact dotProduct_comm _ _

/-! ## Applying the builder's axis certificate -/

open ER Cyl Ribbon Ep

variable [Epoch]

private lemma path (R : Region) [Cur] (l : Kit.Lens) :
    (R.path l).c = R.roster l := by cases R <;> rfl

private def gauze (R : Region) [Cur] := tensor (R.bring R.loom.G)

private lemma master_chart (R : Region) [Cur] (y : X 4) (h : R.projects y) :
    CAt 2 R.master y ∧ pullMetric R.master (tensor R.loom.G) =ᶠ[𝓝 y] gauze R := by
  cases R
  · exact ⟨contDiffAt_id, by simp only [Region.master, pullMetric_id]; exact .refl _ _⟩
  · exact ⟨contDiffAt_id, by simp only [Region.master, pullMetric_id]; exact .refl _ _⟩
  refine ⟨(cross_cAt h.1).lower le_top, ?_⟩
  filter_upwards [continuous_rad.continuousAt.eventually (Ioo_mem_nhds h.1 h.2)] with x hx
  change 0 < rad x ∧ rad x < 1.5 at hx
  simp only [gauze, Region.master, Region.bring, tensor, ite_eq_left hx]
  exact (tensor_pullTen ..).symm

private lemma chart (R : Region) [Cur] (l : Kit.Lens) (x : X 4) (P : X 4 → X 4)
    (hp : CAt 2 P x) (h : R.projects (P x)) :
    let F := fun y => R.master (P y) - (R.roster l).offset
    CAt 2 F x ∧ pullMetric F ((R.path l).launch R.loom).G =ᶠ[𝓝 x]
      pullMetric P (gauze R) := by
  intro F
  obtain ⟨m, eq⟩ := master_chart R _ h
  refine ⟨(m.comp x hp).sub contDiffAt_const, ?_⟩
  filter_upwards [hp.eventually (by decide), hp.continuousAt.eventually (m.eventually (by decide)),
    hp.continuousAt.eventually eq] with y p q e
  change _ = (gauze R (P y)).pull _
  rw [← e]
  change _ = pullMetric P (pullMetric R.master (tensor R.loom.G)) y
  rw [← pullMetric_comp _ (q.differentiableAt (by decide)) (p.differentiableAt (by decide))]
  have jeq : jac F y = jac (R.master ∘ P) y := by
    unfold jac F
    simp only [Function.comp_def, fderiv_sub_const]
  rw [pullMetric, pullMetric, jeq]
  change (tensor R.loom.G (F y + (R.path l).c.offset)).pull _ = _
  unfold F
  rw [path, sub_add_cancel]; rfl

variable {R : Region} {j : Task} {v : ℋ Site} {u t : ℋ ℝ}
  {q : ℋ (ℝ → X 4)} {tick : ℋ (ℝ → ℝ)}

private lemma Test.null (h : Test R j v u t q tick) (hi : Fill.Installed R)
    (reg : Ev (CAt 2 (j.place v.a) (q t)))
    (det : Ev ((pullMetric (j.place v.a) (gauze R) (q t)).det ≠ 0)) :
    Ev (∃ a, 0 < a ∧ Coord.NullAt (pullMetric (j.place v.a) (gauze R)) q
      (fun s => -StableAttractors.jac (Pass.read R j v) (q s) 0) a univ t) := by
  have box : On (R.path v.lens) (ixt u 0 (tick t)) := by
    unfold On
    simp only [path]
    exact h.box.mono fun b => ⟨b.1, b.2.1,
      b.2.2.trans (sub_le_self _ ((norm_nonneg _).trans b.1.2))⟩
  have axis := (hi.rig _ h.lens).product.drawn.axis box
  evt [axis.coords, axis.tick.1, h.curve, h.visible, reg, det]
    with coords ds curve vis reg det
  let seed := uSeedOn tuned v.lens
  let A := R.path v.lens
  let slide := seed.slide A.c.s u
  change 0 < deriv slide (tick t) at ds
  obtain ⟨hq, ct, dt, link⟩ := curve
  obtain ⟨hF, eq⟩ := chart R v.lens (q t) _ reg vis.2
  refine from_launch (w := seed.label u) (θ := slide ∘ tick)
    (B := (R.tapes v.lens).back) hF hq eq det ?_ ?_
  · rw [deriv_comp _ (differentiableAt_of_deriv_ne_zero ds.ne') ct]
    exact mul_pos ds dt
  · have cont : ContinuousAt (fun s => (R.reed.p, u, tick s)) t :=
      continuousAt_const.prodMk (continuousAt_const.prodMk ct.continuousAt)
    filter_upwards [link, cont.eventually coords] with s e st
    refine ⟨st.1, ?_, st.2.2⟩
    rw [e.2, Album.place, add_sub_cancel_right]
    exact st.2.1

open Gauge

/-! ## Through the installed field

On the axis, 'gauze' (the metric supplied by the tape assembly)
and host agree to negligible errors through jets. Pull this fact
into the outer coordinates. Overall through second derivatives
we can keep ordinary bounds; only the temporal data in those
coordinates may require larger costs (inverse chart determinant).
-/

private abbrev Met := X 4 → Mat 4
private abbrev PMap := X 4 → X 4
private abbrev JSpace := Mat 4 × (X 4 →L[ℝ] Mat 4)

private def jet (g : Met) (x : X 4) : JSpace :=
  (g x, fderiv ℝ g x)

/-- Enough estimates to evaluate Hamilton motion with negligible
endpoint errors. The inverse metric costs are formulated after
arbitrarily boosting to a scale with respect to which `K` is subpower. -/
private structure Platform (g : ℋ Met) (x : ℋ (X 4)) : Prop where
  low : ordinary.Sym 2 g x 1 1
  atx : Ev (TemporalAt 2 g x)
  adm (L : Scale) : L.Bd 0 K.val → L.g.Adm (g x)

/-- Both fields, through second derivatives. -/
private structure Weave (R : Region) (x : ℋ (X 4)) : Prop where
  host (y : ℋ (X 4)) : Platform (tensor R.host) y
  cloth : Platform (gauze R) x
  gap (b : ℝ) : H.g.Sym 2 (tensor R.host - gauze R) x 1 (H.val ^ b)

omit [Epoch] in
private lemma platform_of (b : ℋ TenF) (x : ℋ (X 4))
    (low : ordinary.Sym 2 (tensor b) x 1 1) (C : ℝ)
    (hc : Ev (Temporal (tensor b x) ∧ temporalSize (tensor b x) ≤ C)) :
    Platform (tensor b) x := by
  refine ⟨low, ?_, fun _ _ => ⟨hc.mono And.left, .of_temporalSize_le (hc.mono And.right)⟩⟩
  evt [hc, low.uc 2 le_rfl] with h r
  exact .of_symm r h.1 (.of_forall fun _ => unpack_symm _)

private lemma weave [Ladder] (hi : Fill.Installed R) (hc : Fill.Climate)
    (x : ℋ (X 4)) (hx : Ev (x ∈ R.visible ∩ R.seen)) : Weave R x := by
  obtain ⟨C, b⟩ := (hc.temper R).host.size
  have bound (y : ℋ (X 4)) : Ev (Temporal (tensor R.host y) ∧ temporalSize (tensor R.host y) ≤ C) :=
    ((hc.temper R).host.temporal.mono fun h => h y).and (b.mono fun h => h y)
  have host (y : ℋ (X 4)) : Platform (tensor R.host) y := by
    refine platform_of _ y ?_ C (bound y)
    exact (((hc.temper R).low y).lower (by norm_cast; unfold Fill.temperOrder; price only)).along_unpack
  have gap (a : ℝ) : H.g.Sym 2 (tensor R.host - gauze R) x 1 (H.val ^ a) :=
    (View.low_of.mp (hi.host 2 a) x hx).along_unpack
  have d : ordinary.Sym 2 (tensor R.host - gauze R) x 1 1 := by
    refine .along_mk (gap (-1)).uc fun w hw => ?_
    dominance only [(gap (-1)).along_bound w hw]
  refine ⟨host, platform_of _ _ ?_ (C + 1) ?_, gap⟩
  · simpa only [Pi.sub_apply, sub_sub_cancel] using! (host x).low.sub d
  · obtain ⟨ε, he, step⟩ := temporal_stable 3 C
    have usb : Ev (dist (tensor R.host x) (gauze R x) < ε) := by
      have e := (gap (-1)).val
      simp only [dist_eq_norm, Pi.sub_apply] at e ⊢
      dominance only [he, e]
    evt [bound x, usb] with h near
    exact step _ _ h.1 h.2 (unpack_symm _) ((dist_comm ..).trans_lt near)

private lemma Test.spot (h : Test R j v u t q tick) :
    Ev (j.place v.a (q t) ∈ R.visible ∩ R.seen) := by
  evt [h.visible, h.lens, h.box, h.curve] with vis l b c
  refine ⟨vis.1, vis.2, mem_iUnion₂.mpr ⟨v.lens, ?_, _, b, c.2.2.2.self_of_nhds.2.symm⟩⟩
  cases R <;> exact l

variable {x y : ℋ (X 4)} {P : ℋ PMap} {g : ℋ Met}

omit [Epoch] in
private lemma jet_sym {G : Gauge} {a : ℋ ℝ}
    (h : G.Sym 2 g x 1 a) : G.Sym 1 (jet g) x 1 a := by
  exact (h.lower (by decide)).prodMk (h.drift.fderiv_one (by decide))

omit [Epoch] in
private lemma slide {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℋ (X 4 → E)}
    (hl : ∀ z : ℋ (X 4), K.Negl (z - x) → ordinary.Sym 1 f z 1 1)
    (hy : K.Negl (y - x)) : K.Negl (f y - f x) := by
  refine fun c => Scale.bd_iff_dom.mpr (dom_segment' fun z hz => ?_)
  have h := hl z (fun b => (hy b).mono_left (hz.mono fun h => norm_sub_le_of_mem_segment h))
  refine ⟨h.uc.diff le_rfl, ?_⟩
  simpa only [one_mul] using (h.drift.d1_one le_rfl).of_ordinary.clm_apply ((hy c).dom)

omit [Epoch] in
private lemma pull_sym {G : Gauge} {a : ℋ ℝ}
    (p : G.Drift 3 P x 1 1) (h : G.Sym 2 g (P x) 1 a) :
    G.Sym 2 (pullMetric P g) x 1 a := by
  exact (h.comp (p.lower (by decide)).fits_one).pull_bounded (p.along_jac le_rfl)

/-- The derivatives also agree after pullback by the same `P`
and testing at negligibly close points. -/
private lemma Weave.jets
    (w : Weave R (P x))
    (hp : ∀ z : ℋ (X 4), K.Negl (z - x) → ordinary.Drift 3 P z 1 1)
    (hy : K.Negl (y - x)) :
    K.Negl (jet (pullMetric P (tensor R.host)) y - jet (pullMetric P (gauze R)) x) := by
  have hx := hp x (by simp only [sub_self]; exact .zero)
  have a z n := pull_sym (hp z n) (w.host _).low
  have b := pull_sym hx w.cloth.low
  have d := slide (fun z n => jet_sym (a z n)) hy
  bdrew [d] only
  refine H_negl.mp ?_
  have gap : H.Negl (jet (pullMetric P (tensor R.host - gauze R)) x) :=
    fun c => Scale.bd_iff_dom.mpr (jet_sym (pull_sym hx.of_ordinary (w.gap c))).val
  apply gap.congr
  evt [(pull_sym hx (w.host _).low).uc.diff (by decide), b.uc.diff (by decide)] with ga gb
  have e : pullMetric P (tensor R.host - gauze R) =
      pullMetric P (tensor R.host) - pullMetric P (gauze R) :=
    funext fun _ => Mat.sub_pull ..
  rw [e, jet, fderiv_sub ga gb]; rfl

section
omit [Epoch]

/-- Keeping the estimates available after a time-preserving pullback,
even if its inverse costs powers of `K`. -/
private lemma platform
    (time : Ev (∀ z, P z 0 = z 0))
    (hp : ∀ z : ℋ (X 4), K.Negl (z - x) → ordinary.Drift 3 P z 1 1)
    (det : ¬ K.Negl (jac P x).det) (hy : K.Negl (y - x))
    (n : Platform g (P y)) :
    Platform (pullMetric P g) y := by
  have jac_sym z d := (hp z d).along_jac (l := 2) le_rfl
  have jy := (jac_sym y hy).val
  have jx := (jac_sym x (by simp only [sub_self]; exact .zero)).val
  have move := slide (fun z d => (jac_sym z d).lower (by decide)) hy
  have dy : ¬ K.Negl (jac P y).det := by
    bdrew [move] only [jy, jx]
    exact det
  have ca : Ev (Ray.ChartAt 2 P y) := by
    have nz : Ev ((jac P y).det ≠ 0) := by dominance only [dy]
    evt [(hp y hy).uc 3 le_rfl, time, nz] with reg t d
    exact ⟨reg, .of_forall t, d⟩
  have a := (ca.and n.atx).mono fun c => c.1.temporalAt c.2
  refine ⟨pull_sym (hp y hy) n.low, a, fun L bigger => ?_⟩
  have jb : L.g.Dom (jac P y) 1 := jy.of_ordinary
  have db : K.Modt (jac P y).det⁻¹ := by dominance only [dy]
  have dm : L.g.Dom (jac P y).det⁻¹ 1 := by dominance only [db.boost bigger]
  refine (n.adm L bigger).pull (ca.mono fun c => ⟨c.det, c.jac_time⟩) jb ?_
  simpa only [one_pow, mul_one] using jb.mat_inv dm

/-! ## Comparing Hamilton vector fields -/

private lemma Platform.eval (h : Platform g x) {z : ℋ (Ray.Phase 3)}
    (e : Ev (Ray.event t z = x)) (m : K.Mag 0 ‖z.2‖) :
    Ev (Ray.rhs g 0 t z = Ray.rhsJet (g x) 0 z.2 (fderiv ℝ g x) 0) := by
  have nz : Ev (z.2 ≠ 0) := by dominance only [m]
  evt [h.atx, e, nz] with ht e n
  rw [← e] at ht
  have good : Ray.Good g 0 t z := Ray.good_null.mpr ⟨ht, n⟩
  rw [good.rhs_eq, e, fderiv_zero]; rfl

private lemma Platform.lift {L : Scale} (b : L.Bd 0 K.val) (p : ℋ (X 3))
    (m : K.Mag 0 ‖p‖) : L.g.Dom p 1 ∧ L.g.Dom (1 : ℋ ℝ) ‖p‖ := by
  have hi : K.Modt p := by dominance only [m]
  have lo : K.Modt ‖p‖⁻¹ := by dominance only [m]
  have ne : Ev (p ≠ 0) := by dominance only [m]
  constructor <;> dominance only [hi.boost b, lo.boost b, ne]

/-- Enlarge the scale so metric inverses are subpower,
but errors still negligible. Then apply twin Hamilton calculus. -/
private lemma compare {G : ℋ Met} {z z' : ℋ (Ray.Phase 3)}
    (a : Platform g x) (b : Platform G y) (e : Ev (Ray.event t z = x))
    (f : Ev (Ray.event t z' = y)) (d : K.Negl (jet g x - jet G y))
    (r : K.Negl (z - z')) (m : K.Mag 0 ‖z'.2‖) :
    K.Negl (Ray.rhs g 0 t z - Ray.rhs G 0 t z') := by
  have m0 : K.Mag 0 ‖z.2‖ := by
    have diff : K.Negl (z.2 - z'.2) := fun c => (r c).snd
    dominance only [diff, m]
  obtain ⟨L, bigger, small⟩ := Scale.exists_bigger_negl K
    (fun _ : Unit => (jet g x - jet G y, z - z')) (fun _ c => (d c).prodMk (r c))
  obtain ⟨p, lp⟩ := Platform.lift bigger z.2 m0
  obtain ⟨u, lu⟩ := Platform.lift bigger z'.2 m
  have ga : L.g.Dom (jet g x) 1 := (jet_sym a.low).val.of_ordinary
  have gb : L.g.Dom (jet G y) 1 := (jet_sym b.low).val.of_ordinary
  suffices L.Negl (Ray.rhsJet (g x) 0 z.2 (fderiv ℝ g x) 0 -
      Ray.rhsJet (G y) 0 z'.2 (fderiv ℝ G y) 0) by
    evrw [a.eval e m0, b.eval f m]
    exact this.change_scale ⟨_, bigger⟩
  refine fun c => Scale.bd_iff_dom.mpr ?_
  have er := Scale.bd_iff_dom.mp (small () c)
  have tg := Twin.pair ga.fst gb.fst er.fst.fst
  have td := Twin.pair ga.snd gb.snd er.fst.snd
  have tp := Twin.pair p u er.snd.snd
  exact (tg.rhsJet (a.adm _ bigger) (b.adm _ bigger) tp lp lu td).diff

private lemma reduction {g : Met} {q p : ℝ → X 4} {t a : ℝ}
    (time : ∀ᶠ s in 𝓝 t, q s 0 = s) (hg : TemporalAt 2 g (q t))
    (ha : 0 < a) (h : Coord.NullAt g q p a univ t) :
    deriv (fun s => (X.tail (q s), X.tail (p s))) t =
      Ray.rhs g 0 t (X.tail (q t), X.tail (p t)) ∧
    X.tail ((g (q t)).mv (deriv q t)) = a • X.tail (p t) := by
  have d := hasDerivWithinAt_univ.mp h.deriv
  have e : a * (g (q t)).inv.mv (p t) 0 = 1 := by
    exact ((hasDerivAt_pi.mp d) 0).unique ((hasDerivAt_id' t).congr_of_eventuallyEq time)
  have ht : 0 < (g (q t)).inv.mv (p t) 0 := pos_of_mul_pos_right (by rw [e]; norm_num) ha.le
  constructor
  · have u := hasDerivWithinAt_univ.mp (Ray.alongAt_of_null hg h ht).phase
    simpa only [e, time.self_of_nhds, one_smul] using u.deriv
  · rw [d.deriv, mv_smul, mv_inv_mv hg.temporal.lorentz.det, X.tail_smul]

end

/-- Prediction of the motion now follows by applying `compare` at our
phase point. Also records the exact lowering relation in the gauze metric
for use in direction recognition. -/
private lemma Test.movement (h : Test R j v u t q tick) (hi : Fill.Installed R)
    (w : Weave R (j.place v.a (q t)))
    (z : ℋ (Ray.Phase 3)) (r : K.Negl (z - phase R j v (q t))) :
    K.Negl (deriv (phase R j v ∘ q) t - j.field v.a R (t, z)) ∧
    Ev (∃ c : ℝ, 0 < c ∧
      X.tail ((pullMetric (j.place v.a) (gauze R) (q t)).mv (deriv q t)) =
        c • (phase R j v (q t)).2) := by
  have time := h.curve.mono fun b => b.2.2.2.mono fun _ e => e.1
  have f : Ev (Ray.event t (phase R j v (q t)) = q t) := by
    evt [time] with ht
    exact (congrArg (fun s => X.cons s (X.tail (q t))) ht.self_of_nhds.symm).trans (X.cons_tail _)
  have hx : K.Negl (q t - q t) := by simp only [sub_self]; exact .zero
  have hy : K.Negl (Ray.event t z - q t) := by
    have dn : K.Negl (z.1 - (phase R j v (q t)).1) := fun b => (r b).fst
    unfold Ray.event
    refine fun b => .pi (Fin.cases ?_ ?_)
    · simp only [Pi.sub_apply, X.cons_zero]
      evrw [time.mono fun t => t.self_of_nhds]
      simp only [sub_self]; exact .zero
    · intro i; simp only [Pi.sub_apply, X.cons_succ]; exact (dn b).coord i
  have det : ¬ K.Negl (StableAttractors.jac (j.place v.a) (q t)).det := by dominance only [h.inv, h.det]
  have a := platform h.time h.jac det hy (w.host _)
  have b := platform h.time h.jac det hx w.cloth
  have null := h.null hi ((h.jac _ hx).uc 2 (by decide))
    (b.atx.mono fun t => t.temporal.lorentz.det)
  have err := compare a b (Ev.all rfl) f (w.jets h.jac hy) r h.momentum
  constructor
  · apply err.neg.congr
    evt [null, time, b.atx] with n ht tp
    obtain ⟨_, p, ray⟩ := n
    exact neg_sub _ _ |>.trans (congrArg (· - _) (reduction ht tp p ray).1.symm)
  · evt [null, time, b.atx] with n ht tp
    obtain ⟨_, p, ray⟩ := n
    exact ⟨_, p, (reduction ht tp p ray).2⟩

/-! ## Recognizing direction on a regular cylinder -/

variable [StationBounds]

private lemma wide_bounds (s : Side) (y : ℋ (X 4)) :
    ordinary.Adm (station.wide s y) ∧ Ev (TemporalAt 2 (station.wide s) y) ∧
      ordinary.Dom (fderiv ℝ (station.wide s) y) 1 := by
  obtain ⟨t, cost⟩ := Ray.dom_of_regular (P := ordinary) (StationBounds.wide_regular s) y
  obtain ⟨a, d, _⟩ := Ray.dom_of_size t cost
  exact ⟨a, t, d⟩

private lemma cloth_close [Ladder] (hs : Ev station.Good) (hc : Fill.Climate)
    (w : Weave R x) (tube : Ev (x ∈ Cyl.tube 1))
    (step : K.g.Dom (x - y) shutter) :
    K.g.Dom (gauze R x - station.wide R.rulingSide y) shutter := by
  let s := R.rulingSide
  have dy : K.g.Dom (station.wide s x - station.wide s y) shutter := by
    apply dom_segment'
    intro z _
    obtain ⟨_, t, d⟩ := wide_bounds s z
    exact ⟨t.mono (fun t => t.smooth.diff (by decide)),
      by simpa using d.of_ordinary.clm_apply step⟩
  have e : Ev (station.wide s x = tensor (station.g s) x) := by
    evt [tube, hs, StationBounds.good] with tx h g
    exact CoreModel.wide_eq g h.pos h.geo.periodic s tx
  have match0 : H.g.Dom (tensor R.host x - station.wide s x) (H.val ^ (-0.03 : ℝ)) := by
    evrw [e]
    exact (View.low_of.mp (hc.temper R).match_host _ tube).along_unpack.val
  have step0 : H.g.Dom (gauze R x - station.wide s x) shutter := by
    have gap := (w.gap (-0.03)).val
    simp only [Pi.sub_apply] at gap
    have rate : dr ≤ 0.03 := by price only
    unfold shutter
    bdrew [← gap] only [rate]
    dominance only [rate, match0]
  exact (((H_dom.mp step0).add dy).congr (Ev.all (sub_add_sub_cancel ..)))

private def unit (p : X 3) : X 3 := (len p)⁻¹ • p

omit [StationBounds] [Epoch] in
private lemma unit_smul (p : X 3) {a : ℝ} (ha : 0 < a) : unit (a • p) = unit p := by
  rw [unit, len_smul, abs_of_pos ha, mul_inv_rev, smul_smul, mul_assoc, inv_mul_cancel₀ ha.ne',
    mul_one]; rfl

omit [StationBounds] in
private lemma unit_close {p q : ℋ (X 3)} (h : K.g.Dom (p - q) shutter)
    (m : K.Mag 0 q) : K.g.Dom (unit p - unit q) shutter :=
  h.bearing_right (by dominance only [m.len])

/-- Lowering the ruling velocity by the wide metric recovers
the momentum up to positive factor. This lower covector's spatial
component has both upper and lower bounds; thus nearby velocities
will predict direction. -/
private lemma beacon (s : Side) (r : ℋ ℝ) (l : ℋ (Ray.Phase 3)) (ne : Ev (l.2 ≠ 0)) :
    let g : ℋ (Mat 4) := station.wide s (Ray.event r l)
    let u : ℋ (X 4) := Ray.event 1 (Ray.rhs (station.wide s) 0 r l)
    K.g.Dom g 1 ∧ K.g.Dom u 1 ∧ K.Mag 0 (X.tail (g.mv u)) ∧
    Ev (unit (X.tail (g.mv u)) = unit l.2) := by
  intro g u
  obtain ⟨a, t, _⟩ := wide_bounds s (Ray.event r l)
  change ordinary.Adm g at a
  have h : Ev (Ray.Good (station.wide s) 0 r l) :=
    (t.and ne).mono fun hn => Ray.good_null.mpr hn
  have pos : Ev (0 < Ray.clock g 0 l.2) := h.mono fun b => Ray.clock_pos b.metric.temporal b.rad
  have base : Ev (u = Ray.clock g 0 l.2 • Ray.vel g 0 l.2) := h.mono fun b => b.base
  have eq : Ev (X.tail (g.mv u) = Ray.clock g 0 l.2 • l.2) := by
    evt [base, a.temporal] with b t
    rw [b, mv_smul, Ray.mv_vel t, X.tail_smul, Ray.cov, X.tail_cons]
  refine ⟨a.bd.of_ordinary, ?_, ?_, ?_⟩
  · evrw [base]; unfold Ray.clock
    dominance only [a.vel l.2, a.lo_energy l.2, a.lapse, ne]
  · evrw [eq]; unfold Ray.clock
    dominance only [a.energy l.2, a.lo_energy l.2, a.lapse, a.lo_lapse, ne]
  · evt [eq, pos] with e p
    rw [e, unit_smul _ p]

private lemma aligned [Ladder] (hi : ∀ R, Fill.Installed R) (hc : Fill.Climate)
    (hs : Ev station.Good) (ha : ∃ C : ℝ, Ev (Kit.Atlas C)) : Alignment := by
  intro R j v u t q tick h z nz
  have w := weave (hi R) hc _ h.spot
  obtain ⟨flow, mom⟩ := h.movement (hi R) w z nz
  refine ⟨flow, ?_⟩
  intro cyl tube r step vel
  obtain ⟨_, a⟩ := ha
  let x : ℋ (X 4) := q t
  let p : ℋ (X 3) := (phase R j v x).2
  let l : ℋ (Ray.Phase 3) := v.lens.line R.rulingSide r
  let y : ℋ (X 4) := Ray.event r l
  let speed : ℋ (X 4) := ruleVel v.lens R.rulingSide r
  let g : ℋ (Mat 4) := station.wide R.rulingSide y
  change K.g.Dom (x - y) shutter at step
  change K.g.Dom (deriv q t - speed) shutter at vel
  change K.g.Dom (unit z.2 - unit l.2) shutter
  simp only [Task.place, cyl, Bool.false_eq_true, ↓reduceIte, id_eq, pullMetric_id] at w mom
  have close : K.g.Dom (gauze R x - g) shutter := cloth_close hs hc w tube step
  have ne : Ev (l.2 ≠ 0) :=
    (a.and h.lens).mono fun ⟨a, b⟩ => ((a.lens b).trace R.rulingSide).ne r
  obtain ⟨dg, ds, mg, eq⟩ : K.g.Dom g 1 ∧ K.g.Dom speed 1 ∧ K.Mag 0 (X.tail (g.mv speed)) ∧
    Ev (unit (X.tail (g.mv speed)) = unit l.2) := beacon _ r l ne
  have low : K.g.Dom ((gauze R x).mv (deriv q t) - g.mv speed) shutter := by
    bdrew [close, vel] only [dg, ds, shutter_mag, toll_pos]
    simp only [sub_self]; exact .zero
  have match1 : K.g.Dom (unit p - unit l.2) shutter := by
    have lw : K.g.Dom
        (X.tail ((gauze R x).mv (deriv q t)) - X.tail (g.mv speed)) shutter :=
      .pi fun i => low.coord i.succ
    apply (unit_close lw mg).congr
    evt [mom, eq] with m e
    obtain ⟨c, hc, (u : X.tail ((gauze R x).mv (deriv q t)) = c • p)⟩ := m
    rw [u, unit_smul _ hc, e]
  have magp : K.Mag 0 ‖p‖ := h.momentum
  have diff : K.Negl (z.2 - p) := fun b => (nz b).snd
  have match2 : K.g.Dom (unit z.2 - unit p) shutter :=
    unit_close (by dominance only [diff, shutter_mag]) (by dominance only [magp])
  exact (match2.add match1).congr (Ev.all (sub_add_sub_cancel ..))

end
open Ep

-- end internal

/-- The axis bearing principle in all regions and tasks. -/
public theorem alignment : Usually Alignment := /-impl-/ by
  generic ep =>
    let := demand% station_bounds
    let := demand% ladder
    exact aligned (demand% Fill.installed) (demand% Fill.climate)
      (demand% station_good) (demand% Kit.atlas)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Bearing
