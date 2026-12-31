module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut.Fort.Extension
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Spec
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalSkyFarProof
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.CausalSkyFarTrace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Geometry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FarStability
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Fortification from far estimates

Pass from strong estimates on a far strip to a regular box. Then
stability in a sequence of such strips controlled by the same reference.
Only standard SkyEst and FarOutput are used.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut.Fort

open scoped Extensions.Matrix

set_option autoImplicit false
set_option genInjectivity false

sb_fix_matrix

noncomputable section

open SmoothBranching.Far Set Filter
open scoped ContDiff Topology
open scoped Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

open SmoothBranching SmoothBranching.Extensions

/-!
## Individual far fields on a common band
-/
section
open scoped SmoothBranching.RealArith

open SmoothBranching.Far.SkyChart
local notation "Field4" => (V 4 → Mat 4 4)

@[expose] public section

def band (G T : ℝ) : Set (V 4) :=
  {x | sp x ≠ 0 ∧ x 0 ∈ Ioo (-G/4) (G+G/4) ∧ t x < T}

def tile (G T : ℝ) : Set (V 4) :=
  {x | sp x ≠ 0 ∧ x 0 ∈ Icc 0 G ∧ t x < T}

def pre (G : ℝ) (h : Field4) := extend G (hExt h)

/-- What we use from any strong far strip, including the reference. -/
structure Rich (G T : ℝ) (h : Field4) (C : ℝ) : Prop where
  sky : SkyEst 9 h G T C
  strong : StrongEst h T
  positive {x} : x ∈ tile G T → 0 < x 0 → ContDiffAt ℝ 2 h x ∧ DN (h x) x

structure Reg (G : ℝ) (h : Field4) (x : V 4) : Prop where
  strong : Strong (fort G h).mat x
  cd : 0 < x 0 → ContDiffAt ℝ 2 (fort G h).mat x
  tang (i : Fin 3) : ContDiffAt ℝ 1 (pd i.succ (fort G h).mat) x
  dn : DN ((fort G h).mat x) x

end

variable {G T C : ℝ} {h : Field4} {x : V 4}

theorem tile_core {last} (hl : last < T) (hx : x ∈ core G last) :
    x ∈ tile G T := ⟨hx.1, hx.2.1, hx.2.2.trans_lt hl⟩

public theorem tile_face (hG : 0 < G) (hx : x ∈ face T) :
    x ∈ tile G T := ⟨hx.1, by rw [hx.2.1]; exact ⟨le_rfl, hG.le⟩, hx.2.2⟩

private theorem bounds_face (hG : 0 < G) : 0 ∈ Ioo (-G/4) (G+G/4) :=
  ⟨by rarith [hG], by rarith [hG]⟩

theorem band_tile (hG : 0 < G) (hx : x ∈ tile G T) :
    x ∈ band G T :=
  ⟨hx.1, ⟨(bounds_face hG).1.trans_le hx.2.1.1, hx.2.1.2.trans_lt (by rarith [hG])⟩, hx.2.2⟩

theorem band_ev (hx : x ∈ band G T) :
    ∀ᶠ y in 𝓝 x, y ∈ band G T :=
  ((continuous_sp.continuousAt.eventually (isOpen_ne.mem_nhds hx.1))).and
    (((continuous_apply _).continuousAt.eventually (isOpen_Ioo.mem_nhds hx.2.1)).and
      ((contDiffAt_t (k := 0) hx.1).continuousAt.eventually (gt_mem_nhds hx.2.2)))

theorem tile_sample (hG : 0 < G) (hx : x ∈ band G T) (i) :
    sample G i x ∈ tile G T :=
  ⟨by simpa [sample] using hx.1, (fold_bounds hG hx.2.1 i).1,
    by simpa [sample, t] using hx.2.2⟩

theorem sample_pos (hG : 0 < G) (hx : x ∈ band G T) (h0 : x 0 ≠ 0) (i) :
    0 < sample G i x 0 :=
  (fold_bounds hG hx.2.1 i).2 h0

theorem pre_mid (h : Field4) (hx : x 0 ∈ Icc 0 G) : pre G h x = hExt h x := by
  rw [pre, extend, ite_eq_right hx.1.not_gt, ite_eq_right hx.2.not_gt]

theorem hExt_germ (h : Field4) (hp : 0 < x 0) :
    hExt h =ᶠ[𝓝 x] h :=
  (((continuous_apply 0).continuousAt.eventually (lt_mem_nhds hp))).mono fun _ => hExt_pos

/-- Reflection commutes with stereo coordinates (their Jacobian is Y-independent). -/
theorem stereo_pre (hG : 0 < G) (b) (h : Field4) :
    localMetric b (pre G h) = extend G (localMetric b (hExt h)) := by
  funext x
  rw [← tx_sp x]
  generalize x 0 = r; generalize sp x = a
  have he i : sample G i (stereo b (tx r a)) = stereo b (tx (fold G i r) a) := by
    simpa [sample] using stereo_tx b r (fold G i r) a
  unfold localMetric Coord.pullback pre
  rw [extend_sum hG, extend_sum hG]
  unfold pull
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [he, sample, tx_zero, sp_tx, mul_smul_comm, smul_mul_assoc, jac_stereo_tx b r (fold G i r)]

namespace Rich

variable (H : Rich G T h C) {a : V 3}
include H

public theorem sky3 : SkyEst 3 h G T C :=
  H.sky.three (k := 8) (by decide)

theorem dn (hx : x ∈ tile G T) : DN (hExt h x) x := by
  rcases hx.2.1.1.eq_or_lt with h0|hp
  · exact H.sky.extension_dn_cart (k := 8)
      ⟨hx.1, h0.symm.trans_lt H.sky.G_pos, hx.2.2⟩
  rw [hExt_pos hp]
  exact (H.positive hx hp).2

public theorem agree (hx : x ∈ tile G T) :
    (fort G h).cone x = (farLor h).cone x := by
  change cone (project x (pre G h x)) x = cone (hExt h x) x
  rw [pre_mid _ hx.2.1, project_dn (H.dn hx)]

theorem pre_cd (hx : x ∈ band G T) (hne : x 0 ≠ 0) :
    ContDiffAt ℝ 2 (pre G h) x := by
  refine cdExtend2 H.sky.G_pos (fun i => ?_)
  have hp := sample_pos H.sky.G_pos hx hne i
  exact (H.positive (tile_sample H.sky.G_pos hx i) hp).1.congr_of_eventuallyEq (hExt_germ _ hp)

private theorem stereo_strong (b) (ha : InPatch T a) :
    Strong (localMetric b (pre G h)) (tx 0 a) := by
  obtain ⟨S, ⟨A, hA, hc⟩, hs⟩ := H.sky3.strong_local H.strong b ha.time ha.ang
  have hp := H.sky.G_pos
  rw [stereo_pre hp]
  refine strongExtend hp hA hc (fun i => ?_)
  have hlim := (cont_sample G i).continuousAt.tendsto (x := tx 0 a)
  rw [sample_mid ⟨le_rfl, hp.le⟩] at hlim
  filter_upwards [hlim.eventually hs, (continuous_apply 0).continuousAt.eventually
    (isOpen_Ioo.mem_nhds (bounds_face hp))] with y hy hy0
  exact hy (fold_bounds hp hy0 i).1.1

theorem pre_strong (hx : x ∈ band G T) : Strong (pre G h) x := by
  by_cases h0 : x 0 ≠ 0
  · exact strongCd (H.pre_cd hx h0)
  obtain ⟨b, a, ha, he⟩ := SkyEst.cover_face (show x ∈ face T from ⟨hx.1, not_ne_iff.mp h0, hx.2.2⟩)
  have hm : x ∈ stereoDom b := he ▸ stereo_mem ..
  have hd := contDiffAt_toStereo (k := 3) hm
  have hs : Strong (localMetric b (pre G h)) (toStereo b x) := by
    rw [← he, toStereo_stereo]
    exact H.stereo_strong b ha
  have hp := (hs.comp (strongCd (hd.of_le (by decide)))).prodMk
    (strongCd (hd.jacmat le_rfl))
  have hpush := (strongCd (cd_pull contDiffAt_fst contDiffAt_snd)).comp hp
  have hs : Strong (pushMetric b (localMetric b (pre G h))) x :=
    by unfold pushMetric Coord.pullback; simp only [Function.comp_def] at hpush; exact hpush
  exact hs.congr (eventuallyEq_push_local _ hm).symm

omit H in
private theorem fill {F : ℝ → V 3 → Mat 4 4}
    (hf : TendsCAt 8 (𝓝[≠] 0) F (F 0) a) :
    TendsCAt 8 (𝓝 0) F (F 0) a := by
  have h0 : TendsCAt 8 (pure 0) F (F 0) a := by
    refine hf.contDiffAt.tendsCAt.congr ?_ .rfl
    filter_upwards [tendsto_fst.eventually (show ∀ᶠ r in pure (0 : ℝ), r=0 from rfl)] with p hp
    rw [hp]
  rw [← nhdsNE_sup_pure]
  refine ⟨hf.contDiffAt, fun hk hk' => ?_, fun k hk => ?_⟩
  · rw [Filter.sup_prod]
    exact eventually_sup.mpr ⟨hf.eventually_contDiffAt hk hk', h0.eventually_contDiffAt hk hk'⟩
  · rw [Filter.sup_prod]
    exact (hf.tendsto_jet k hk).sup (h0.tendsto_jet k hk)

private theorem sample_slice (b) (ha : InPatch T a) (i) :
    let F r a := localMetric b (hExt h) (sample G i (tx r a))
    TendsCAt 8 (𝓝 0) F (F 0) a := by
  have hp := H.sky.G_pos
  have ht : Tendsto (fold G i) (𝓝[≠] 0) (𝓝[>] 0) := by
    have hc := (cont_fold G i).continuousAt (x := 0) |>.tendsto
    rw [fold_mid ⟨le_rfl, hp.le⟩] at hc
    refine tendsto_nhdsWithin_iff.mpr ⟨hc.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (isOpen_Ioo.mem_nhds (bounds_face hp))] with r hr hr'
    exact (fold_bounds hp hr' i).2 hr
  have h₁ := H.sky.boundary_tends (k := 8) b ha
  rw [Nat.cast_ofNat] at h₁
  refine fill ((h₁.reindex ht).congr ?_ ?_)
  · filter_upwards [tendsto_fst.eventually (ht.eventually self_mem_nhdsWithin)] with ⟨r, a⟩ hr
    dsimp only [sample, Function.comp_apply]
    rw [tx_zero, sp_tx, localMetric_eq_iff, hExt_pos (show 0 < stereo b (tx (fold G i r) a) 0 from hr)]
  · filter_upwards [ha.eventually] with a ha
    rw [sample_mid (show (tx 0 a) 0 ∈ Icc 0 G from ⟨le_rfl, hp.le⟩),
      H.sky.at_face (k := 8) b ha]

private theorem stereo_slice (b) (ha : InPatch T a) :
    let F r a := localMetric b (pre G h) (tx r a)
    TendsCAt 8 (𝓝 0) F (F 0) a := by
  simp_rw [stereo_pre H.sky.G_pos, extend_sum H.sky.G_pos]
  exact TendsCAt.sum (fun i _ => (H.sample_slice b ha i).post
    (contDiffAt_id.const_smul (coeff i)))

private theorem tangential (hx : x ∈ face T) {v : V 4} (hv : v 0 = 0) :
    let P (y : V 4) (r : ℝ) := y+r • v
    let F y r := (P y r, pre G h (P y r))
    TendsCAt 8 (𝓝 x) F (F x) 0 := by
  intro P F
  have hp : TendsCAt 8 (𝓝 x) P (P x) 0 :=
    (tendsCAt_const tendsto_id).add
      (tendsCAt_id.smul (tendsCAt_const (c₀ := v) tendsto_const_nhds))
  have he : P x 0 = x := by simp [P]
  obtain ⟨b, a, ha, e⟩ := SkyEst.cover_face hx
  have hm : P x 0 ∈ stereoDom b := he.symm ▸ (e ▸ stereo_mem ..)
  have hd := contDiffAt_toStereo (k := 9) hm
  have ha' : InPatch T (sp (toStereo b (P x 0))) := by
    rwa [he, ← e, toStereo_stereo, sp_tx]
  have hslice : let L r a := localMetric b (pre G h) (tx r a)
                TendsCAt 8 (𝓝 (x 0)) L (L (x 0)) (sp (toStereo b (P x 0))) := by
    rw [hx.2.1]; exact H.stereo_slice b ha'
  have hu := (hp.post (hd.sp.of_le (by decide))).andThen
    (hslice.reindex ((continuous_apply _).continuousAt (x := x)))
  have hu' := (hu.prodMk (hp.post (hd.jacmat le_rfl))).post
    (cd_pull contDiffAt_fst contDiffAt_snd)

  have eq {y r} (hy : P y r ∈ stereoDom b) :
      pull (localMetric b (pre G h) (tx (y 0) (sp (toStereo b (P y r)))))
        (jacmat (toStereo b) (P y r)) = pre G h (P y r) := by
    rw [show y 0 = toStereo b (P y r) 0 by rw [toStereo_zero]; simp [P, hv], tx_sp]
    exact push_local _ hy
  have ev := (isOpen_stereoDom b).eventually_mem hm
  exact hp.prodMk (hu'.congr ((hp.tendsto.eventually ev).mono fun _ => eq)
    ((hp.contDiffAt.continuousAt.eventually ev).mono fun _ => eq))

theorem regular_can (hx : x ∈ band G T) (hc : Can x (pre G h x)) : Reg G h x := by
  have hs : Strong (fort G h).mat x :=
    (strongCd (hc.cd.of_le (by decide))).comp (f := fun y => (y, pre G h y))
      ((strongCd contDiffAt_id).prodMk (H.pre_strong hx))
  have hd (hne : x 0 ≠ 0) : ContDiffAt ℝ 2 (fort G h).mat x :=
    (hc.cd.of_le (by decide)).comp (f := fun y => (y, pre G h y)) (g := fun p => project p.1 p.2) x (contDiffAt_id.prodMk (H.pre_cd hx hne))
  refine ⟨hs, fun h => hd h.ne', fun i => ?_,
    hc.fix H.sky.G_pos _ rfl (fun i => H.dn (tile_sample H.sky.G_pos hx i))⟩
  rcases eq_or_ne (x 0) 0 with h0|hne
  · have ht := H.tangential (x := x) ⟨hx.1, h0, hx.2.2⟩
      (v := Pi.single i.succ 1) (by simp)
    exact mixed hs (ht.post (by simpa using hc.cd))
  · exact (hd hne).pd _ le_rfl

theorem can (hx : x ∈ tile G T) :
    ∀ᶠ p in 𝓝 (x, pre G h x), Can p.1 p.2 := by
  rw [pre_mid _ hx.2.1]
  exact can_dn (H.dn hx)

public theorem regular (hx : x ∈ tile G T) : ∀ᶠ y in 𝓝 x, Reg G h y := by
  have hx' := band_tile H.sky.G_pos hx
  filter_upwards [band_ev hx',
    (continuousAt_id.prodMk (H.pre_strong hx').cd.continuousAt).eventually (H.can hx)]
    with y hy hc using H.regular_can hy hc

end Rich
end

/-!
## Stability through the seams
-/
section

local notation "M" => V 4 → Mat 4 4

public structure Wave (k : ℕ) (G T : ℝ) (h : M) (g : ℕ → (M)) (C : ℝ) (ε : ℕ → ℝ) : Prop where
  high : 9 ≤ k
  base : Rich G T h C
  ev : ∀ᶠ n in atTop, Rich G T (g n) C
  cd {x} : x ∈ tile G T → 0 < x 0 → ContDiffAt ℝ k h x
  rate : Tendsto ε atTop (𝓝 0)
  output : ∀ᶠ n in atTop, ∃ D, FarOutput k true h (g n) (g n) G T (ε n) D

namespace Wave
variable {k : ℕ} {G T : ℝ} {h : M} {g : ℕ → (M)} {C : ℝ} {ε : ℕ → ℝ}
  (H : Wave k G T h g C ε) {x : V 4}

include H

attribute [local irreducible] jnorm

open SmoothBranching.Far.SkyChart

private theorem bound (b) :
    ∀ᶠ n in atTop, ∀ ⦃z : V 4⦄, InPatch T (sp z) → z 0 ∈ Icc 0 G →
      dist (localMetric b (hExt h) z) (localMetric b (hExt (g n)) z) ≤
        |ε n| * wt true T := by
  filter_upwards [H.output, H.ev] with n ho hr
  obtain ⟨_, ho⟩ := ho
  have hh := H.base.sky
  have hg := hr.sky
  suffices ∀ ⦃a Y⦄, InPatch T a → Y ∈ Icc 0 G →
      dist (localMetric b (hExt h) (tx Y a)) (localMetric b (hExt (g n)) (tx Y a)) ≤
        |ε n| * wt true T by
    intro z hz hy
    rw [←tx_sp z]
    exact this hz hy
  intro a Y ha hy
  have key {Y} (hy : Y ∈ Ioc 0 G) :
      dist (localMetric b h (tx Y a)) (localMetric b (g n) (tx Y a)) ≤
        |ε n| * wt true T := by
    rw [dist_comm, dist_eq_norm]
    refine (norm_le_cnorm k (localMetric b (g n) - localMetric b h)
      (z := tx Y a) hy.1).trans ((ho.error b _ hy ha.time (by rw [sp_tx]; exact ha.ang)).jet.trans
      (mul_le_mul (le_abs_self _) (wt_mono _ ha.time.le) (wt_pos ..).le (abs_nonneg _)))

  rcases hy.1.eq_or_lt with he|hp
  · subst Y
    rw [hh.at_face (k := 8) b ha, hg.at_face (k := 8) b ha]
    exact le_of_tendsto ((hh.boundary_lim (k := 8) b ha).dist
      (hg.boundary_lim (k := 8) b ha))
      ((hh.evt_height (k := 8)).mono fun _ hy => key ⟨hy.1, hy.2.le⟩)
  rw [hh.extension (k := 8) b ha, hg.extension (k := 8) b ha, ite_eq_left hp, ite_eq_left hp]
  exact key ⟨hp, hy.2⟩

variable {ι : Type*} {l : Filter ι} {n : ι → ℕ} {z : ι → V 4}

private theorem ext (hn : Tendsto n l atTop) (hx : x ∈ tile G T)
    (hc : Tendsto z l (𝓝 x)) (hz : ∀ᶠ i in l, z i ∈ tile G T) :
    Tendsto (fun i => hExt (g (n i)) (z i)) l (𝓝 (hExt h x)) := by
  obtain ⟨b, a, ha, e⟩ := SkyEst.cover hx.1 hx.2.2
  have hb : x ∈ stereoDom b := by rw [← e]; exact stereo_mem ..
  have hd := contDiffAt_toStereo (k := 2) hb
  have hw := hd.continuousAt.tendsto.comp hc
  have cont : ContinuousAt (hExt h) x := by
    rcases hx.2.1.1.eq_or_lt with he|hp
    · exact H.base.sky.cont_ext (k := 8) (by decide)
        ⟨hx.1, he.symm.trans_lt H.base.sky.G_pos, hx.2.2⟩
    exact ((H.base.positive hx hp).1.congr_of_eventuallyEq (hExt_germ h hp)).continuousAt
  have c : ContinuousAt (localMetric b (hExt h)) (toStereo b x) := by
    have ds := (contDiff_stereo (k := 2) b).contDiffAt (x := toStereo b x)
    have c : ContinuousAt (hExt h) (stereo b (toStereo b x)) := by rwa [stereo_toStereo hb]
    exact (c.tendsto.comp ds.continuousAt).pull (ds.jacmat (r := 1) le_rfl).continuousAt
  have ct : Tendsto (fun i => localMetric b (hExt (g (n i))) (toStereo b (z i))) l
      (𝓝 (localMetric b (hExt h) (toStereo b x))) := by
    have rate := (H.rate.abs.mul_const (wt true T)).comp hn
    rw [abs_zero, zero_mul] at rate
    refine (c.tendsto.comp hw).congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ rate)
    have ha' : InPatch T (sp (toStereo b x)) := by rwa [←e, toStereo_stereo, sp_tx]
    filter_upwards [hn.eventually (H.bound b), hz, (continuous_sp.continuousAt.tendsto.comp hw).eventually
      ha'.eventually] with i hi hz ha using hi ha hz.2.1
  rw [← push_local (hExt h) hb]
  refine (ct.pull ((hd.jacmat (r := 1) le_rfl).continuousAt.tendsto.comp hc)).congr' ?_
  filter_upwards [hc.eventually ((isOpen_stereoDom b).eventually_mem hb)] with i hi
  exact push_local _ hi

theorem family : SkyFamily 9 atTop g h G T C := by
  refine ⟨H.base.sky, H.ev.mono (fun _ => Rich.sky), ?_⟩
  intro b a Y hy ha
  have hx : stereo b (tx Y a) ∈ tile G T :=
    ⟨sp_stereo_ne_zero _ _, ⟨hy.1.le, hy.2.le⟩, by rw [t_stereo]; exact ha.time⟩
  have ht := H.ext tendsto_id hx tendsto_const_nhds (.of_forall fun _ => hx)
  simp_rw [hExt_pos (show 0 < stereo b (tx Y a) 0 from hy.1)] at ht
  exact ht.pull tendsto_const_nhds

private theorem jets (hn : Tendsto n l atTop) (hx : x ∈ tile G T) (hp : 0 < x 0)
    (hc : Tendsto z l (𝓝 x)) (hz : ∀ᶠ i in l, z i ∈ tile G T) :
    TendsJet 2 l (fun i => hExt (g (n i))) z (hExt h) x := by
  have hb := H.cd hx hp
  have hpos := ((continuous_apply _).continuousAt.tendsto.comp hc).eventually (lt_mem_nhds hp)
  suffices TendsJet k l (fun i => g (n i)) z h x from
    (this.of_le ((by decide : 2 ≤ 9).trans H.high)).congr
      (hpos.mono fun _ hi => (hExt_germ _ hi).symm) (hExt_germ _ hp).symm
  obtain ⟨A, hA, close⟩ := FarOutput.local_close k true hx.1 hp

  have ev : ∀ᶠ i in l,
      ContDiffAt ℝ k (g (n i)) (z i) ∧ ContDiffAt ℝ k h (z i) ∧
      jnorm k (g (n i) - h) (z i) ≤ A * ε (n i) := by
    filter_upwards [hz, hpos, hn.eventually H.output, hc.eventually close] with i hi hp ho hc
    obtain ⟨_, ho⟩ := ho
    have hy : z i 0 ∈ Ioc 0 G := ⟨hp, hi.2.1.2⟩
    exact ⟨(ho.vac _ hi.1 hy hi.2.2).cd.of_le (Nat.cast_le.mpr (by omega)),
      H.cd hi hp, hc ho hy hi.2.2 (H.cd hi hp)⟩
  refine ⟨hb, ev.mono (fun _ => And.left), fun j hj => ((hb.tendsJet hc).iter j hj).congr_dist ?_⟩
  have rate := (H.rate.const_mul A).comp hn
  rw [mul_zero] at rate
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ rate
  filter_upwards [ev] with i hi
  rw [dist_comm, dist_eq_norm, ← iteratedFDeriv_sub_apply
    (hi.1.of_le (Nat.cast_le.mpr hj)) (hi.2.1.of_le (Nat.cast_le.mpr hj))]
  exact (iteratedFDeriv_le_jnorm hj).trans hi.2.2

private theorem pre0 (hx : x ∈ band G T) :
    TendsCAt 0 atTop (fun n => pre G (g n)) (pre G h) x := by
  have hp := H.base.sky.G_pos
  have hw := band_ev hx
  refine .zero ?_ ?_ (hw.mono fun _ hy => (H.base.pre_strong hy).cd.continuousAt)
  · unfold pre
    simp_rw [extend_sum hp]
    exact tendsto_finsetSum _ fun i _ => (H.ext tendsto_fst (tile_sample hp hx i)
      ((cont_sample G i).continuousAt.tendsto.comp tendsto_snd)
      (tendsto_snd.eventually (hw.mono fun _ hy => tile_sample hp hy i))).const_smul _
  · filter_upwards [tendsto_fst.eventually H.ev, tendsto_snd.eventually hw] with p h hp
    exact (h.pre_strong hp).cd.continuousAt

private theorem pre2 (hx : x ∈ band G T) (hp : 0 < x 0) :
    TendsCAt 2 atTop (fun n => pre G (g n)) (pre G h) x := by
  have hG := H.base.sky.G_pos
  exact tendsExtend2 hG fun i => H.jets tendsto_fst (tile_sample hG hx i)
    (sample_pos hG hx hp.ne' i) ((cont_sample G i).continuousAt.tendsto.comp tendsto_snd)
    (tendsto_snd.eventually ((band_ev hx).mono fun _ hy => tile_sample hG hy i))

private theorem finish {j : ℕ∞ω} (hj : j ≤ 8) (hx : x ∈ tile G T)
    (ht : TendsCAt j atTop (fun n => pre G (g n)) (pre G h) x) :
    TendsCAt j atTop (fun n => (fort G (g n)).mat) (fort G h).mat x :=
  (tendsCAt_id.prodMk ht).post ((H.base.can hx).self_of_nhds.cd.of_le hj)

theorem tends0 (hx : x ∈ tile G T) :
    TendsCAt 0 atTop (fun n => (fort G (g n)).mat) (fort G h).mat x :=
  H.finish (by decide) hx (H.pre0 (band_tile H.base.sky.G_pos hx))

theorem tends2 (hx : x ∈ tile G T) (hp : 0 < x 0) :
    TendsCAt 2 atTop (fun n => (fort G (g n)).mat) (fort G h).mat x :=
  H.finish (by decide) hx (H.pre2 (band_tile H.base.sky.G_pos hx) hp)

public theorem regular (hx : x ∈ tile G T) :
    ∀ᶠ p in atTop ×ˢ 𝓝 x, Reg G (g p.1) p.2 := by
  have hb := band_tile H.base.sky.G_pos hx
  filter_upwards [tendsto_fst.eventually H.ev, tendsto_snd.eventually (band_ev hb),
    (tendsCAt_id.prodMk (H.pre0 hb)).tendsto.eventually (H.base.can hx)] with p h hp hc
  exact h.regular_can hp hc

end Wave
end

/-!
## The fortified far box
-/
section

open SmoothBranching.Middle SmoothBranching.Far.SkyChart

local notation "Field4" => (V 4 → Mat 4 4)
local notation "S" => sph 2

attribute [local irreducible] CdWithinAt

private def pos (h : Field4) (b : Bool) (q : ℝ × V 2) :=
  cut h q.1 ((sph.stereo b).symm q.2)

theorem face_eq (h : Field4) (p : ℝ × sph 2) :
    facePos h p = Real.exp (-p.1) • sph.incl (angle h p) := by
  simp [facePos, skyCart, logTime_optical, cart]

private theorem box_face (B : Middle.Base) (h seeds s) :
    (fortified B h seeds).face s = cut h s := by
  funext θ
  change tx 0 (facePos h _) = _
  rw [face_eq]
  rfl

private theorem box_pos (B : Middle.Base) (h seeds b) :
    (fortified B h seeds).pos b = pos h b := by
  funext q; rw [Box.pos, box_face, pos]

private def inv (h : Field4) (x : V 4) := backAngle h (t x, direction x)

variable {G T C : ℝ} {h : Field4} (H : Rich G T h C) {x : V 4}
  {s : ℝ} (b : Bool) {q : ℝ × V 2}

include H

namespace Rich

private theorem left (hs : s < T) (θ) : inv h (cut h s θ) = θ := by
  rw [inv, cut, t_cart, direction_cart, H.sky3.backAngle_angle θ hs]

private theorem charts {last} (hl : last < T) (hs : s ≤ last) :
    BijOn (cut h s) univ {x | x ∈ core G last ∧ x 0 = 0 ∧ t x = s} := by
  have hs' := hs.trans_lt hl
  refine ⟨?_, Function.Injective.injOn (Function.LeftInverse.injective (H.left hs')), ?_⟩
  · intro θ _
    have ht : t (cut h s θ) = s := t_cart ..
    exact ⟨⟨sp_cart_ne _ _ _, ⟨le_rfl, H.sky.G_pos.le⟩, ht.trans_le hs⟩, rfl, ht⟩
  · rintro x ⟨hx, h0, rfl⟩
    refine ⟨inv h x, mem_univ _, ?_⟩
    rw [cut, inv, H.sky3.angle_backAngle _ hs', ← h0, cart_direction hx.1]

private theorem pos_cd (hq : q.1 < T) : ContDiffAt ℝ 2 (pos h b) q := by
  apply (cdAt_iff_contDiffAt (line ×ᵐ flat 2) (flat 4)).mp
  exact cd_cart cdAt_const (cdAt_fst (reg_line _))
    (postCd (cd_to_param b q.1 q.2) (H.sky3.cd_angle hq))

private theorem pos_rank (hq : q.1 < T) : Function.Injective (fderiv ℝ (pos h b) q) := by
  let u (x : V 4) := (t x, sph.stereo b (inv h x))
  have hx : sp (pos h b q) ≠ 0 := sp_cart_ne _ _ _
  have ht : t (pos h b q) < T := (t_cart ..).trans_lt hq

  have hm (y : V 2) : y ∈ (sph.stereo b).target := by rw [sph.stereo_target]; exact mem_univ _
  have hs : inv h (pos h b q) ∈ (sph.stereo b).source := by
    rw [pos, H.left hq]; exact (sph.stereo b).map_target (hm _)
  have hu : ContDiffAt ℝ 2 u (pos h b q) := by
    have hd : CdAt (flat 4) line 2 t (pos h b q) :=
      (cdAt_iff_contDiffAt (flat 4) line).mpr (contDiffAt_t hx)
    have hi : CdAt (flat 4) S 2 (inv h) (pos h b q) :=
      postCd (hd.prodMk (cd_direction hx)) (H.sky3.cd_backAngle ht)
    exact (cdAt_iff_contDiffAt (flat 4) (line ×ᵐ flat 2)).mp
      (hd.prodMk (postCd hi ((sph.isChart b 2).cdAt hs)))
  have e : u ∘ pos h b =ᶠ[𝓝 q] id := by
    filter_upwards [continuousAt_fst.eventually (gt_mem_nhds hq)] with q hq
    dsimp only [Function.comp_apply, u]
    rw [pos, H.left hq, (sph.stereo b).right_inv (hm _), cut, t_cart]
    rfl
  refine Function.LeftInverse.injective (g := fderiv ℝ u (pos h b q)) (fun v => ?_)
  rw [← ContinuousLinearMap.comp_apply, ← fderiv_comp q (hu.differentiableAt (by decide))
    ((H.pos_cd b hq).differentiableAt (by decide)), e.fderiv_eq, fderiv_id]
  rfl

private theorem gen (hq : q.1 < T) :
    ∃ c > 0, ∀ w, bil ((fort G h).mat (pos h b q)) (fderiv ℝ (pos h b) q (1, 0)) w = c * w 0 := by
  let x := pos h b q
  have h0 : x 0 = 0 := rfl
  have hx : x ∈ tile G T :=
    tile_face H.sky.G_pos ⟨sp_cart_ne _ _ _, h0, (t_cart ..).trans_lt hq⟩
  have he : (fort G h).mat x = hExt h x := congrArg Cone.g (H.agree hx)
  have ht : HasDerivAt (fun s => pos h b (s, q.2)) (N (hExt h x) x) q.1 :=
    H.sky3.dt_cut hq ((sph.stereo b).symm q.2)
  have e : fderiv ℝ (pos h b) q (1, 0) = N (hExt h x) x := by
    have hc : HasDerivAt (fun s => (s, q.2)) (1, 0) q.1 :=
      (hasDerivAt_id _).prodMk (hasDerivAt_const ..)
    have hd := ((H.pos_cd b hq).differentiableAt (by decide)).hasFDerivAt
    exact (hd.comp_hasDerivAt (l := pos h b) q.1 hc).unique ht
  refine ⟨_, (H.dn hx).lapse_pos, fun w => ?_⟩
  change bil ((fort G h).mat x) _ _ = _
  rw [he, e, (H.dn hx).bil_N, h0, zero_mul, add_zero]

end Rich

omit H
variable {B : Middle.Base}

private theorem domain (hx : ∀ᶠ y in 𝓝 x, Reg B.G h y) (seeds) :
    x ∈ (fortified B h seeds).domain :=
  mem_interior_iff_mem_nhds.mpr (hx.mono fun _ hy =>
    show (fortified B h seeds).RegularAt _ from
      ⟨hy.strong.cd, hy.cd, hy.tang, hy.dn, rfl⟩)

theorem Rich.good (H : Rich B.G T h C) (hl : B.last < T) : FortGood B h where
  agree := fun _ hx => H.agree (tile_core hl hx)
  regular seeds := {
    G_pos := H.sky.G_pos
    through := fun _ hx => domain (H.regular (tile_core hl hx)) seeds
    pos_cd b q hq := by rw [box_pos]; exact H.pos_cd b (hq.trans_lt hl)
    pos_rank b q hq := by rw [box_pos]; exact H.pos_rank b (hq.trans_lt hl)
    gen b q hq := by rw [box_pos]; exact H.gen b (hq.trans_lt hl)
    charts s hs := by rw [box_face]; exact H.charts hl hs
  }

theorem Wave.label {k} {g} {ε} (H : Wave k G T h g C ε)
    {p : ℝ × sph 2} (hp : p.1 < T) :
    Tendsto (fun q => facePos (g q.1) q.2) (atTop ×ˢ 𝓝 p) (𝓝 (facePos h p)) := by
  have ht := (H.family.angle_tends (k := 8) (by decide) hp).tendsto
  simp_rw [face_eq]
  exact (((continuousAt_fst (p := p)).neg.rexp).tendsto.comp tendsto_snd).smul
    ((sph.cd_incl 1 _).continuousAt.tendsto.comp ht)

public theorem makeRun [Deck] [Fars] {k ε}
    (H : Wave k Deck.ref.G T Deck.ref.h Fars.h C ε) (hl : Deck.ref.last < T) :
    FortRun where
  good := H.ev.mono fun _ h => h.good hl
  tends _ hx := H.tends0 (tile_core hl hx)
  phys _ hx := H.tends2 (tile_core hl hx.1) hx.2
  domain {x} hx := by
    obtain ⟨_, ha, _, hb, h⟩ := eventually_prod_iff.mp (H.regular (tile_core hl hx))
    filter_upwards [tendsto_fst.eventually ha, tendsto_snd.eventually hb.eventually_nhds]
      with ⟨n, y⟩ hn hy
    exact domain (hy.mono fun _ hz => h hn hz)
  face hp := H.label (hp.trans_lt hl)

public theorem makeRef [Deck] {k : ℕ} {Y T' : ℝ}
    (H : Rich Deck.ref.G T Deck.ref.h C)
    (hr : Far.Ref k Deck.ref.h Y T')
    (hy : 0 < Y) (ht : T ≤ T') (hl : Deck.ref.last < T) : FortRef where
  good := H.good hl
  face {p} hp := by
    rw [face_eq, H.sky3.angle_eq _ (hp.trans_lt hl)]
    intro b a ha
    obtain ⟨_, _, hb⟩ := hr.bounds
    have ht := ha.time.trans_le ht
    have hd := cd_localMetric (z := tx 0 a) (b := b)
      (hr.cd _ (sp_stereo_ne_zero _ _) ⟨le_rfl, hy⟩ (by rw [t_stereo]; exact ht))
    have hc : Tendsto (fun y => tx y a) (𝓝[>] 0) (𝓝 (tx 0 a)) :=
      (continuousAt_id.tx continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
    have e := tendsto_nhds_unique (H.sky.boundary_lim (k := 8) b ha)
      (hd.continuousAt.tendsto.comp hc)
    rw [shift, Function.comp_apply, e]
    exact (hb b _ ⟨le_rfl, hy⟩ ht (by rw [sp_tx]; exact ha.ang.trans (by norm_num))).shift rfl

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut.Fort
