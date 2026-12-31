module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameESU
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APISite
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APITieBeam
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APISlotsCuts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APITieResponse
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APITieCurrent
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIMirrorOK
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.PastSoftCapsGeoStageDuo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BaseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsLocalGeo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Ray.RootAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APIDiagOptics

/-!
# Optics of current and response

Exact formulas for either the actual background or the empty one.
See `Optics` and `OpticsAPI`. We also prepare Lipschitz estimates
on the ray and current symbols at points of the cone.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.RayPrice

set_option autoImplicit false
noncomputable section

open scoped Extensions.Matrix SmoothAt Ultra.Grow

set_option genSizeOf false
set_option genInjectivity false

open Micro Ultra RM Years Action Matrix Set Filter MeasureTheory
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ## Ray symbols

On unit spatial directions, at solders near the identity.
-/

open WGeo.Ray

def coneData [TieSym] (z : Mat 4 4 × V 3) : V 4 × V 4 × (Ix.a → ℂ) :=
  let g := solderMetric z.1
  let n := rootRay g .pos z.2
  (rootCov g .pos z.2, n, jLow z.1 n)

section
variable [TieSym]

lemma cd_coneData [KitSym] [TieSymOK] (a : S2) :
    ContDiffAt ℝ ∞ coneData (1, a.val) := by
  let x := ((1 : Mat 4 4), a.val)
  let g (z : Mat 4 4 × V 3) := solderMetric z.1
  let n (z : Mat 4 4 × V 3) := rootRay (g z) .pos z.2
  have h : RootOpen (g x) := by simpa [x, g, solderMetric] using eta_reg.base
  have ha : x.2 ≠ 0 := sph.incl_ne_zero a
  have hne : space (g x *ᵥ n x) ≠ 0 := by
    rw [show n x = _ from rootRay_eq .., mulVec_smul, h.lower_rootVec]
    change (rootVec (g x) .pos x.2 0)⁻¹ • space (rootCov (g x) .pos x.2) ≠ 0
    rw [space_rootCov]
    exact smul_ne_zero (inv_ne_zero (h.time_ne _ ha)) ha
  have hg : ContDiffAt ℝ ∞ g x := by unfold g solderMetric; smooth_at
  have hn : ContDiffAt ℝ ∞ n x := h.cd_rootRay .pos hg contDiffAt_snd ha
  refine (h.cd_rootCov .pos hg contDiffAt_snd ha).prodMk (hn.prodMk ?_)
  simp only [TieSymOK.jLow_eq]
  change ContDiffAt ℝ ∞ (fun z =>
      (rad (space (g z *ᵥ n z)))⁻¹ • probe z.1 (n z) (n z)) x
  unfold probe CEFE.mdot CEFE.dot CEFE.tail
  smooth_at
  · exact contDiffAt_rad hne
  · exact cd_space contDiffAt_id
  · exact (rad_pos_iff.mpr hne).ne'
  · exact Complex.ofRealCLM.contDiff.contDiffAt
  · unfold CEFE.sum3
    smooth_at

end

/-! ### Smooth data on compact sets -/

section

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F]
  {f : E → F} {x y : Hy E}

def Tame (f : E → F) (x : Hy E) : Prop :=
  ∃ a : E, Ultra.Near (𝓝 a) x ∧ ContDiffAt ℝ ∞ f a

lemma near_bound {G : Type} [NormedAddCommGroup G]
    {x : Hy G} {a : G} (h : Ultra.Near (𝓝 a) x) :
    ‖x‖ ≲ 1 := by
  obtain ⟨c, hc⟩ := h.bounded
  ugrow [hc]

lemma Tame.cd (h : Tame f x) : Ev (ContDiffAt ℝ 1 f x) := by
  obtain ⟨_, ha, h⟩ := h
  exact ha.ev ((h.of_le (by simp)).eventually (by simp))

lemma Tame.size (h : Tame f x) : ‖f x‖ ≲ 1 := by
  obtain ⟨_, ha, h⟩ := h
  exact near_bound (ha.map h.continuousAt)

lemma Tame.fderiv_size (h : Tame f x) : ‖fderiv ℝ f x‖ ≲ 1 := by
  obtain ⟨_, ha, h⟩ := h
  exact near_bound (ha.map (h.continuousAt_fderiv (by simp)))

lemma Tame.lip (hx : Tame f x) (hy : Tame f y) :
    dist (f x) (f y) ≲ dist x y := by
  by_cases h : dist x y ≺ 1
  · obtain ⟨_, ha, hx⟩ := hx
    obtain ⟨K, s, hs, hK⟩ := (hx.of_le (by simp)).exists_lipschitzOnWith
    have hb := ha.trans_dist (near_zero_iff.mpr h)
    have : Ev (dist (f x) (f y) ≤ K * dist x y) := by
      filter_upwards [ha.mem hs, hb.mem hs] with _ ha hb
      exact hK.dist_le_mul _ ha _ hb
    vgrow [this]
  · vgrow [h, hx.size, hy.size]

end

lemma cone_tame [TieSym] [KitSym] [TieSymOK]
    {e : Hy (Mat 4 4)} (he : ‖e - 1‖ ≺ 1) (a : Hy S2) :
    Tame coneData (e, a.val) := by
  obtain ⟨a', ha⟩ := exists_near_of_compactSpace a
  exact ⟨_, (near_nhds_iff.mpr (by simpa [dist_eq_norm])).prodMk
    (ha.map continuous_subtype_val.continuousAt), cd_coneData a'⟩

/-! ## Turns -/

def Faced (b : RayBG) : Prop :=
  ∀ y : ESU, b.solder y = turnSolder y.2 (b.solder (ESU.mirror y))

section
variable [ReflectionAPI] {e : Event}

lemma turn_cont (e : Event) : Continuous e.turn := by
  unfold Event.turn
  split_ifs
  · exact (ReflectionAPI.map_smooth .wall).continuous
  · exact continuous_id

lemma turnAngle_eq (hf : e.flip = true) (y : ESU) (a : S2) :
    (e.turnAngle y a).val = Reflection.rot y.2 *ᵥ a.val := by
  have h : (Reflection.rot y.2 *ᵥ a.val) ⬝ᵥ (Reflection.rot y.2 *ᵥ a.val) = 1 := by
    nth_rw 1 [← vecMul_transpose]
    rw [← dotProduct_mulVec, mulVec_mulVec, ReflectionAPI.rot_orth, one_mulVec, a.property]
  rw [Event.turnAngle, ite_eq_left hf]
  exact congrArg Subtype.val (sph.toSph_incl (n := 2) ⟨_, h⟩)

lemma turnAngle_cont (e : Event) : Continuous (Function.uncurry e.turnAngle) := by
  by_cases hf : e.flip = true
  · apply continuous_induced_rng.mpr
    simp only [Function.comp_def, Function.uncurry, turnAngle_eq hf]
    exact (ReflectionAPI.rot_smooth.continuous.comp
      continuous_fst.snd).matrix_mulVec continuous_snd.subtype_val
  · unfold Function.uncurry Event.turnAngle
    simp only [ite_eq_right hf]
    exact continuous_snd

lemma Faced.map {b : RayBG} (h : Faced b) (y : ESU) :
    b.solder (ESU.mirror y) =
      Reflection.rot4 y.2 * b.solder y * (Reflection.rot4 y.2)ᵀ := by
  rw [h y, turnSolder, ← mul_assoc, ← mul_assoc, ReflectionAPI.rot4_orth',
    one_mul, mul_assoc, ReflectionAPI.rot4_orth', mul_one]

variable [CovarianceAPI] {b : RayBG}

lemma Faced.metric (h : Faced b) (y : ESU) :
    b.metric (ESU.mirror y) =
      Reflection.rot4 y.2 * b.metric y * (Reflection.rot4 y.2)ᵀ := by
  rw [RayBG.metric, RayBG.metric, h y, CovarianceAPI.metric_turn, turnSolder,
    ← mul_assoc, ← mul_assoc, ReflectionAPI.rot4_orth', one_mul, mul_assoc,
    ReflectionAPI.rot4_orth', mul_one]

lemma Faced.cov (h : Faced b) (hf : e.flip = true) (y : ESU) (a : S2) :
    b.cov (ESU.mirror y) (e.turnAngle y a) = Reflection.rot4 y.2 *ᵥ b.cov y a := by
  rw [RayBG.cov, RayBG.cov, turnAngle_eq hf, h.metric, rootCov_rot _ _
    (ReflectionAPI.rot4_orth _) (ESU.spatialBlock_mulVec_vecT _)]

lemma Faced.dir (h : Faced b)
    (hf : e.flip = true) (y : ESU) (a : S2) :
    b.dir y a = turnLeg y.2 (b.dir (ESU.mirror y) (e.turnAngle y a)) := by
  rw [RayBG.dir, turnLeg, RayBG.dir, turnAngle_eq hf, h.metric, rootRay_rot _ _
    (ReflectionAPI.rot4_orth _) (ESU.spatialBlock_mulVec_vecT _),
    mulVec_mulVec, ReflectionAPI.rot4_orth, one_mulVec]

end

/-! ## Background -/

structure Backdrop [HPeriod] (b : Hy RayBG) : Prop where
  faced : Ev (Faced b)
  per : Ev (Per b.solder)
  cont : Ev (Continuous b.solder)
  tiny (y : Hy ESU) : ‖b.solder y - 1‖ ≺ 1

section

variable [Request] [Design] [Scene]

lemma kit_tiny : kitSize ≺ 1 := by unfold kitSize; price []

variable [Stage] [StageCost]

lemma per_both : Ev (Per (bothSolder pump)) := by
  filter_upwards [(StageCost.solder true).per, (StageCost.solder false).per]
    with _ hp hn y
  rcases le_or_gt 0 (ESU.z y) with hy|hy
  · rw [← splitSolder_eq (b := true) hy, ← splitSolder_eq
      (b := true) (p := ESU.shift _ _) hy]
    exact sub_left_inj.mp (hp y)
  · rw [← splitSolder_eq (b := false) hy, ← splitSolder_eq
      (b := false) (p := ESU.shift _ _) hy]
    exact sub_left_inj.mp (hn y)

variable [ReflectionAPI] [Kit]

lemma faced_actual : Ev (Faced .actual) := by
  filter_upwards [StageCost.solder_match, StageCost.solder_map] with _ hm hr y
  have neg (p : ESU) (h : ESU.z p ≤ 0) : splitSolder false p = bothSolder pump p := by
    rcases h.lt_or_eq with h|h
    · exact splitSolder_eq h
    · rw [← splitSolder_eq (b := true) h.ge]
      exact (hm [] (by simp) _ h).symm
  let p := Reflection.wall.map y
  let R := Reflection.rot4 y.2
  have hp : ESU.z p = -ESU.z y := (ReflectionAPI.map_z .wall y).trans (neg_one_mul _)
  have h : bothSolder pump p = R * bothSolder pump y * Rᵀ := by
    rcases le_total 0 (ESU.z y) with hy|hy
    · rw [← splitSolder_eq (b := true) (p := y) hy,
          ← neg _ (by rw [hp]; exact neg_nonpos.mpr hy)]
      exact hr .wall true y
    · rw [← neg _ hy, ← splitSolder_eq (b := true)
        (show 0 ≤ ESU.z p by rw [hp]; exact neg_nonneg.mpr hy)]
      exact hr .wall false y
  change bothSolder pump y = Rᵀ * bothSolder pump p * R
  rw [h, ← mul_assoc, ← mul_assoc, ReflectionAPI.rot4_orth,
    one_mul, mul_assoc, ReflectionAPI.rot4_orth, mul_one]

lemma backdrop_actual [StageDuo] : Backdrop .actual where
  faced := faced_actual
  per := per_both
  cont := StageDuo.cm.mono fun h => h.continuous
  tiny y := by
    have : Ev (‖RayBG.actual.solder y - 1‖ ≤ kitSize) :=
      StageDuo.bound.mono fun h => h [] (by simp) y
    ugrow [this, kit_tiny]

end

lemma backdrop_clear [ReflectionAPI] [HPeriod] [RawKit] : Backdrop .clear where
  faced := .of_forall fun y => by
    change 1 = _ᵀ * (1 : Mat 4 4) * _
    rw [mul_one, ReflectionAPI.rot4_orth]
  per := .of_forall fun _ => rfl
  cont := .of_forall continuous_const
  tiny y := by
    change ‖(1 : Mat 4 4) - 1‖ ≺ 1
    simp only [sub_self, norm_zero]
    ugrow []

lemma aperture_scales {e : Hy Event} (hk : Ev (1 ≤ e.k)) (hR : Ev (0 < e.tile.R))
    (h : Ev (e.tile.R ≤ 1)) : CapScales e.k (e.tile.aperture e.k) := by
  unfold Tile.aperture
  constructor
  · exact hk.mono fun h => zero_lt_one.trans_le h
  · ugrow [hk, hR]
  · filter_upwards [hk, hR] with _ hk hR
    exact Real.rpow_le_one_of_one_le_of_nonpos
      (le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans hk) hR.le)) (by norm_num)
  · ugrow [hk, hR, h]

/-! ## Exact lens data for an event -/

structure Lens [Period] [TieSym] (e : Event) (b : RayBG) : Prop where
  face : Faced b
  per : Per b.solder
  j_cont : Continuous fun z : ESU × S2 => jLow (b.solder z.1) (b.dir z.1 z.2)
  reach_real (x y a) :
    star (b.reach e.tile e.k x y a) = b.reach e.tile e.k x y a
  reach_cont :
    Continuous fun z : ESU × ESU × S2 => b.reach e.tile e.k z.1 z.2.1 z.2.2

lemma cov_ne (b : RayBG) (y : ESU) (a : S2) : b.cov y a ≠ 0 := by
  intro h
  apply sph.incl_ne_zero a
  change a.val = 0
  rw [← space_rootCov (G := b.metric y) (s := .pos) (ξ := a.val), ← RayBG.cov, h]
  rfl

section

variable [Request] [Design] [Scene] [Stage] [KitSym] [TieSym]
  [TieSymOK] [BeamAPI] [PhysicalBeamAPI]

lemma Backdrop.lens {b : Hy RayBG} (hb : Backdrop b)
    {e : Hy Event} (h : CapScales e.k (e.tile.aperture e.k)) :
    Ev (Lens e b) := by
  have cd : Ev (∀ (y : ESU) (a : S2),
      ContinuousAt coneData (b.solder y, a.val)) := by
    refine ev_forall.mpr fun y => ev_forall.mpr fun a => ?_
    exact (cone_tame (hb.tiny y) a).cd.mono fun h => h.continuousAt
  have bridge : Ev (∀ (x y : ESU) (a : S2),
      ContinuousAt (liftBridge e.tile e.k)
        ((x.1, x.2.val), (y.1, y.2.val), b.solder y, b.cov y a)) := by
    refine ev_forall.mpr fun x => ev_forall.mpr fun y => ev_forall.mpr fun a => ?_
    filter_upwards [PhysicalBeamAPI.bridge_smooth _ h (hb.tiny y)] with _ h
    exact (h _ _ _ (cov_ne b y a)).continuousAt
  have real : Ev (∀ (x y : ESU) (a : S2),
      star (b.reach e.tile e.k x y a) = b.reach e.tile e.k x y a) := by
    refine ev_forall.mpr fun x => ev_forall.mpr fun y => ev_forall.mpr fun a => ?_
    filter_upwards [BeamAPI.symmetry (hb.tiny y), h.a_pos, h.a_le] with _ hs hp hl
    rw [RayBG.reach, BeamAPI.bridge_eq, star_smul, star_trivial,
      ((hs _ _ _ _ (1 : ℝ) ⟨hp, hl⟩ _ 0).1 _ (cov_ne b y a)).1]
  filter_upwards [hb.faced, hb.per, hb.cont, cd, bridge, real] with _ hf hp hc hd hb hr
  have cone : Continuous fun z : ESU × S2 => coneData (b.solder z.1, z.2.val) :=
    continuous_iff_continuousAt.mpr fun z =>
      (hd _ _).comp (x := z) (f := fun z : ESU × S2 => (b.solder z.1, z.2.val))
        (((hc.comp continuous_fst).prodMk continuous_snd.subtype_val).continuousAt)
  refine ⟨hf, hp, cone.snd.snd, hr, ?_⟩
  let incl (x : ESU) := (x.1, x.2.val)
  have hi : Continuous incl :=
    continuous_fst.prodMk continuous_snd.subtype_val
  let Z (z : ESU × ESU × S2) :=
    (incl z.1, incl z.2.1, b.solder z.2.1, b.cov z.2.1 z.2.2)
  have hZ : Continuous Z :=
    (hi.comp continuous_fst).prodMk ((hi.comp continuous_snd.fst).prodMk
      ((hc.comp continuous_snd.fst).prodMk (cone.fst.comp continuous_snd)))
  have hl : Continuous (liftBridge e.tile e.k ∘ Z) :=
    continuous_iff_continuousAt.mpr fun z => (hb _ _ _).comp (x := z) (f := Z) hZ.continuousAt
  apply hl.congr
  intro z
  have hsp (x : ESU) : sph.toSph x.2.val = x.2 := sph.toSph_incl x.2
  simp only [Function.comp_apply, liftBridge, Z, incl, hsp]
  rfl

end

/-! ## Spectral algebra -/

open scoped ComplexConjugate

section

variable {I : Type} [Swap I]

lemma cbra_fin_comm [BaseAPI] {x : CField I} (hx : FinSupp x) (y) :
    cbra x y = cbra y x := by
  simp only [cbra, cbar]
  rw [← conj_pair x _, ← cbarSigned.pair_bar, Signed.bar_bar]
  exact (hx.star.mul_right _).summable

/-- Bilinear pairing against a fixed field. -/
def leftPair (y : CField I) : CField I →ₗ[ℂ] ℂ where
  toFun x := cbra x y
  map_add' x z := by simp only [cbra, map_add, pair_add_left]
  map_smul' c x := by rw [cbra, map_smulₛₗ, pair_smul_left, starRingEnd_self_apply]; rfl

lemma cbra_real_smul (x y : CField I) (c : ℝ) :
    cbra (c • x) y = c • cbra x y := by
  rw [← Complex.coe_smul, ← Complex.coe_smul]
  exact (leftPair y).map_smul (c : ℂ) x

lemma bar_real_smul (x : CField I) (c : ℝ) :
    cbar (c • x) = c • cbar x := by
  rw [← Complex.coe_smul, map_smulₛₗ, Complex.conj_ofReal, Complex.coe_smul]

lemma continuous_of_pair [BaseAPI] {X : Type} [TopologicalSpace X] {f : X → CField I}
    (hf : ∀ x, FinSupp (f x))
    (h : ∀ v, Continuous (fun x => cbra (f x) v)) : Continuous f :=
  continuous_pi fun i => (h (cbar (Micro.unit i))).congr fun x => by
    rw [cbra_fin_comm (hf _), cbra, cbar_cbar, pair_unit_left]

end

section
variable [MirrorOK] (e : Event)

lemma turn_finite {v} (h : FinSupp v) : FinSupp (e.turnRaw v) := by
  unfold Event.turnRaw
  split
  · exact (MirrorOK.state.colFin _).ap h
  · exact h

lemma turn_bar (v : RawField) :
    cbar (e.turnRaw v) = e.turnRaw (cbar v) := by
  unfold Event.turnRaw
  split
  · exact MirrorOK.state.cbar_ap _ _
  · rfl

lemma turn_turn (v) : e.turnRaw (e.turnRaw v) = v := by
  unfold Event.turnRaw
  split
  · exact MirrorOK.state.inv _ _
  · rfl

lemma turn_cut [Period] [CutAPI] {k : ℝ} (hk : 1 ≤ k) (v) :
    e.turnRaw (cut k v) = cut k (e.turnRaw v) := by
  unfold Event.turnRaw
  split
  · rw [← (MirrorOK.state.rowFin _).mul_ap, ← (cut_laws hk).mirror,
      (cut_laws hk).rowFin.mul_ap]
  · rfl

lemma turn_cbra {v} (h : FinSupp (cbar v)) (x) :
    cbra (e.turnRaw v) x = cbra v (e.turnRaw x) := by
  rw [cbra, turn_bar, cbra]
  unfold Event.turnRaw
  split
  · rw [MatOp.pair_finSupp h, MirrorOK.state.dag]
  · rfl

end

lemma state_bar (v : RawField) : cbar v = barOp v := by
  funext p
  rw [cbar_apply]
  rfl

lemma state_pair [BaseAPI] [Period] {v w : RawField} {f g}
    (hf : CRep v f) (hg : CRep w g) :
    cbra v w = ∫ x, f x ⬝ᵥ g x ∂cylVol := by
  rw [cbra, state_bar, hf.bar.pair_eq hg]
  simp only [star_star]

lemma continuous_cyl_integral [Period] {X E : Type} [TopologicalSpace X]
    [FirstCountableTopology X] [LocallyCompactSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X → ESU → E}
    (hf : Continuous (Function.uncurry f)) :
    Continuous (fun x => ∫ p, f x p ∂cylVol) := by
  have h : ∀ᵐ t ∂timeVol, t ∈ Ioc 0 Period.len := ae_restrict_mem measurableSet_Ioc
  have ha : ∀ᵐ p ∂cylVol, p ∈ Icc 0 Period.len ×ˢ univ :=
    (Measure.quasiMeasurePreserving_fst.ae h).mono fun p hp => ⟨Ioc_subset_Icc_self hp, trivial⟩
  rw [← Measure.restrict_eq_self_of_ae_mem ha]
  exact continuous_parametric_integral_of_continuous hf (isCompact_Icc.prod isCompact_univ)

/-! ## The unweighted response -/

section

variable [Period] [TieSym]

lemma echo_cut (e : Event) (b : RayBG) (y a) :
    b.echo e.tile e.k y a = cut e.k (coeff (fun x => b.reach e.tile e.k x y a)) :=
  rfl

lemma echo_finite [CutAPI] {e : Event} (hk : 1 ≤ e.k) (b : RayBG) (y a) :
    FinSupp (b.echo e.tile e.k y a) :=
  (cut_laws hk).finite.ap _

variable [BeamAPI] [LocalGeoAPI]

omit [TieSym] [BeamAPI] in
lemma per_curtain (s : Tile) : Per s.curtain :=
  s.chart.per_pushFn _ _

lemma reach_per (e : Event) (b : RayBG) :
    Per (b.reach e.tile e.k) := by
  intro x
  funext y a
  rw [RayBG.reach, RayBG.reach, BeamAPI.bridge_eq, BeamAPI.bridge_eq,
    per_curtain, Patch.per_focus]

namespace Lens

variable {e : Event} {b : RayBG} (h : Lens e b)
include h

lemma reach_per_right (x) : Per (b.reach e.tile e.k x) := by
  intro y
  funext a
  simp only [RayBG.reach, BeamAPI.bridge_eq, RayBG.cov, RayBG.metric]
  rw [h.per, per_curtain, Patch.per_focus]; rfl

lemma echo_per : Per (b.echo e.tile e.k) := by
  intro y
  funext a
  rw [echo_cut, echo_cut]
  exact congrArg _ (congrArg _ (funext fun x => congrFun (h.reach_per_right x y) a))

variable [BaseAPI] [CutAPI]

omit [BeamAPI] [LocalGeoAPI] in
lemma echo_real (hk : 1 ≤ e.k) (y a) :
    cbar (b.echo e.tile e.k y a) = b.echo e.tile e.k y a := by
  rw [echo_cut, ← (cut_laws hk).bar_ap, state_bar, barOp_coeff]
  simp only [h.reach_real]

lemma echo_test (hk : 1 ≤ e.k) (y a v) :
    cbra (b.echo e.tile e.k y a) v =
      ∫ x, b.reach e.tile e.k x y a ⬝ᵥ toFn (cut e.k v) x ∂cylVol := by
  rw [echo_cut, (cut_laws hk).cbra]
  exact state_pair
    (.of_continuous (fun x => congrFun (congrFun (reach_per e b x) y) a)
      (h.reach_cont.comp (continuous_id.prodMk (continuous_const (y := (y, a))))))
    (.to_fn (((cut_laws hk).finite.ap _).fits _))

lemma echo_pair_cont (hk : 1 ≤ e.k) (v) :
    Continuous fun z : ESU × S2 => cbra (b.echo e.tile e.k z.1 z.2) v := by
  simp only [h.echo_test hk]
  apply continuous_cyl_integral
  exact (h.reach_cont.comp continuous_swap).dotProduct
    ((cm_toFn_fin ((cut_laws hk).finite.ap _)).continuous.comp continuous_snd)

lemma echo_cont (hk : 1 ≤ e.k) :
    Continuous (Function.uncurry (b.echo e.tile e.k)) :=
  continuous_of_pair (fun _ => echo_finite hk b _ _) (h.echo_pair_cont hk)

end Lens
end

/-! ## The unweighted current -/

section
variable [Period] [RawKit]

lemma conn_fits [RawStation] [StationAPI] {v} (hv : FinSupp v) (s : ℝ) :
    Fits (full s) (projectConn v) :=
  (RawStation.conn.maps s).ap (hv.fits _)

variable [TieSym] {e : Event} {b : RayBG}

lemma Lens.j_per (h : Lens e b) : Per (b.j e.k) := by
  intro y
  funext a i
  simp only [RayBG.j, rayCurrent, RayBG.dir, RayBG.metric]
  rw [h.per, toFn_per]

variable [RayCurrentAPI]

lemma Lens.j_flip [ReflectionAPI] [CovarianceAPI] (h : Lens e b) (hk : 1 ≤ e.k)
    (hf : e.flip = true) (y a) :
    b.j e.k y a = -e.turnRaw (b.j e.k (e.turn y) (e.turnAngle y a)) := by
  rw [Event.turnRaw, Event.turn, ite_eq_left hf, ite_eq_left hf,
    RayBG.j, RayBG.j, h.face.dir hf y a, h.face y]
  exact RayCurrentAPI.wall hk _ _ _

variable [BaseAPI]

lemma j_test (hk : 1 ≤ e.k) (b : RayBG) (y a v) :
    cbra (b.j e.k y a) v =
      jLow (b.solder y) (b.dir y a) ⬝ᵥ toFn (projectConn (cut e.k v)) y := by
  rw [RayBG.j, cbra_fin_comm (RayCurrentAPI.finite hk ..), RayCurrentAPI.test hk]

variable [CutAPI] [RawStation] [StationAPI]

lemma Lens.j_pair_cont (h : Lens e b) (hk : 1 ≤ e.k) (v) :
    Continuous fun z : ESU × S2 => cbra (b.j e.k z.1 z.2) v := by
  simp only [j_test hk]
  exact h.j_cont.dotProduct
    ((continuous_toFn (conn_fits ((cut_laws hk).finite.ap v) _)).comp continuous_fst)

lemma Lens.current_cont (h : Lens e b) (hk : 1 ≤ e.k) :
    Continuous (Function.uncurry (b.j e.k)) :=
  continuous_of_pair (fun _ => RayCurrentAPI.finite hk ..) (h.j_pair_cont hk)

end

/-! ## Events -/

section

variable [Request] [Design] [Moment] [Horizon]
  {C : ℝ} {e : Event}

omit [Request] [Design] [Moment] [Horizon] in
lemma turn_shift (e : Event) (s : ℝ) (y : ESU) :
    e.turn (ESU.shift s y) = ESU.shift s (e.turn y) := by
  unfold Event.turn
  split <;> rfl

lemma signed_per (hs : Site C e) : Per e.signed := by
  intro y
  unfold Event.signed
  rw [hs.per, turn_shift, hs.sign.per]

lemma signed_cont [ReflectionAPI] (hs : Site C e) :
    Continuous e.signed :=
  hs.smooth.continuous.mul (hs.sign.smooth.continuous.comp (turn_cont e))

variable [TieSym] {b : RayBG}

namespace Lens

variable (h : Lens e b) (hs : Site C e)
include h hs

lemma response_per [BeamAPI] [LocalGeoAPI] : Per (e.response b) := by
  intro y
  funext a
  rw [Event.response_eq, Event.response_eq, signed_per hs, turn_shift, h.echo_per]
  rfl

variable [CutAPI] [MirrorOK]

omit h in
lemma response_range (b : RayBG) (y a) :
    ∃ v, cut e.k v = e.response b y a := by
  rw [Event.response_eq, echo_cut, turn_cut _ hs.one, ← Complex.coe_smul, ← map_smul]
  exact ⟨_, rfl⟩

omit h in
lemma response_finite (b : RayBG) (y a) : FinSupp (e.response b y a) := by
  obtain ⟨v, hv⟩ := response_range hs b y a
  rw [← hv]
  exact (cut_laws hs.one).finite.ap v

variable [BaseAPI]

lemma response_real (y a) :
    cbar (e.response b y a) = e.response b y a := by
  rw [Event.response_eq, bar_real_smul, turn_bar, h.echo_real hs.one]

lemma response_pair (y a v) :
    cbra (e.response b y a) v = e.signed y •
      cbra (b.echo e.tile e.k (e.turn y) (e.turnAngle y a)) (e.turnRaw v) := by
  rw [Event.response_eq, cbra_real_smul, turn_cbra]
  rw [h.echo_real hs.one]
  exact echo_finite hs.one ..

lemma response_pair_cont [ReflectionAPI] [BeamAPI] [LocalGeoAPI] (v) :
    Continuous fun z : ESU × S2 => cbra (e.response b z.1 z.2) v := by
  simp only [h.response_pair hs]
  exact ((signed_cont hs).comp continuous_fst).smul
    ((h.echo_pair_cont hs.one (e.turnRaw v)).comp
      (((turn_cont e).comp continuous_fst).prodMk (turnAngle_cont e)))

variable [RawKit]

omit [CutAPI] [MirrorOK] [BaseAPI] in
lemma current_per (v) (y a) :
    e.current b (ESU.shift Period.len y) a v = e.current b y a v := by
  simp only [Event.current, RayBG.dir, RayBG.metric]
  rw [hs.per, hs.sign.per, h.per, toFn_per]

variable [ReflectionAPI] [CovarianceAPI] [RayCurrentAPI]

omit [CutAPI] [MirrorOK] [BaseAPI] in
lemma current_turn (y a) {v} (hv : FinSupp v) :
    e.current b y a v = e.signed y •
      (jLow (b.solder (e.turn y)) (b.dir (e.turn y) (e.turnAngle y a))
        ⬝ᵥ toFn (projectConn (e.turnRaw v)) (e.turn y)) := by
  rw [Event.current, Event.signed, Event.turn, Event.turnRaw]
  split
  · rename_i hf
    rw [h.face.dir hf y a, h.face y, RayCurrentAPI.wall_test _ _ _ hv,
      hs.sign.mirror, mul_neg, neg_smul, smul_neg]
    rfl
  · rename_i hf
    rw [Event.turnAngle, ite_eq_right hf]

lemma current_test (y a v) :
    e.current b y a (cut e.k v) =
      e.signed y • cbra (b.j e.k (e.turn y) (e.turnAngle y a)) (e.turnRaw v) := by
  rw [h.current_turn hs _ _ ((cut_laws hs.one).finite.ap _), turn_cut _ hs.one,
    j_test hs.one]

theorem optics [BeamAPI] [LocalGeoAPI] [RawStation] [StationAPI] :
    Optics e b where
  j_per := h.j_per
  j_cont := h.current_cont hs.one
  j_finite y a := RayCurrentAPI.finite hs.one ..
  j_real y a := RayCurrentAPI.bar hs.one ..
  j_range y a := RayCurrentAPI.range hs.one ..
  j_test := j_test hs.one b
  j_flip := h.j_flip hs.one

  echo_per := h.echo_per
  echo_cont := h.echo_cont hs.one
  echo_finite := echo_finite hs.one b
  echo_real := h.echo_real hs.one
  echo_range y a := ⟨_, (echo_cut ..).symm⟩
  reach_per := reach_per e b
  reach_per_right := h.reach_per_right
  reach_cont := h.reach_cont
  echo_test := h.echo_test hs.one

  signed_per := signed_per hs
  signed_cont := signed_cont hs
  current_turn := h.current_turn hs
  current_test := h.current_test hs
  response_per := h.response_per hs
  response_cont :=
    continuous_of_pair (fun _ => response_finite hs ..) (h.response_pair_cont hs)
  response_real := h.response_real hs
  response_finite := response_finite hs b
  response_range := response_range hs b
  response_test y a v := by rw [h.response_pair hs, h.echo_test hs.one]

  probe_per y := by
    funext a v
    rw [Event.probe, Event.probe, h.current_per hs, h.response_per hs]

  probe_cont v := by
    simp only [Event.probe, h.current_test hs]
    exact (((signed_cont hs).comp continuous_fst).smul
      ((h.j_pair_cont hs.one (e.turnRaw v)).comp
        (((turn_cont e).comp continuous_fst).prodMk (turnAngle_cont e)))).add
      (h.response_pair_cont hs _)

end Lens
end

/-! ## Both backgrounds -/

section

variable [Request] [Design] [Scene] [Pace] [Mosaic] [Stage]
  [RawKit] [KitSym] [TieSym]
  [ReflectionAPI] [CovarianceAPI] [MirrorOK] [BaseAPI] [LocalGeoAPI]
  [StationAPI] [RawStation]
  [TieSymOK] [CutAPI] [RayCurrentAPI] [BeamAPI] [PhysicalBeamAPI] [SiteAPI]

theorem optics_ev {b : Hy RayBG} (hb : Backdrop b) :
    Ev (∀ [Horizon], ∀ e ∈ events, Optics e b) := by
  have h : Ev (∀ e ∈ events, Lens e b) := by
    refine ev_forall.mpr fun e => ev_imp.mpr fun he => ?_
    obtain ⟨_, _, hs⟩ := exists_site he
    exact hb.lens (aperture_scales (hs.mono Site.one) (hs.mono fun h => h.pos)
      (hs.mono fun h => h.hi))
  obtain ⟨_, _, hs⟩ := SiteAPI.sites
  filter_upwards [h, hs] with _ h hs _ e he
  exact (h _ he).optics (hs.2.1 _ (hs.2.2 _ he) ((mem_events _).mp he).2)

theorem opticsAPI [Kit] [StageCost] [StageDuo] : OpticsAPI where
  actual := optics_ev backdrop_actual
  clear := optics_ev backdrop_clear

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Null.RayPrice.opticsAPI

end

/-! ## Lipschitz estimates on the ray data -/

lemma cyclic_lip [Period] {E : Type} [PseudoMetricSpace E] {f : ESU → E} (hp : Per f)
    {C : ℝ} (h : ∀ y z, dist (f y) (f z) ≤ C * dist y z) (y z : ESU) :
    dist (f y) (f z) ≤ C * cdist y z := by
  let x : ESU := (fold (y.1 - z.1) + z.1, y.2)
  have hx : f x = f y := by
    have per : Function.Periodic (fun t => f (t + z.1, y.2)) Period.len := by
      intro t
      dsimp only
      rw [add_right_comm]
      exact hp (t + z.1, y.2)
    exact (periodic_fold per (y.1 - z.1)).trans (by rw [sub_add_cancel])
  have d : dist x z = cdist y z := by
    rw [Prod.dist_eq, Real.dist_eq]
    dsimp only [x]
    rw [add_sub_cancel_right]
    rfl
  rw [← hx, ← d]
  exact h _ _

section
variable [Request] [Design] [Scene] [Stage]

lemma solder_lip [StageCost] [StageDuo] (y z : Hy ESU) :
    dist (bothSolder pump y) (bothSolder pump z) ≲ cdist y z := by
  have h : Ev (dist (bothSolder pump y) (bothSolder pump z) ≤ kitSize * cdist y z) := by
    filter_upwards [per_both, StageDuo.lip] with _ hp hl
    exact cyclic_lip hp (hl [] (by simp)) y z
  vgrow [h, kit_tiny]

end

def swingRot (q : V 4) := Reflection.rot (sph.toSph q)

def swing (z : V 4 × V 3) := swingRot z.1 *ᵥ z.2

section
variable [ReflectionAPI]

lemma cd_swing (q : S3) (a : V 3) :
    ContDiffAt ℝ ∞ swing (q.val, a) := by
  have h : ContDiffAt ℝ ∞ swingRot q.val :=
    cmAt_flat_iff.mp <| (ReflectionAPI.rot_smooth _).comp _
      (sph.cdAt_toSph (sph.incl_ne_zero q))
  unfold swing
  smooth_at

lemma swing_tame (q : Hy S3) (a : Hy S2) :
    Tame swing (q.val, a.val) := by
  obtain ⟨q', hq⟩ := exists_near_of_compactSpace q
  obtain ⟨a', ha⟩ := exists_near_of_compactSpace a
  exact ⟨_, (hq.map continuous_subtype_val.continuousAt).prodMk
    (ha.map continuous_subtype_val.continuousAt), cd_swing _ _⟩

lemma swing_turn {e : Event} (hf : e.flip = true) (y : ESU) (a : S2) :
    (e.turnAngle y a).val = swing (y.2.val, a.val) := by
  rw [turnAngle_eq hf, swing, swingRot, show sph.toSph y.2.val = _ from sph.toSph_incl _]

lemma turn_angle_lip [HPeriod] (e : Hy Event) (y z : Hy ESU) (a w : Hy S2) :
    dist (e.turnAngle y a) (e.turnAngle z w) ≲ cdist y z + dist a w := by
  let u : Hy (V 4 × V 3) := (y.2.val, a.val)
  let v : Hy (V 4 × V 3) := (z.2.val, w.val)
  have h : Ev (dist u v ≤ cdist y z + dist a w) := by
    apply Ev.of_forall
    intro
    have : 0 ≤ cdist y z := dist_nonneg.trans (le_max_right ..)
    exact max_le ((le_max_right ..).trans (le_add_of_nonneg_right dist_nonneg))
      (le_add_of_nonneg_left this)
  have s : dist (swing u) (swing v) ≲ dist u v :=
    (swing_tame _ _).lip (swing_tame _ _)
  have t : Ev (dist (e.turnAngle y a) (e.turnAngle z w) ≤
      dist (swing u) (swing v) + dist u v) := by
    apply Ev.of_forall
    intro
    by_cases hf : e.flip = true
    · rw [Subtype.dist_eq, swing_turn hf, swing_turn hf]
      exact le_add_of_nonneg_right dist_nonneg
    · simp only [Event.turnAngle, ite_eq_right hf]
      exact le_add_of_nonneg_of_le dist_nonneg (le_max_right ..)
  have h' : Ev (0 ≤ dist u v) := .of_forall dist_nonneg
  have t' : Ev (0 ≤ dist (e.turnAngle y a) (e.turnAngle z w)) := .of_forall dist_nonneg
  ugrow [h, h', s, t, t']

end

section

variable [TieSym]

def jVec (b : RayBG) (y : ESU) (a : S2) := jLow (b.solder y) (b.dir y a)

variable [HPeriod]

structure BeamLip (b : Hy RayBG) : Prop where
  solder_lip (y z : Hy ESU) : dist (b.solder y) (b.solder z) ≲ cdist y z
  tiny (y : Hy ESU) : ‖b.solder y - 1‖ ≺ 1
  cone (y : Hy ESU) (a : Hy S2) : Tame coneData (b.solder y, a.val)

namespace BeamLip

variable {b : Hy RayBG} (h : BeamLip b)
include h

variable (y z : Hy ESU) (a w : Hy S2)

lemma size :
    ‖(b.cov y a, b.dir y a, jVec b y a)‖ ≲ 1 :=
  (h.cone y a).size

lemma lip :
    dist (b.cov y a, b.dir y a, jVec b y a)
      (b.cov z w, b.dir z w, jVec b z w) ≲ cdist y z + dist a w := by
  suffices dist (b.solder y, a.val) (b.solder z, w.val) ≲ cdist y z + dist a w from
    ((h.cone y a).lip (h.cone z w)).trans this
  have hn : Ev (0 ≤ cdist y z) :=
    .of_forall (dist_nonneg.trans (le_max_right _ (dist y.2 z.2)))
  have hx : Ev (dist (b.solder y, a.val) (b.solder z, w.val) ≤
      dist (b.solder y) (b.solder z) + dist a w) :=
    .of_forall (max_le (le_add_of_nonneg_right dist_nonneg)
      (le_add_of_nonneg_left dist_nonneg))
  have hd : Ev (0 ≤ dist a w) := .of_forall dist_nonneg
  vgrow [h.solder_lip y z, hn, hd, hx]

lemma cov_lip : dist (b.cov y a) (b.cov z w) ≲ cdist y z + dist a w :=
  (Bound.of_le (.of_forall dist_nonneg) (.of_forall (le_max_left ..))).trans
    (h.lip y z a w)

lemma dir_lip : dist (b.dir y a) (b.dir z w) ≲ cdist y z + dist a w :=
  (Bound.of_le (.of_forall dist_nonneg)
    (.of_forall (le_max_of_le_right (le_max_left ..)))).trans (h.lip y z a w)

lemma j_lip : dist (jVec b y a) (jVec b z w) ≲ cdist y z + dist a w :=
  (Bound.of_le (.of_forall dist_nonneg)
    (.of_forall (le_max_of_le_right (le_max_right ..)))).trans (h.lip y z a w)

lemma dir_bound : ‖b.dir y a‖ ≲ 1 := by vgrow [h.size y a]
lemma j_bound : ‖jVec b y a‖ ≲ 1 := by vgrow [h.size y a]

lemma cov_size : ‖b.cov y a‖ ≐ 1 := by
  have hr : Ev (1 ≤ Real.sqrt (3 : ℕ) * ‖b.cov y a‖) := by
    apply Ev.of_forall
    intro
    have he : rad (space (b.cov y a)) = 1 := by
      rw [RayBG.cov, space_rootCov]
      exact sph.rad_incl _
    rw [← he]
    exact (rad_le _).trans (mul_le_mul_of_nonneg_left
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm _ i.succ)
      (Real.sqrt_nonneg _))
  vgrow [hr, h.size y a]

end BeamLip
end

lemma beam_actual [Request] [Design] [Scene] [Stage] [StageCost] [StageDuo]
    [ReflectionAPI] [Kit] [KitSym] [TieSym] [TieSymOK] :
    BeamLip .actual where
  solder_lip := solder_lip
  tiny := backdrop_actual.tiny
  cone y a := cone_tame (backdrop_actual.tiny y) a

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.RayPrice
