module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.AngularAPI
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Solid-angle change of variables and characteristic roots

Tools for the depth tail step of Ao2.2. Instead of setting up local
charts or intrinsic volume forms we extrude angular maps and sets
through the fixed shell defining `area`, then use the ordinary
Jacobian in V3. The same extruded Jacobian on unit vectors obeys
a simple chain rule for angular composition.

Also, Lipschitz maps have bounded area expansion, for comparison
between angular labels and sky directions.

For sharper radial estimates, we also need the two roots of the
tangent map's characteristic polynomial at the limiting sink,
their moduli and relation to the extruded determinant, and
adapted gauges (with a positive cone for the lower estimate)
giving arbitrarily small slack on the per-block contraction.
Here we include the tangent-space construction of the gauges,
and the bounds on the characteristic rates by bunching.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.Solid

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped RealArith

open Set Filter Real MeasureTheory
open scoped Topology NNReal

attribute [local instance] Angle.compactSpace

abbrev sphere : Set (V 3) := {x | rad x = 1}

/-- Restrict an ambient map to angles. -/
def lift {F : V 3 → V 3} (h : MapsTo F sphere sphere) (θ : Angle) : Angle :=
  ⟨F θ, rad_eq_one.mp (h θ.unit)⟩

/-- Regular angular diffeomorphism represented by an ambient map.
Only tangential derivatives will matter. -/
structure Regular (F : V 3 → V 3) : Prop where
  bij : BijOn F sphere sphere
  cd : ∀ x ∈ sphere, ContDiffAt ℝ 1 F x
  inverse : ∃ G, (∀ x ∈ sphere, ContDiffAt ℝ 1 G x) ∧ LeftInvOn G F sphere

section
variable {F G H : V 3 → V 3}

lemma nonzero {x : V 3} (hx : x ∈ sphere) : x ≠ 0 :=
  rad_pos_iff.mp (hx.symm ▸ zero_lt_one)

lemma extrude_unit (F : V 3 → V 3) {x} (hx : x ∈ sphere) : extrude F x = F x := by
  rw [extrude, dir_eq hx, show rad x = 1 from hx, one_smul]

lemma extrude_smul (F : V 3 → V 3) {r : ℝ} (hr : 0 < r) (x) :
    extrude F (r • x) = r • extrude F x := by
  rw [extrude, extrude, rad_smul, abs_of_pos hr, dir_smul hr, mul_smul]

lemma extrude_rad (m : MapsTo F sphere sphere) (x) : rad (extrude F x) = rad x := by
  rw [extrude, rad_smul, abs_of_nonneg (rad_nonneg x)]
  by_cases hx : x = 0
  · rw [hx, rad_zero, zero_mul]
  rw [show rad (F (dir x)) = 1 from m (rad_dir hx), mul_one]

lemma extrude_dir (m : MapsTo F sphere sphere) {x} (hx : x ≠ 0) :
    dir (extrude F x) = F (dir x) := by
  rw [extrude, dir_smul (rad_pos_iff.mpr hx), dir_eq (m (rad_dir hx))]

lemma extrude_comp (m : MapsTo F sphere sphere) (heq : EqOn (G ∘ F) H sphere) :
    extrude G ∘ extrude F = extrude H := by
  funext x
  by_cases hx : x = 0
  · simp [extrude, hx]
  rw [Function.comp_apply, extrude, extrude_rad m, extrude_dir m hx, extrude]
  exact congrArg (rad x • ·) (heq (rad_dir hx))

lemma fderiv_extrude_smul (F : V 3 → V 3) {r : ℝ} (hr : 0 < r) (x) :
    fderiv ℝ (extrude F) (r • x) = fderiv ℝ (extrude F) x := by
  apply smul_right_injective _ hr.ne'
  have eq : (fun y => extrude F (r • y)) = r • extrude F := funext (extrude_smul F hr)
  dsimp only
  rw [← fderiv_comp_smul, eq, fderiv_const_smul_field, Pi.smul_apply]

lemma extrude_id : extrude id = id := funext rad_smul_dir

lemma extrude_cd (cd : ∀ x ∈ sphere, ContDiffAt ℝ 1 F x) {x} (hx : x ≠ 0) :
    ContDiffAt ℝ 1 (extrude F) x :=
  (contDiffAt_rad hx).smul ((cd _ (rad_dir hx)).comp x (contDiffAt_dir hx))

namespace Regular

variable (h : Regular F)

include h

lemma left : ∃ G, Function.LeftInverse (extrude G) (extrude F) := by
  obtain ⟨G, _, hg⟩ := h.inverse
  have he := (extrude_comp h.bij.mapsTo (G := G) (H := id) hg).trans extrude_id
  exact ⟨G, fun x => congrFun he x⟩

lemma chain_det (g : ∀ x ∈ sphere, ContDiffAt ℝ 1 G x)
    (eq : EqOn (G ∘ F) H sphere) {x} (hx : x ∈ sphere) :
    (fderiv ℝ (extrude H) x).det =
    (fderiv ℝ (extrude G) (F x)).det * (fderiv ℝ (extrude F) x).det := by
  have h₁ := (extrude_cd h.cd (nonzero hx)).differentiableAt one_ne_zero
  have hz : extrude F x ≠ 0 := by rw [extrude_unit F hx]; exact nonzero (h.bij.mapsTo hx)
  rw [← extrude_comp h.bij.mapsTo eq,
    fderiv_comp x ((extrude_cd g hz).differentiableAt one_ne_zero) h₁, extrude_unit F hx]
  exact LinearMap.det_comp (fderiv ℝ (extrude G) (F x)).toLinearMap
    (fderiv ℝ (extrude F) x).toLinearMap

lemma det_ne {x} (hx : x ∈ sphere) : (fderiv ℝ (extrude F) x).det ≠ 0 := by
  obtain ⟨G, cdG, hg⟩ := h.inverse
  have t := h.chain_det (H := id) cdG hg hx
  rw [extrude_id, fderiv_id] at t
  intro he
  rw [he, mul_zero] at t
  exact one_ne_zero ((LinearMap.det_id).symm.trans t)

lemma logJac_chain (g : Regular G)
    (eq : EqOn (G ∘ F) H sphere) {x} (hx : x ∈ sphere) :
    logJac H x = logJac G (F x) + logJac F x := by
  unfold logJac
  rw [h.chain_det g.cd eq hx, abs_mul,
    log_mul (abs_ne_zero.mpr (g.det_ne (h.bij.mapsTo hx))) (abs_ne_zero.mpr (h.det_ne hx))]

lemma logJac_cont {x} (hx : x ∈ sphere) : ContinuousAt (logJac F) x :=
  (ContinuousLinearMap.continuous_det.continuousAt.comp
    ((extrude_cd h.cd (nonzero hx)).continuousAt_fderiv one_ne_zero)).abs.log
      (abs_ne_zero.mpr (h.det_ne hx))

lemma lift_cts : Continuous (lift h.bij.mapsTo) := by
  refine Continuous.subtype_mk (continuous_iff_continuousAt.mpr fun θ => ?_) _
  exact (h.cd _ θ.unit).continuousAt.comp continuous_subtype_val.continuousAt

lemma lift_surj : Function.Surjective (lift h.bij.mapsTo) := by
  intro θ
  obtain ⟨x, hx, he⟩ := h.bij.surjOn θ.unit
  exact ⟨⟨x, rad_eq_one.mp hx⟩, Subtype.ext he⟩

end Regular

lemma logJac_eq_zero (heq : EqOn F id sphere) (x) : logJac F x = 0 := by
  have he : extrude F = id := by
    funext y
    by_cases hy : y = 0
    · simp [extrude, hy]
    rw [extrude, heq (rad_dir hy), id_eq, rad_smul_dir]; rfl
  rw [logJac, he, fderiv_id]
  change log |(LinearMap.id (R := ℝ) (M := V 3)).det| = _
  rw [LinearMap.det_id, abs_one, log_one]

end

lemma mkSector {A : Set Angle} {r : ℝ} (hr : r ∈ Icc 1 2) {θ : Angle} (hθ : θ ∈ A) :
    r • θ.val ∈ sector A := by
  have hp := lt_of_lt_of_le zero_lt_one hr.1
  refine ⟨?_, θ, hθ, (dir_smul hp θ.val).trans (dir_eq θ.unit) |>.symm⟩
  change rad _ ∈ Icc 1 2
  rwa [rad_smul, abs_of_pos hp, θ.unit, mul_one]

lemma sector_repr {A : Set Angle} {x} (hx : x ∈ sector A) :
    ∃ r ∈ Icc (1 : ℝ) 2, ∃ θ ∈ A, r • θ.val = x := by
  obtain ⟨θ, hθ, he⟩ := hx.2
  exact ⟨rad x, hx.1, θ, hθ, by rw [he, rad_smul_dir]⟩

lemma sector_compact {A : Set Angle} (h : IsClosed A) : IsCompact (sector A) := by
  have eq : sector A = (fun p : ℝ × Angle => p.1 • p.2.val) '' (Icc 1 2 ×ˢ A) := by
    ext x
    constructor
    · intro hx
      obtain ⟨r, hr, θ, ha, he⟩ := sector_repr hx
      exact ⟨(r, θ), ⟨hr, ha⟩, he⟩
    · rintro ⟨_, ⟨hr, ha⟩, rfl⟩
      exact mkSector hr ha
  rw [eq]
  exact (isCompact_Icc.prod h.isCompact).image
    (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))

lemma image_sector {F : V 3 → V 3} (m : MapsTo F sphere sphere) (A : Set Angle) :
    extrude F '' sector A = sector (lift m '' A) := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨r, hr, θ, ha, rfl⟩ := sector_repr hz
    rw [extrude_smul F (zero_lt_one.trans_le hr.1), extrude_unit F θ.unit]
    exact mkSector hr (mem_image_of_mem (lift m) ha)
  · intro hx
    obtain ⟨r, hr, _, ⟨θ, ha, rfl⟩, rfl⟩ := sector_repr hx
    exact ⟨_, mkSector hr ha, by
      rw [extrude_smul F (zero_lt_one.trans_le hr.1), extrude_unit F θ.unit]; rfl⟩

lemma vol_pos : 0 < volume.real shell :=
  ENNReal.toReal_pos shell_pos.ne' shell_compact.measure_lt_top.ne

lemma sector_real {A : Set Angle} (h : MeasurableSet A) :
    area.real A = volume.real (sector A) / volume.real shell := by
  rw [Measure.real, area_apply h, ENNReal.toReal_mul, ENNReal.toReal_inv, mul_comm, div_eq_mul_inv]
  rfl

lemma area_pos {A : Set Angle} (h : IsClosed A) {θ : Angle} (hθ : A ∈ 𝓝 θ) :
    0 < area.real A := by
  rw [sector_real h.measurableSet]
  apply div_pos _ vol_pos
  have mem : sector A ∈ 𝓝 ((3 / 2 : ℝ) • θ.val) := by
    obtain ⟨U, hU, sub⟩ := (nhds_subtype _ θ ▸ hθ :
      A ∈ comap Subtype.val (𝓝 θ.val))
    have hx : (3 / 2 : ℝ) • θ.val ≠ 0 := smul_ne_zero (by norm_num) (nonzero θ.unit)
    have hd : Tendsto dir (𝓝 ((3 / 2 : ℝ) • θ.val)) (𝓝 θ.val) := by
      have c := (differentiableAt_dir hx).continuousAt.tendsto
      rwa [dir_smul (by norm_num), dir_eq θ.unit] at c
    have hs : shell ∈ 𝓝 ((3 / 2 : ℝ) • θ.val) :=
      continuous_rad.continuousAt (Icc_mem_nhds
        (by rw [rad_smul, θ.unit]; norm_num)
        (by rw [rad_smul, θ.unit]; norm_num))
    filter_upwards [hs, hd hU] with x hx hm
    exact ⟨hx, ⟨dir x, rad_eq_one.mp (rad_dir (shell_ne hx))⟩, sub hm, rfl⟩
  obtain ⟨_, hs, ho, hn⟩ := mem_nhds_iff.mp mem
  have hp := (ho.measure_pos volume ⟨_, hn⟩).trans_le (measure_mono hs)
  exact ENNReal.toReal_pos hp.ne' (sector_compact h).measure_lt_top.ne

/-- Bounds for area distortion from log angular Jacobian bounds. -/
lemma Regular.area_bounds {F : V 3 → V 3} (h : Regular F)
    {A : Set Angle} (hA : IsClosed A) {a b : ℝ}
    (bounds : ∀ θ ∈ A, logJac F θ.val ∈ Icc a b) :
    area.real (lift h.bij.mapsTo '' A) ∈ Icc (exp a * area.real A) (exp b * area.real A) := by
  let J := fun x => |(fderiv ℝ (extrude F) x).det|
  have hc := sector_compact hA
  have hm := hc.isClosed.measurableSet
  have eq : volume.real (sector (lift h.bij.mapsTo '' A)) = ∫ x in sector A, J x := by
    obtain ⟨_, hg⟩ := h.left
    rw [← image_sector]
    simpa only [setIntegral_const, smul_eq_mul, mul_one] using
      integral_image_eq_integral_abs_det_fderiv_smul volume hm (fun x hx =>
        ((extrude_cd h.cd (shell_ne hx.1)).differentiableAt
          one_ne_zero).hasFDerivAt.hasFDerivWithinAt) hg.injective.injOn (fun _ => (1 : ℝ))
  have pointwise (x) (hx : x ∈ sector A) : J x ∈ Icc (exp a) (exp b) := by
    obtain ⟨r, hr, θ, ha, rfl⟩ := sector_repr hx
    have hp := abs_pos.mpr (h.det_ne θ.unit)
    unfold J
    rw [fderiv_extrude_smul F (zero_lt_one.trans_le hr.1), mem_Icc,
      ← le_log_iff_exp_le hp, ← log_le_iff_le_exp hp]
    exact bounds θ ha
  have hJ : ContinuousOn J (sector A) := fun x hx =>
    (ContinuousLinearMap.continuous_det.continuousAt.comp
      ((extrude_cd h.cd (shell_ne hx.1)).continuousAt_fderiv one_ne_zero)).abs.continuousWithinAt
  have hi := (hA.isCompact.image h.lift_cts).isClosed
  have test (c : ℝ) :
      c * area.real A = (∫ _x in sector A, c) / volume.real shell := by
    rw [sector_real hA.measurableSet, setIntegral_const, smul_eq_mul, ← mul_div_assoc, mul_comm c]
  rw [sector_real hi.measurableSet, eq, test, test (exp b)]
  constructor
  · apply div_le_div_of_nonneg_right _ vol_pos.le
    exact setIntegral_mono_on (integrableOn_const hc.measure_lt_top.ne)
      (hJ.integrableOn_compact hc) hm (fun x hx => (pointwise x hx).1)
  · apply div_le_div_of_nonneg_right _ vol_pos.le
    exact setIntegral_mono_on (hJ.integrableOn_compact hc)
      (integrableOn_const hc.measure_lt_top.ne) hm (fun x hx => (pointwise x hx).2)

/-! ### Lipschitz distortion -/

lemma lip_of_cd {E D : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
    {s : Set E} (hs : IsCompact s) (f : E → D) (hf : ∀ x ∈ s, ContDiffAt ℝ 1 f x) :
    ∃ K, LipschitzOnWith K f s := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hs
  intro x hx
  obtain ⟨K, t, ht, h⟩ := (hf x hx).exists_lipschitzOnWith
  exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, h⟩

lemma lip_extrude {F : V 3 → V 3} (m : MapsTo F sphere sphere)
    {K} (h : LipschitzOnWith K F sphere) :
    ∃ L, LipschitzOnWith L (extrude F) shell := by
  obtain ⟨_, hd⟩ := lip_of_cd shell_compact dir (fun _ hx => contDiffAt_dir (shell_ne hx))
  obtain ⟨_, hr⟩ := lip_of_cd shell_compact rad (fun _ hx => contDiffAt_rad (shell_ne hx))
  have hc : IsCompact (Icc (1 : ℝ) 2 ×ˢ sphere) := isCompact_Icc.prod (isCompact_rad_eq _)
  obtain ⟨_, hs⟩ := lip_of_cd hc (fun p => p.1 • p.2)
    (fun _ _ => contDiffAt_id.fst.smul contDiffAt_id.snd)
  have dr : MapsTo dir shell sphere := fun _ hx => rad_dir (shell_ne hx)
  have pair := hr.prodMk (h.comp hd dr)
  have total := hs.comp pair (fun _ hx => ⟨hx, m (dr hx)⟩)
  exact ⟨_, total⟩

lemma area_lip {f : Angle → Angle} {K} (hf : LipschitzWith K f) :
    ∃ C : ℝ, 0 < C ∧ ∀ A, IsClosed A → area.real (f '' A) ≤ C * area.real A := by
  classical
  let F (x : V 3) := if hx : x ∈ sphere then (f ⟨x, rad_eq_one.mp hx⟩).val else 0
  have m : MapsTo F sphere sphere := by
    intro x hx
    rw [show F x = _ from dite_eq_left hx]
    exact Angle.unit _
  have eq : lift m = f :=
    funext fun θ => Subtype.ext (dite_eq_left θ.unit)
  have h : LipschitzOnWith K F sphere := by
    intro x hx y hy
    unfold F
    rw [dite_eq_left hx, dite_eq_left hy]
    exact hf _ _
  obtain ⟨L, hl⟩ := lip_extrude m h
  let n := Fintype.card (Fin 3)
  obtain ⟨C, hc⟩ := exists_gt ((L : ℝ) ^ n)
  refine ⟨C, lt_of_le_of_lt (by positivity) hc, fun A ha => ?_⟩
  have hvol := (hl.mono (show sector A ⊆ shell from inter_subset_left)).hausdorffMeasure_image_le
    (Nat.cast_nonneg n)
  rw [hausdorffMeasure_pi_real, image_sector m, eq, ENNReal.rpow_natCast] at hvol
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.pow_ne_top (by simp)) (sector_compact ha).measure_lt_top.ne) hvol
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal] at hreal
  rw [sector_real (ha.isCompact.image hf.continuous).isClosed.measurableSet,
    sector_real ha.measurableSet, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (hreal.trans (mul_le_mul_of_nonneg_right hc.le measureReal_nonneg)) vol_pos.le

/-! ## Fixed points and the tangent plane -/

open Module

variable {x : V 3} {F : V 3 → V 3}

lemma plane_dim (hx : x ∈ sphere) : finrank ℝ (plane x) = 2 := by
  let p := (fderiv ℝ rad x).toLinearMap
  have hp : p ≠ 0 := by
    intro hz
    have dz : fderiv ℝ rad x x = 0 := DFunLike.congr_fun hz x
    rw [fderiv_rad (nonzero hx), dir_eq hx, rad_eq_one.mp hx] at dz
    exact one_ne_zero dz
  have dim := p.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (LinearMap.surjective_of_ne_zero hp),
    finrank_top, finrank_self] at dim
  change 1 + finrank ℝ (plane x) = _ at dim
  rw [show finrank ℝ (V 3) = 3 by simp [V]] at dim
  omega

lemma plane_curve (hx : x ∈ sphere) {v} (hv : v ∈ plane x) :
    ∃ γ : ℝ → V 3, γ 0 = x ∧ HasDerivAt γ v 0 ∧ Tendsto γ (𝓝 0) (𝓝[sphere] x) := by
  -- Differentiate along a projected line with velocity v.
  change fderiv ℝ rad x v = 0 at hv
  rw [fderiv_rad (nonzero hx)] at hv
  let l (t : ℝ) := x + t • v
  let γ := dir ∘ l
  have hl : l 0 = x := by simp [l]
  have hγ : γ 0 = x := by rw [show γ 0 = dir (l 0) from rfl, hl, dir_eq hx]
  have dl : HasDerivAt l v 0 := by
    simpa only [l, one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have dγ : HasDerivAt γ v 0 := by
    have hd : HasFDerivAt dir (fderiv ℝ dir x) (l 0) := by
      rw [hl]; exact (differentiableAt_dir (nonzero hx)).hasFDerivAt
    have hg := hd.comp_hasDerivAt 0 dl
    rw [fderiv_dir (nonzero hx), hv, show rad x = 1 from hx, inv_one, zero_smul, sub_zero,
      one_smul] at hg
    exact hg
  have ev : ∀ᶠ t in 𝓝 0, γ t ∈ sphere := by
    have := dl.continuousAt.eventually_ne (show l 0 ≠ 0 by rw [hl]; exact nonzero hx)
    exact this.mono fun _ => rad_dir
  have tend : Tendsto γ (𝓝 0) (𝓝[sphere] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨by rw [← hγ]; exact dγ.continuousAt, ev⟩
  exact ⟨γ, hγ, dγ, tend⟩

/-- Non-dimensional stretches also hold in the tangent map. -/
lemma Regular.stretch (h : Regular F) (hx : x ∈ sphere) {a b : ℝ}
    (stretch : ∀ᶠ y in 𝓝[sphere] x,
      dist (F x) (F y) ∈ Icc (a * dist x y) (b * dist x y)) :
    ∀ v ∈ plane x, ‖fderiv ℝ (extrude F) x v‖ ∈ Icc (a * ‖v‖) (b * ‖v‖) := by
  let J := fderiv ℝ (extrude F) x
  have df : HasFDerivAt (extrude F) J x :=
    ((extrude_cd h.cd (nonzero hx)).differentiableAt one_ne_zero).hasFDerivAt
  intro v hv
  obtain ⟨γ, hγ, dγ, tend⟩ := plane_curve hx hv
  have ev := (tendsto_nhdsWithin_iff.mp tend).2
  have dFγ : HasDerivAt (extrude F ∘ γ) (J v) 0 :=
    HasFDerivAt.comp_hasDerivAt 0 (by rw [hγ]; exact df) dγ
  have hsl : ∀ᶠ t in 𝓝[≠] 0,
      ‖slope (extrude F ∘ γ) 0 t‖ ∈ Icc (a * ‖slope γ 0 t‖) (b * ‖slope γ 0 t‖) := by
    apply eventually_nhdsWithin_of_eventually_nhds
    filter_upwards [ev, tend.eventually stretch] with t ht hh
    rw [slope_def_module, slope_def_module, norm_smul, norm_smul, Function.comp_apply,
      Function.comp_apply, hγ, extrude_unit _ hx, extrude_unit _ ht, ← dist_eq_norm_sub,
      ← dist_eq_norm_sub, dist_comm _ x, dist_comm _ (F x), mul_left_comm a, mul_left_comm b]
    exact ⟨mul_le_mul_of_nonneg_left hh.1 (norm_nonneg _),
      mul_le_mul_of_nonneg_left hh.2 (norm_nonneg _)⟩
  exact ⟨le_of_tendsto_of_tendsto (dγ.tendsto_slope.norm.const_mul a)
      dFγ.tendsto_slope.norm (hsl.mono fun _ => And.left),
    le_of_tendsto_of_tendsto dFγ.tendsto_slope.norm (dγ.tendsto_slope.norm.const_mul b)
      (hsl.mono fun _ => And.right)⟩

/-- At a fixed point we can compute the angular determinant on the
tangent plane: `rad` is invariant under the extruded map, so the induced
map on the quotient by the tangent plane is the identity. -/
lemma Regular.tangent_info (h : Regular F) (hx : x ∈ sphere) (fixed : F x = x) :
    (∀ v, (tangent F x v).val = fderiv ℝ (extrude F) x v.val) ∧
    (tangent F x).det = (fderiv ℝ (extrude F) x).det := by
  have fx := (extrude_unit F hx).trans fixed
  let J := fderiv ℝ (extrude F) x
  let p := fderiv ℝ rad x
  have df : HasFDerivAt (extrude F) J x :=
    ((extrude_cd h.cd (nonzero hx)).differentiableAt one_ne_zero).hasFDerivAt
  have dr : HasFDerivAt rad p x := (differentiableAt_rad (nonzero hx)).hasFDerivAt
  have pres (v) : p (J v) = p v := by
    have dr' : HasFDerivAt rad p (extrude F x) := by rw [fx]; exact dr
    have comp := dr'.comp x df
    rw [show rad ∘ extrude F = rad from funext (extrude_rad h.bij.mapsTo)] at comp
    exact DFunLike.congr_fun (comp.unique dr) v
  let f := J.toLinearMap
  let L := p.toLinearMap
  have inv : L.ker ≤ L.ker.comap f := fun v hv => show L (f v) = 0 from (pres v).trans hv
  have pres' (v) : L (f v) = L v := pres v
  have quot : L.ker.mapQ L.ker f inv = LinearMap.id := by
    refine LinearMap.ext fun z => ?_
    obtain ⟨v, rfl⟩ := L.ker.mkQ_surjective z
    apply (Submodule.Quotient.eq _).mpr
    exact show L (f v - v) = 0 by rw [map_sub, pres', sub_self]
  have inv' : ∀ ⦃v⦄, v ∈ plane x → f v ∈ plane x := fun _ hv => inv hv
  have e : tangent F x = f.restrict inv' := dite_eq_left inv'
  rw [e]
  refine ⟨fun _ => rfl, ?_⟩
  change _ = f.det
  rw [f.det_eq_det_mul_det _ inv, quot, LinearMap.det_id, mul_one]
  rfl

/-! ## Two roots -/

open Polynomial

abbrev jac (F : V 3 → V 3) (x) := fderiv ℝ (extrude F) x
abbrev coeff (F : V 3 → V 3) (x) := (tangent F x).charpoly.coeff 1
abbrev areaDet (F : V 3 → V 3) (x) := (tangent F x).det

structure Pair (F : V 3 → V 3) (x) where
  regular : Regular F
  unit : x ∈ sphere
  fixed : F x = x
  a : ℂ
  b : ℂ
  sum : a + b = -(coeff F x : ℂ)
  prod : a * b = areaDet F x

lemma quadratic_pair (c d : ℂ) : ∃ a b : ℂ, a + b = c ∧ a * b = d := by
  let w := (c ^ 2 - 4*d) ^ (1 / 2 : ℂ)
  have hw : w ^ 2 = c ^ 2 - 4*d := by
    unfold w
    rw [← Complex.cpow_mul_nat]; norm_num
  refine ⟨(c+w)/2, (c-w)/2, by ring, ?_⟩
  calc
    _ = (c^2 - w^2)/4 := by ring
    _ = d := by rw [hw]; ring

lemma pair_exists (h : Regular F) (hx : x ∈ sphere) (fix : F x = x) :
    ∃ p : Pair F x, ‖p.b‖ ≤ ‖p.a‖ := by
  obtain ⟨a, b, sm, pr⟩ := quadratic_pair (-(coeff F x : ℂ)) (areaDet F x)
  rcases le_total ‖b‖ ‖a‖ with le|le
  · exact ⟨⟨h, hx, fix, a, b, sm, pr⟩, le⟩
  · exact ⟨⟨h, hx, fix, b, a, by rw [add_comm, sm], by rw [mul_comm, pr]⟩, le⟩

namespace Pair

variable (p : Pair F x)

def swap : Pair F x :=
  ⟨p.regular, p.unit, p.fixed, p.b, p.a, by rw [add_comm, p.sum], by rw [mul_comm, p.prod]⟩

include p

lemma agrees (v : plane x) : (tangent F x v).val = jac F x v.val :=
  (p.regular.tangent_info p.unit p.fixed).1 v

lemma det : areaDet F x = (jac F x).det :=
  (p.regular.tangent_info p.unit p.fixed).2

lemma nz : areaDet F x ≠ 0 :=
  p.det ▸ p.regular.det_ne p.unit

lemma modulus : ‖p.a‖ * ‖p.b‖ = |areaDet F x| := by
  rw [← norm_mul, p.prod, Complex.norm_real]
  rfl

lemma pos : 0 < ‖p.a‖ :=
  pos_of_mul_pos_left (p.modulus.symm ▸ abs_pos.mpr p.nz) (norm_nonneg p.b)

section
omit p
variable {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (f : E →ₗ[ℝ] E) (dim : finrank ℝ E = 2)
include dim

lemma eval_two {R : Type} [Ring R] [Algebra ℝ R] (z : R) :
    aeval z f.charpoly =
    algebraMap ℝ R f.det + algebraMap ℝ R (f.charpoly.coeff 1)*z + z^2 := by
  have deg := f.charpoly_natDegree.trans dim
  have low := f.det_eq_sign_charpoly_coeff
  rw [dim, neg_one_sq, one_mul] at low
  have high := f.charpoly_monic.coeff_natDegree
  rw [deg] at high
  conv_lhs => rw [f.charpoly.as_sum_range_C_mul_X_pow]
  rw [deg, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    pow_zero, pow_one, mul_one, ← low, high]
  simp only [map_one, one_mul, map_add, map_mul, map_pow, aeval_C, aeval_X]

lemma apply_two (v) :
    f.det • v + (f.charpoly.coeff 1) • f v + f (f v) = 0 := by
  have e := (eval_two f dim f).symm.trans f.aeval_self_charpoly
  rw [sq] at e
  exact DFunLike.congr_fun e v

end

lemma factor (z : ℂ) :
    aeval z (tangent F x).charpoly = (z - p.a) * (z - p.b) := by
  rw [eval_two _ (plane_dim p.unit)]
  change (areaDet F x : ℂ) + (coeff F x : ℂ) * z + z^2 = _
  rw [← p.prod, ← neg_eq_iff_eq_neg.mpr p.sum]
  ring

lemma outer_eq (h : ‖p.b‖ ≤ ‖p.a‖) : outer (tangent F x).charpoly = ‖p.a‖ := by
  apply IsGreatest.csSup_eq
  constructor
  · exact ⟨p.a, by rw [mem_ofPred, p.factor, sub_self, zero_mul], rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [mem_ofPred, p.factor, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hz
    rcases hz with rfl|rfl
    · exact le_rfl
    · exact h

lemma CH {v} (hv : v ∈ plane x) :
    areaDet F x • v + coeff F x • jac F x v + jac F x (jac F x v) = 0 := by
  let w : plane x := ⟨v, hv⟩
  have j := congrArg Subtype.val (apply_two (tangent F x) (plane_dim p.unit) w)
  change areaDet F x • v + coeff F x • (tangent F x w).val
    + (tangent F x (tangent F x w)).val = 0 at j
  rw [p.agrees, p.agrees (tangent F x w), p.agrees] at j
  exact j

end Pair

/-! ## An eigen-seminorm

For either characteristic root a (pair b), use the possibly degenerate
gauge measuring the component in the leading direction: norm of
`(J - b)v`. On tangent vectors it scales exactly by |a|. If this
vanishes identically there, then on the tangent plane J is scalar,
and we can use the ordinary norm instead.
-/

/-- Continuous signed gauge on ambient vectors. -/
structure Gauge where
  val : V 3 → ℝ
  ct : Continuous val
  scale {r : ℝ} : 0 ≤ r → ∀ v, val (r • v) = r * val v

namespace Gauge

def size : Gauge :=
  ⟨Norm.norm, continuous_norm, fun hr v => by rw [norm_smul, norm_of_nonneg hr]⟩

def tilt (g : Gauge) (t : ℝ) : Gauge :=
  ⟨fun v => g.val v + t * ‖v‖, g.ct.add (continuous_const.mul continuous_norm),
    fun hr v => by rw [g.scale hr, norm_smul, norm_of_nonneg hr, mul_add, mul_left_comm t]⟩

variable (g : Gauge)

lemma zero : g.val 0 = 0 := by simpa using g.scale (le_refl 0) 0

def Sees (x : V 3) : Prop := ∃ v ∈ plane x, 0 < g.val v

lemma ball_max (S : Submodule ℝ (V 3)) :
    ∃ v ∈ S, ‖v‖ ≤ 1 ∧ ∀ w ∈ S, g.val w ≤ g.val v * ‖w‖ := by
  have c := (isCompact_closedBall (0 : V 3) 1).inter_right S.closed_of_finiteDimensional
  obtain ⟨v, hv, mx⟩ := c.exists_isMaxOn ⟨0, Metric.mem_closedBall_self one_pos.le, S.zero_mem⟩
    g.ct.continuousOn
  refine ⟨v, hv.2, mem_closedBall_zero_iff.mp hv.1, fun w hw => ?_⟩
  by_cases e : w = 0
  · rw [e, g.zero, norm_zero, mul_zero]
  have hp := norm_pos_iff.mpr e
  rw [mul_comm, ← inv_mul_le_iff₀ hp, ← g.scale (inv_pos.mpr hp).le]
  exact mx ⟨mem_closedBall_zero_iff.mpr
    (by rw [norm_smul, norm_of_nonneg (inv_pos.mpr hp).le, inv_mul_cancel₀ hp.ne']),
    S.smul_mem _ hw⟩

lemma bound : ∃ C : ℝ, 0 < C ∧ ∀ v, g.val v ≤ C * ‖v‖ := by
  obtain ⟨w, _, _, mx⟩ := g.ball_max ⊤
  exact ⟨max (g.val w) 1, one_pos.trans_le (le_max_right ..),
    fun v => (mx v trivial).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg v))⟩

lemma size_sees (hx : x ∈ sphere) : size.Sees x := by
  have : Nontrivial (plane x) :=
    finrank_pos_iff.mp ((plane_dim hx).symm ▸ zero_lt_two)
  obtain ⟨v, hv⟩ := exists_ne (0 : plane x)
  exact ⟨v.val, v.2, norm_pos_iff.mpr (fun e => hv (Subtype.ext e))⟩

end Gauge

def embed : V 3 →L[ℝ] (Fin 3 → ℂ) :=
  ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)

lemma norm_embed (v : V 3) : ‖embed v‖ = ‖v‖ := by
  have iff {a} (ha : 0 ≤ a) : ‖embed v‖ ≤ a ↔ ‖v‖ ≤ a := by
    rw [pi_norm_le_iff_of_nonneg ha, pi_norm_le_iff_of_nonneg ha]
    change (∀ i, ‖(v i : ℂ)‖ ≤ a) ↔ _
    simp only [Complex.norm_real]
  exact le_antisymm ((iff (norm_nonneg _)).mpr le_rfl) ((iff (norm_nonneg _)).mp le_rfl)

namespace Pair

variable (p : Pair F x)

def lead : Gauge where
  val v := ‖embed (jac F x v) - p.b • embed v‖
  ct := ((embed.continuous.comp (jac F x).continuous).sub
    ((continuous_const (y := p.b)).smul embed.continuous)).norm
  scale hr v := by
    rw [map_smul, map_smul, map_smul, smul_comm p.b, ← smul_sub, norm_smul,
      norm_of_nonneg hr]

lemma lead_error (v) :
    |‖jac F x v‖ - ‖p.b‖ * ‖v‖| ≤ p.lead.val v := by
  rw [← norm_embed (jac F x v), ← norm_embed v, ← norm_smul]
  exact abs_norm_sub_norm_le _ _

lemma lead_scales {v} (hv : v ∈ plane x) :
    p.lead.val (jac F x v) = ‖p.a‖ * p.lead.val v := by
  let w := jac F x v
  have jj : jac F x w = -(areaDet F x • v + coeff F x • w) :=
    eq_neg_of_add_eq_zero_right (p.CH hv)
  have e : embed (jac F x w) - p.b • embed w = p.a • (embed w - p.b • embed v) := by
    rw [jj, map_neg, map_add, map_smul, map_smul,
      ← Complex.coe_smul (areaDet F x), ← Complex.coe_smul (coeff F x),
      ← p.prod, ← neg_eq_iff_eq_neg.mpr p.sum, neg_smul, add_smul, smul_sub, mul_smul]
    abel
  exact (congrArg Norm.norm e).trans (norm_smul ..)

/-- In the scalar case too we get a nontrivial eigen-gauge, controlling
departure of norm stretch from |b|. -/
lemma eigen : ∃ g : Gauge, g.Sees x ∧ (∀ v, 0 ≤ g.val v) ∧ ∀ v ∈ plane x,
    g.val (jac F x v) = ‖p.a‖ * g.val v ∧
    |‖jac F x v‖ - ‖p.b‖ * ‖v‖| ≤ g.val v := by
  by_cases pos : p.lead.Sees x
  · exact ⟨_, pos, fun _ => norm_nonneg _, fun v hv => ⟨p.lead_scales hv, p.lead_error v⟩⟩
  have le {v} (hv : v ∈ plane x) : p.lead.val v ≤ 0 :=
    le_of_not_gt fun h => pos ⟨v, hv, h⟩
  have scales {v} (hv : v ∈ plane x) : ‖jac F x v‖ = ‖p.b‖ * ‖v‖ :=
    sub_eq_zero.mp (abs_nonpos_iff.mp ((p.lead_error v).trans (le hv)))
  have scalar {v} (hv : v ∈ plane x) : jac F x v = p.b.re • v := by
    have eq : embed (jac F x v) = p.b • embed v :=
      sub_eq_zero.mp (norm_le_zero_iff.mp (le hv))
    funext i
    have he : (jac F x v i : ℂ) = p.b * (v i : ℂ) := congrFun eq i
    have hr := congrArg Complex.re he
    rw [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero] at hr
    exact hr
  have sees := Gauge.size_sees p.unit
  have re : |p.b.re| = ‖p.b‖ := by
    obtain ⟨v, hv, hp⟩ := sees
    apply mul_right_cancel₀ (show ‖v‖ ≠ 0 from hp.ne')
    rw [← scales hv, scalar hv, norm_smul]
    rfl
  have tt : tangent F x = p.b.re • LinearMap.id := by
    exact LinearMap.ext fun v => Subtype.ext ((p.agrees v).trans (scalar v.property))
  have eq : ‖p.a‖ = ‖p.b‖ := by
    apply mul_right_cancel₀ (show ‖p.b‖ ≠ 0 from p.swap.pos.ne')
    rw [p.modulus, areaDet, tt, LinearMap.det_smul, LinearMap.det_id, mul_one,
      abs_pow, plane_dim p.unit, re, sq]
  refine ⟨_, sees, fun _ => norm_nonneg _, fun v hv => ⟨by rw [eq]; exact scales hv, ?_⟩⟩
  rw [scales hv, sub_self, abs_zero]
  exact norm_nonneg _

/-- Extremal comparison yields rate bounds (any complex root). -/
lemma range {l u : ℝ} (hl : 0 < l) (hu : 0 < u)
    (stretch : ∀ v ∈ plane x, ‖jac F x v‖ ∈ Icc (l*‖v‖) (u*‖v‖)) :
    ‖p.a‖ ∈ Icc l u := by
  obtain ⟨g, ⟨z, hz, gz⟩, _, eigen⟩ := p.eigen
  obtain ⟨v, hv, hn, top⟩ := g.ball_max (plane x)
  have gp := pos_of_mul_pos_left (gz.trans_le (top z hz)) (norm_nonneg _)
  constructor
  · -- inverse image of maximizer
    have surj : Function.Surjective (tangent F x) :=
      ((tangent F x).equivOfDetNeZero p.nz).surjective
    obtain ⟨w, he⟩ := surj ⟨v, hv⟩
    have img : jac F x w.val = v := by rw [← p.agrees, he]
    have low := (stretch w.val w.property).1
    rw [img] at low
    have mx : l * g.val w.val ≤ g.val v := by
      refine (mul_le_mul_of_nonneg_left (top _ w.property) hl.le).trans ?_
      rw [mul_left_comm]
      exact mul_le_of_le_one_right gp.le (low.trans hn)
    apply le_of_mul_le_mul_right _ gp
    calc
      l * g.val v = ‖p.a‖ * (l * g.val w.val) := by
        rw [mul_left_comm, ← (eigen _ w.property).1, img]
      _ ≤ _ := mul_le_mul_of_nonneg_left mx (norm_nonneg _)
  · -- direct image
    have im : jac F x v ∈ plane x :=
      (p.agrees ⟨v, hv⟩) ▸ (tangent F x ⟨v, hv⟩).property
    apply le_of_mul_le_mul_right _ gp
    rw [← (eigen v hv).1, mul_comm u]
    exact (top _ im).trans (mul_le_mul_of_nonneg_left
      ((stretch v hv).2.trans (mul_le_of_le_one_right hu.le hn)) gp.le)

/-- Gauge equivalent to norm, with strict upper estimate in tangent directions. -/
lemma upper (order : ‖p.b‖ ≤ ‖p.a‖) {u} (hu : ‖p.a‖ < u) :
    ∃ g : Gauge, (∃ c > 0, ∀ v, c * ‖v‖ ≤ g.val v) ∧
    ∀ v ∈ plane x, ‖v‖ = 1 → g.val (jac F x v) < u * g.val v := by
  obtain ⟨g, _, nn, h⟩ := p.eigen
  let c := u - ‖p.a‖
  have hc : 0 < c := sub_pos.mpr hu
  refine ⟨g.tilt c, ⟨c, hc, fun v => le_add_of_nonneg_left (nn v)⟩, fun v hv e => ?_⟩
  change g.val _ + c * ‖_‖ < u * (g.val v + c * ‖v‖)
  obtain ⟨eq, err⟩ := h v hv
  rw [eq, e]
  rw [e, mul_one] at err
  -- stretched norm is strictly below u plus eigen-gauge
  have hi : ‖jac F x v‖ < u + g.val v := by rarith [(abs_le.mp err).2, order, hu]
  exact (add_lt_add_right (mul_lt_mul_of_pos_left hi hc) _).trans_le (by unfold c; rarith)

/-- Gauge equivalent to norm, with strict lower estimate in tangent directions. -/
lemma lower_fast (order : ‖p.b‖ ≤ ‖p.a‖) {m} (hm : m < ‖p.b‖) :
    ∃ g : Gauge, (∃ c > 0, ∀ v, c * ‖v‖ ≤ g.val v) ∧
    ∀ v ∈ plane x, ‖v‖ = 1 → m * g.val v < g.val (jac F x v) := by
  obtain ⟨g, _, nn, h⟩ := p.eigen
  let c := ‖p.a‖ - m
  have hc : 0 < c := sub_pos.mpr (hm.trans_le order)
  refine ⟨g.tilt c, ⟨c, hc, fun v => le_add_of_nonneg_left (nn v)⟩, fun v hv e => ?_⟩
  change m * (g.val v + c * ‖v‖) < g.val _ + c * ‖_‖
  obtain ⟨eq, err⟩ := h v hv
  rw [eq, e]
  rw [e, mul_one] at err
  have lo : m - g.val v < ‖jac F x v‖ := by rarith [hm, (abs_le.mp err).1]
  exact lt_of_le_of_lt (by unfold c; rarith) (add_lt_add_right (mul_lt_mul_of_pos_left lo hc) _)

/-- Gauge seeing a tangent direction, with strict lower estimate in
all tangent directions. With gap this can be signed (`g > 0` is a
cone); with equal rates it can be equivalent to norm. -/
lemma lower (order : ‖p.b‖ ≤ ‖p.a‖) {l} (hl : l < ‖p.a‖) :
    ∃ g : Gauge, g.Sees x ∧ ∃ m, l < m ∧
    ∀ v ∈ plane x, ‖v‖ = 1 → m * g.val v < g.val (jac F x v) := by
  rcases order.eq_or_lt with he|gap
  · obtain ⟨m, hm, hm'⟩ := exists_between hl
    obtain ⟨g, ⟨c, hc, pos⟩, lo⟩ := p.lower_fast order (he.symm ▸ hm')
    obtain ⟨v, hv, hp⟩ := Gauge.size_sees p.unit
    exact ⟨g, ⟨v, hv, (mul_pos hc hp).trans_le (pos v)⟩, m, hm, lo⟩
  · obtain ⟨g, ⟨w, hw, gw⟩, _, h⟩ := p.eigen
    have wp : 0 < ‖w‖ := norm_pos_iff.mpr (by rintro rfl; exact gw.ne' g.zero)
    obtain ⟨m, hm0, hm'⟩ := exists_between (max_lt (max_lt hl gap)
      (sub_lt_self ‖p.a‖ (div_pos gw wp)))
    rw [max_lt_iff, max_lt_iff] at hm0
    let c := m - ‖p.a‖
    have hc : c < 0 := sub_neg.mpr hm'
    have see : 0 < g.val w + c * ‖w‖ := by
      have small : -c < g.val w / ‖w‖ := by unfold c; rarith [hm0.2]
      rarith [(lt_div_iff₀ wp).mp small]
    refine ⟨g.tilt c, ⟨w, hw, see⟩, m, hm0.1.1, fun v hv e => ?_⟩
    change m * (g.val v + c * ‖v‖) < g.val _ + c * ‖_‖
    obtain ⟨eq, err⟩ := h v hv
    rw [eq, e]
    rw [e, mul_one] at err
    have hi : ‖jac F x v‖ < m + g.val v := by rarith [hm0.1.2, (abs_le.mp err).2]
    exact lt_of_le_of_lt (by unfold c; rarith) (add_lt_add_right (mul_lt_mul_of_neg_left hi hc) _)

/-! ## Bunched rates -/

lemma slow_log (order : ‖p.b‖ ≤ ‖p.a‖) {T : ℝ} (hT : 0 < T) :
    -(slow T F x * T) = log ‖p.a‖ := by
  rw [slow, p.outer_eq order, div_mul_cancel₀ _ hT.ne', neg_neg]

lemma fast (order : ‖p.b‖ ≤ ‖p.a‖) (T) :
    beta T F x - slow T F x = -log ‖p.b‖ / T := by
  change -log |areaDet F x| / T - _ = _
  rw [← p.modulus, log_mul p.pos.ne' (show ‖p.b‖ ≠ 0 from p.swap.pos.ne'),
    slow, p.outer_eq order, ← sub_div]
  rarith

end Pair

lemma Regular.beta_log {T} (h : Regular F) (hx : x ∈ sphere) (fix : F x = x)
    (hT : 0 < T) :
    -(beta T F x * T) = logJac F x := by
  rw [beta, (h.tangent_info hx fix).2, div_mul_cancel₀ _ hT.ne', neg_neg]
  rfl

lemma Regular.rates {src sink : V 3} {r : ℝ}
    (reg : Regular F) (m : Graph.NS.Model sphere src sink r F)
    {χ T : ℝ} (hT : 0 < T)
    (bunch : ∃ δ > 0, ∀ y, rad y = 1 → dist sink y ≤ δ →
      8 * Real.exp ((-χ * T) / 2) * dist sink y ≤ dist (F sink) (F y)) :
    0 < slow T F sink ∧
    slow T F sink ≤ beta T F sink - slow T F sink ∧
    beta T F sink - slow T F sink < χ / 2 := by
  obtain ⟨δ, hδ, low⟩ := bunch
  have far : ∀ᶠ y in 𝓝 sink, r ≤ dist y src :=
    (continuous_id.dist continuous_const).continuousAt.eventually (le_mem_nhds m.apart)
  have stretch : ∀ᶠ y in 𝓝[sphere] sink, dist (F sink) (F y) ∈
      Icc (8 * exp ((-χ * T) / 2) * dist sink y) (4⁻¹ * dist sink y) := by
    filter_upwards [far.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds sink hδ)] with y hy hu hd
    rw [inv_mul_eq_div]
    exact ⟨low y hu ((Metric.mem_ball'.mp hd).le),
      m.sink_contract m.sink_mem hu m.apart.le hy⟩
  obtain ⟨p, order⟩ := pair_exists reg m.sink_mem m.sink_fixed
  have tangentStretch := reg.stretch m.sink_mem stretch
  have hi := (p.range (by positivity) (by positivity) tangentStretch).2
  have low := (p.swap.range (by positivity) (by positivity) tangentStretch).1
  have bp : 0 < ‖p.b‖ := p.swap.pos
  rw [p.fast order, slow, p.outer_eq order]
  refine ⟨div_pos (neg_pos.mpr (log_neg p.pos (hi.trans_lt (by norm_num)))) hT,
    div_le_div_of_nonneg_right (neg_le_neg (log_le_log bp order)) hT.le, (div_lt_iff₀ hT).mpr ?_⟩
  have lt : -χ*T/2 < log ‖p.b‖ := (lt_log_iff_exp_lt bp).mpr
    ((lt_mul_of_one_lt_left (exp_pos _) (by norm_num)).trans_le low)
  rarith [lt]

/-! ## Area of caps

As usual, the area of a small cap is quadratic in its radius,
by comparison to the volume of a patch with the same thickness.
-/

open Metric

lemma chord (x y : V 3) : dist x y ≤ rad (x-y) := by
  rw [dist_eq_norm_sub]
  exact norm_le_rad _

lemma chord_upper (x y : V 3) : rad (x-y) ≤ 2 * dist x y := by
  rw [dist_eq_norm_sub]
  exact (rad_le _).trans (mul_le_mul_of_nonneg_right (sqrt_le_iff.mpr (by norm_num)) (norm_nonneg _))

section
variable (θ : Angle)

lemma short : ‖θ.val‖ ≤ 1 := (norm_le_rad _).trans θ.unit.le

lemma dir_near {x} (t : ℝ) (ht : 0 ≤ t) (hx : x ≠ 0) :
    t * dist (dir x) θ.val ≤ 3 * dist x (t • θ.val) := by
  let y := t • θ.val
  have ry : rad y = t := by rw [show y = _ from rfl, rad_smul, θ.unit, mul_one, abs_of_nonneg ht]
  have h : dist (t • dir x) x ≤ 2 * dist x y := by
    conv_lhs =>
      rhs
      rw [← rad_smul_dir x]
    rw [dist_eq_norm_sub, ← sub_smul, norm_smul, norm_eq_abs]
    refine (mul_le_of_le_one_right (abs_nonneg _) ((norm_le_rad _).trans (rad_dir hx).le)).trans ?_
    rw [← ry, abs_sub_le_iff]
    exact ⟨(rad_sub_rad_le ..).trans ((chord_upper ..).trans (by rw [dist_comm])),
      (rad_sub_rad_le ..).trans (chord_upper ..)⟩
  conv_lhs => rw [← norm_of_nonneg ht, ← dist_smul₀]
  change dist _ y ≤ 3 * dist x y
  rarith [h, dist_triangle (t • dir x) x y]

variable (r : ℝ)

private def tube (a : ℝ) :=
  {x | rad x ≤ a ∧ dist (dir x) θ.val ≤ r}

private lemma tube_vol : volume (tube θ r 2) ≠ ⊤ :=
  (measure_mono (show tube θ r 2 ⊆ closedBall (0 : V 3) 2 from
    fun _ hx => mem_closedBall_zero_iff.mpr ((norm_le_rad _).trans hx.1))).trans_lt
    measure_closedBall_lt_top |>.ne

private lemma tube_scale {a} (ha : 0 < a) :
    volume.real (tube θ r a) = a ^ 3 * volume.real (tube θ r 1) := by
  have eq (x) : a • x ∈ tube θ r a ↔ x ∈ tube θ r 1 := by
    simp only [tube, mem_ofPred, rad_smul, abs_of_pos ha, dir_smul ha, mul_le_iff_le_one_right ha]
  open scoped Pointwise in
    have id : tube θ r a = a • tube θ r 1 := by
      ext x
      rw [← smul_inv_smul₀ ha.ne' x]
      rw [eq, smul_mem_smul_set_iff₀ ha.ne']
  rw [id, Measure.real, Measure.addHaar_smul_of_nonneg _ ha.le,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg ha.le _),
    show finrank ℝ (V 3) = 3 by simp [V]]
  rfl

private lemma slice {a} (lo : 1 ≤ a) (hi : a ≤ 2) :
    volume.real (tube θ r a \ tube θ r 1) =
    (a ^ 3 - 1) * volume.real (tube θ r 1) := by
  have mono : Monotone (tube θ r) := fun _ _ le _ hx => ⟨hx.1.trans le, hx.2⟩
  have m : MeasurableSet (tube θ r 1) := MeasurableSet.inter
    (measurableSet_le continuous_rad.measurable measurable_const)
    (measurableSet_le (measurable_dir.dist measurable_const) measurable_const)
  rw [measureReal_sdiff (mono lo) m (measure_ne_top_of_subset (mono hi) (tube_vol θ r)),
    tube_scale _ _ (zero_lt_one.trans_le lo), sub_mul, one_mul]

private lemma compare_area :
    volume.real (sector (closedBall θ r)) ∈ Icc
      (7 * volume.real (tube θ r 1)) (8 * volume.real (tube θ r 1)) := by
  constructor
  · rw [show (7:ℝ) = 2 ^ 3 - 1 by norm_num, ← slice (lo := by norm_num) (hi := le_rfl)]
    refine measureReal_mono (fun x hx => ?_)
      (sector_compact isClosed_closedBall).measure_lt_top.ne
    have hs : x ∈ shell := ⟨le_of_not_gt fun hl => hx.2 ⟨hl.le, hx.1.2⟩, hx.1.1⟩
    exact ⟨hs, ⟨dir x, rad_eq_one.mp (rad_dir (shell_ne hs))⟩, hx.1.2, rfl⟩
  · rw [show (8:ℝ) = 2 ^ 3 by norm_num, ← tube_scale _ _ zero_lt_two]
    refine measureReal_mono ?_ (tube_vol θ r)
    rintro x ⟨hs, η, h, he⟩
    exact ⟨hs.2, he ▸ h⟩

private lemma sandwich (hr : 0 < r) :
    closedBall ((1 + r/2) • θ.val) (r/8) ⊆ tube θ r (1+r) \ tube θ r 1 ∧
    tube θ r (1+r) \ tube θ r 1 ⊆ closedBall θ.val (2*r) := by
  constructor
  · intro x hx
    let y := (1 + r/2) • θ.val
    have hp : 0 < 1 + r/2 := by positivity
    have ry : rad y = 1+r/2 := by
      unfold y; rw [rad_smul, θ.unit, mul_one, abs_of_pos hp]
    change dist x y ≤ r/8 at hx
    have lo : 1 < rad x := by
      rarith [ry, (rad_sub_rad_le y x).trans (chord_upper ..), hx, dist_comm x y, hr]
    refine ⟨⟨?_, ?_⟩, fun h => lo.not_ge h.1⟩
    · rarith [ry, hx, hr, (rad_sub_rad_le x y).trans (chord_upper ..)]
    · apply le_of_mul_le_mul_left _ hp
      refine (dir_near _ _ hp.le (rad_pos_iff.mp (zero_lt_one.trans lo))).trans ?_
      change 3 * dist x y ≤ _
      rarith [hx, hr, sq_nonneg r]
  · rintro x ⟨⟨hi, near⟩, out⟩
    have lo : 1 < rad x := lt_of_not_ge fun le => out ⟨le, near⟩
    have h : dist x (dir x) ≤ r := by
      rw [dist_eq_norm_sub, show x - dir x = (rad x-1) • dir x by
        rw [sub_smul, rad_smul_dir, one_smul], norm_smul, norm_of_nonneg (sub_pos.mpr lo).le]
      exact (mul_le_of_le_one_right (sub_pos.mpr lo).le
        ((norm_le_rad _).trans (rad_dir (rad_pos_iff.mp (zero_lt_one.trans lo))).le)).trans
        (by rarith [hi])
    exact (dist_triangle x (dir x) _).trans (by rarith [near, h])

end

lemma caps :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (θ : Angle) (r : ℝ), 0 < r → r ≤ 1 →
      area.real (closedBall θ r) ∈ Icc (c * r^2) (C * r^2) := by
  let V := volume.real (ball (0 : SmoothBranching.V 3) 1)
  have vp : 0 < V := ENNReal.toReal_pos (measure_ball_pos _ _ zero_lt_one).ne' measure_ball_lt_top.ne
  refine ⟨(V/512) / volume.real shell, (64*V) / volume.real shell,
    div_pos (by positivity) vol_pos, div_pos (by positivity) vol_pos, fun θ r hr hu => ?_⟩
  obtain ⟨lo, hi⟩ := sandwich θ r hr
  have s := slice θ r (show 1 ≤ 1+r by rarith [hr]) (by rarith [hu])
  have dim : finrank ℝ (SmoothBranching.V 3) = 3 := by simp [SmoothBranching.V]
  let D := volume.real (tube θ r 1)
  have nn : 0 ≤ D := measureReal_nonneg
  rw [sector_real isClosed_closedBall.measurableSet, mem_Icc,
    div_mul_eq_mul_div, div_mul_eq_mul_div (64*V),
    div_le_div_iff_of_pos_right vol_pos, div_le_div_iff_of_pos_right vol_pos]
  obtain ⟨cl, cr⟩ := compare_area θ r
  constructor
  · refine le_trans ?_ cl
    have l := measureReal_mono (μ := volume) lo (measure_ne_top_of_subset hi measure_closedBall_lt_top.ne)
    rw [s, Measure.addHaar_real_closedBall _ _ (by positivity), dim] at l
    change (r/8)^3 * V ≤ _ * D at l
    change _ ≤ 7 * D
    have est : (1+r)^3 - 1 ≤ 7*r := by
      rarith [mul_le_mul_of_nonneg_left hu hr.le, mul_le_mul_of_nonneg_left hu (sq_nonneg r)]
    exact le_of_mul_le_mul_left (by rarith [l.trans (mul_le_mul_of_nonneg_right est nn)]) hr
  · refine cr.trans ?_
    have u := measureReal_mono (μ := volume) hi measure_closedBall_lt_top.ne
    rw [s, Measure.addHaar_real_closedBall _ _ (by positivity), dim] at u
    change _ * D ≤ _ * V at u
    change 8 * D ≤ _
    have est : r ≤ (1+r)^3 - 1 := by rarith [hr, sq_nonneg r, pow_nonneg hr.le 3]
    exact le_of_mul_le_mul_left (by rarith [(mul_le_mul_of_nonneg_right est nn).trans u]) hr

/-! ## Slicing along the cone of a gauge -/

private lemma ray {g : Gauge} {v} (hx : x ∈ sphere) (hv : v ∈ plane x) (hg : 0 < g.val v) :
    ∃ c > 0, ∃ δ > 0, ∀ y, dist y x ≤ δ → ∀ t ∈ Ioc 0 δ,
      t * c ≤ g.val (dir (y + t • v) - dir y) := by
  have vp : 0 < ‖v‖ := norm_pos_iff.mpr (by rintro rfl; exact hg.ne' g.zero)
  obtain ⟨c, hc, hi⟩ := exists_between hg
  obtain ⟨ε, he, sub⟩ := nhds_basis_closedBall.mem_iff.mp
    (g.ct.continuousAt (le_mem_nhds hi))
  have dv : fderiv ℝ dir x v = v := by
    change fderiv ℝ rad x v = 0 at hv
    rw [fderiv_rad (nonzero hx)] at hv
    rw [fderiv_dir (nonzero hx), hv, show rad x = 1 from hx, inv_one, zero_smul, sub_zero, one_smul]
  have est := ((contDiffAt_dir (nonzero hx)).hasStrictFDerivAt one_ne_zero).isLittleO.bound
    (div_pos he vp)
  have lim : Tendsto (fun z : V 3 × ℝ => (z.1 + z.2 • v, z.1)) (𝓝 (x, 0)) (𝓝 (x, x)) := by
    have i := tendsto_id (α := V 3 × ℝ) (x := 𝓝 (x, 0))
    simpa using (i.fst_nhds.add (i.snd_nhds.smul_const v)).prodMk_nhds i.fst_nhds
  obtain ⟨δ, hd, box⟩ := nhds_basis_closedBall.mem_iff.mp (lim.eventually est)
  refine ⟨c, hc, δ, hd, fun y hy t ⟨ht, le⟩ => ?_⟩
  have b := box (show (y,t) ∈ closedBall (x, 0) δ by
    exact max_le hy (show dist t 0 ≤ δ by rwa [Real.dist_eq, sub_zero, abs_of_pos ht]))
  simp only [mem_ofPred] at b
  rw [add_sub_cancel_left, map_smul, dv, norm_smul, norm_of_nonneg ht.le, mul_comm t,
    ← mul_assoc, div_mul_cancel₀ _ vp.ne'] at b
  rw [← le_inv_mul_iff₀ ht, ← g.scale (inv_pos.mpr ht).le]
  apply sub
  rw [mem_closedBall, dist_eq_norm_sub]
  rw [← mul_le_mul_iff_right₀ ht]
  nth_rw 1 [← norm_of_nonneg ht.le]
  rw [← norm_smul, smul_sub, smul_inv_smul₀ ht.ne', mul_comm]
  exact b

/-- Volume by packing translates. -/
private lemma pack (v : V 3) {δ : ℝ} (hd : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ S, MeasurableSet S → S ⊆ shell → ∀ w : ℝ, 0 < w →
      (∀ z ∈ S, ∀ t ∈ Icc w δ, z + t • v ∉ S) → volume.real S ≤ K*w := by
  let box := closedBall (0 : V 3) (2 + δ * ‖v‖)
  obtain ⟨K, hk⟩ := exists_gt (volume.real box / δ)
  have kp := lt_of_le_of_lt (div_nonneg measureReal_nonneg hd.le) hk
  refine ⟨K, kp, fun S m sub w hw sep => ?_⟩
  let n := ⌊δ/w⌋₊
  let P := Finset.range (n+1)
  let A (i : ℕ) := (fun z => z + (i*w) • v) ⁻¹' S
  have size i (hi : i ∈ P) : (i : ℝ) * w ≤ δ := (le_div_iff₀ hw).mp
    ((Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).trans
      (Nat.floor_le (div_nonneg hd.le hw.le)))
  have small i (hi : i ∈ P) : A i ⊆ box := by
    intro z hz
    have b := (norm_le_rad _).trans (sub hz).2
    rw [show z = z + (i*w) • v - (i*w) • v by abel]
    refine mem_closedBall_zero_iff.mpr ((norm_sub_le ..).trans (add_le_add b ?_))
    rw [norm_smul, norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (size i hi) (norm_nonneg _)
  have d : (P : Set ℕ).PairwiseDisjoint A := by
    have dis i j (lt : i < j) (hj : j ∈ P) : Disjoint (A i) (A j) := by
      have lo := mul_le_mul_of_nonneg_right (show (i : ℝ) + 1 ≤ j by exact_mod_cast lt) hw.le
      have b : j*w - i*w ∈ Icc w δ :=
        ⟨by rarith [lo], (sub_le_self _ (by positivity)).trans (size j hj)⟩
      refine disjoint_left.mpr fun z hi hj => sep _ hi _ b ?_
      rw [sub_smul, add_assoc, add_sub_cancel]
      exact hj
    intro i hi j hj ne
    exact (lt_or_gt_of_ne ne).elim (fun l => dis _ _ l hj) (fun l => (dis _ _ l hi).symm)
  have vol := measureReal_mono (μ := volume) (iUnion₂_subset small) measure_closedBall_lt_top.ne
  rw [measureReal_biUnion_finset d (fun _ _ => m.preimage (measurable_id.add_const _))
    (fun i hi => measure_ne_top_of_subset (small i hi) measure_closedBall_lt_top.ne)] at vol
  have eq i : volume.real (A i) = volume.real S :=
    congrArg ENNReal.toReal (measure_preimage_add_right ..)
  simp only [eq, Finset.sum_const, nsmul_eq_mul, P, Finset.card_range, Nat.cast_add, Nat.cast_one] at vol
  have l := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one (δ/w)).le
    (show 0 ≤ volume.real S from measureReal_nonneg)
  have h := (l.trans vol).trans ((div_lt_iff₀ hd).mp hk).le
  rw [div_mul_eq_mul_div, div_le_iff₀ hw, mul_comm K, mul_assoc] at h
  exact le_of_mul_le_mul_left h hd

/-- A gauge seeing a tangent direction controls area by its width on chords. -/
lemma Gauge.slice {g : Gauge} (hx : x ∈ sphere) (see : g.Sees x) :
    ∃ δ > 0, ∃ K : ℝ, 0 < K ∧ ∀ S, IsClosed S → (∀ θ ∈ S, dist θ.val x ≤ δ) →
      ∀ w : ℝ, 0 < w → (∀ θ ∈ S, ∀ η ∈ S, g.val (θ.val - η.val) ≤ w) →
      area.real S ≤ K * w := by
  obtain ⟨v, hv, hg⟩ := see
  obtain ⟨c, hc, δ, hd, lo⟩ := ray hx hv hg
  obtain ⟨K, hk, packed⟩ := pack v hd
  refine ⟨δ, hd, K * (3/c) / volume.real shell, div_pos (by positivity) vol_pos,
    fun S hs near w hw bound => ?_⟩
  rw [sector_real hs.measurableSet, div_mul_eq_mul_div, div_le_div_iff_of_pos_right vol_pos,
    mul_assoc]
  refine packed _ (sector_compact hs).isClosed.measurableSet inter_subset_left
    _ (by positivity) ?_
  intro z hz t ht ht'
  obtain ⟨r, hr, η, hy, rfl⟩ := sector_repr hz
  obtain ⟨θ, hx, he⟩ := ht'.2
  have rp : 0 < r := zero_lt_one.trans_le hr.1
  have tp := lt_of_lt_of_le (by positivity) ht.1
  have le : t/r ≤ δ := (div_le_self tp.le hr.1).trans ht.2
  have low := lo _ (near _ hy) _ ⟨div_pos tp rp, le⟩
  rw [← dir_smul rp, smul_add, smul_smul, mul_div_cancel₀ _ rp.ne',
    ← he, dir_eq η.unit] at low
  have upper := low.trans (bound θ hx η hy)
  have lower := ht.1
  rw [div_mul_eq_mul_div, div_le_iff₀ rp] at upper
  rw [div_mul_eq_mul_div, div_le_iff₀ hc] at lower
  rarith [upper, lower, mul_le_mul_of_nonneg_left hr.2 hw.le, hw]

/-- A local radial path for testing inner-ball inclusion. -/
lemma cross {θ η : Angle} (near : dist θ η < 1/2)
    {f : Angle → ℝ} (cont : Continuous f)
    {t} (lo : f η ≤ t) (hi : t ≤ f θ) :
    ∃ φ : Angle, dist φ η ≤ 3 * dist θ η ∧ f φ = t := by
  let y (s : ℝ) := η.val + s • (θ.val - η.val)
  have close {s} (hs : s ∈ Icc (0 : ℝ) 1) : dist (y s) η.val ≤ dist θ η := by
    unfold y
    rw [dist_eq_norm_sub, add_sub_cancel_left, norm_smul, norm_of_nonneg hs.1, ← dist_eq_norm_sub]
    exact mul_le_of_le_one_left dist_nonneg hs.2
  have nz {s} (hs : s ∈ Icc (0 : ℝ) 1) : y s ≠ 0 := by
    intro e
    have h := chord_upper η.val (y s)
    rw [dist_comm] at h
    nth_rw 1 [e] at h
    rw [sub_zero, η.unit] at h
    rarith [close hs, h, near]
  let z (s : unitInterval) : Angle := ⟨dir (y s), rad_eq_one.mp (rad_dir (nz s.2))⟩
  have cz : Continuous z := by
    refine Continuous.subtype_mk (continuous_iff_continuousAt.mpr fun s => ?_) _
    exact (differentiableAt_dir (nz s.2)).continuousAt.comp
      (f := y ∘ Subtype.val)
      (continuous_const.add (continuous_subtype_val.smul continuous_const)).continuousAt
  have a : z 0 = η := Subtype.ext (by simp [z, y, dir_eq η.unit])
  have b : z 1 = θ := Subtype.ext (by simp [z, y, dir_eq θ.unit])
  obtain ⟨s, _, e⟩ := isPreconnected_univ.intermediate_value (mem_univ 0) (mem_univ 1)
    (cont.comp cz).continuousOn (show t ∈ Icc _ _ by simpa [a, b] using And.intro lo hi)
  refine ⟨z s, ?_, e⟩
  have h := dir_near η 1 zero_le_one (nz s.2)
  rw [one_smul, one_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left (close s.2) (by norm_num))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.Solid
