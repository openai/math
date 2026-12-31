module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Middle.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Static.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetric
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Geometry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix

/-!
# Regularity at infinity and speed bounds

On a static tail the reference sits between the static bottom and a flat-in-Y
gate, both spacelike. The `ramp` interpolation gives the desired
temporal product geometry (even through a uniform temporal collar),
with zero-mass limit on dilated annuli.

Then in greater generality:
* core and tail criterion for uniformity, dilation tools;
* choice of speed bound and lateral exit conditions, valid also
  for nearby geometries locally;
* `ReferenceAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

@[expose] public section
noncomputable section

namespace Middle
open SmoothBranching.Extensions
open scoped RealArith

open _root_.Filter _root_.Set
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
  FastInstances FastInstances.Normed FastInstances.Elementwise

/-! ## Some general lemmas -/

section
variable {ι : Type*} {l : Filter ι} {k r : ℕ∞ω} {m n : ℕ}
  {G : ι → V n → Mat n n} {g : V n → Mat n n}
  {F : ι → V m → V n} {f : V m → V n} {x : V m}

-- As in SliceDataAPI.

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TendsCAt.JM (hf : TendsCAt k l F f x) (h : r + 1 ≤ k) :
    TendsCAt r l (fun i => jacmat (F i)) (jacmat f) x := by
  have he (u : V m → V n) :
      jacmat u = fun y => (matCL n m).symm (fderiv ℝ u y) :=
    funext fun y => by rw [← matCL_jacmat, ContinuousLinearEquiv.symm_apply_apply]
  simp only [he]
  exact (hf.fderiv_right h).post (matCL n m).symm.contDiff.contDiffAt

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TendsCAt.pullMetric (hg : TendsCAt k l G g (f x))
    (hf : TendsCAt (k + 1) l F f x) :
    TendsCAt k l (fun i => Coord.pullback (F i) (G i)) (Coord.pullback f g) x :=
  (((hf.of_le le_self_add).andThen hg).prodMk (hf.JM le_rfl)).post
    (contDiffAt_fst.pull contDiffAt_snd)
end

variable {p : V 4}

lemma VacAt.congr {k : ℕ} {g g' : Met} (hg : VacAt k g p) (e : g' =ᶠ[𝓝 p] g) :
    VacAt k g' p :=
  ⟨hg.cd.congr_of_eventuallyEq e, e.self_of_nhds.symm ▸ hg.sliced,
    (Coord.ricci_congr e).trans hg.ricci⟩

lemma VacAt.of_smooth_pull [CurvatureAPI] {g : Met} {f : V 4 → V 4}
    (hg : Coord.IsMetricAt ∞ g (f p)) (hr : Coord.ricci g (f p) = 0)
    (hf : ContDiffAt ℝ ∞ f p) (hn : (jacmat f p).det ≠ 0)
    (hs : Sliced (Coord.pullback f g p)) (k : ℕ) :
    VacAt k (Coord.pullback f g) p := by
  refine ⟨(Coord.contDiffAt_pullback hg.contDiffAt hf).of_le ?_, hs, ?_⟩
  · exact WithTop.coe_le_coe.mpr le_top
  rw [(hg.of_le (show 2 ≤ _ from by decide)).ricci_pullback (hf.of_le (by decide)) hn,
    Coord.pullback, hr, zero_pull]

lemma dil_cd (R : ℝ) {k : ℕ∞ω} : ContDiff ℝ k (Static.dil R) :=
  (contDiff_apply ℝ ℝ _).tx (contDiff_const.fun_smul contDiff_sp)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TendsCAt.tsp {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι} {k : ℕ∞ω} {n : ℕ} {f : ι → E → ℝ} {g : ι → E → V n}
    {f₀ : E → ℝ} {g₀ : E → V n} {x : E}
    (hf : TendsCAt k l f f₀ x) (hg : TendsCAt k l g g₀ x) :
    TendsCAt k l (fun i y => tx (f i y) (g i y)) (fun y => tx (f₀ y) (g₀ y)) x :=
  (hf.prodMk hg).post (contDiffAt_fst.tx contDiffAt_snd)
/-! ## Ramp geometry -/

variable {m G : ℝ} {x : V 3}

@[simp] lemma ramp_zero (m G : ℝ) (p : V 4) :
    ramp m G p 0 = (1 - p 0) * Static.F m (sp p) + p 0 * G := rfl

@[simp] lemma ramp_sp (m G : ℝ) (p : V 4) :
    sp (ramp m G p) = sp p := sp_tx ..

lemma ramp_bottom (m G : ℝ) (x : V 3) : ramp m G (tx 0 x) = Static.bottom m x := by
  simp [ramp, Static.bottom]

lemma ramp_dil {c : ℝ} (hc : 0 < c) :
    ramp (c*m) G (Static.dil c p) = Static.dil c (ramp m G p) := by
  simp only [ramp, Static.sp_dil, Static.dil_zero, Static.F_smul hc, Static.dil_tx]

section
open Static.API
variable [Static.API]

lemma ramp_tends (G : ℝ) (hp : Static.Outer m (sp p)) :
    TendsCAt ∞ (𝓝 m) (fun μ => ramp μ G) (ramp m G) p := by
  have ht := (contDiff_apply ℝ ℝ (0 : Fin 4)).contDiffAt (n := ∞) (x := p)
  have hs := contDiff_sp.contDiffAt (n := ∞) (x := p)
  exact (((tendsCAt_fixed.sub ht.tendsCAt).mul
    (hs.tendsCAt.andThen (outerFacts hp).F_smooth.tends)).add
    (ht.tendsCAt.mul tendsCAt_fixed)).tsp hs.tendsCAt

lemma ramp_cd (G : ℝ) (hp : Static.Outer m (sp p)) :
    ContDiffAt ℝ ∞ (ramp m G) p := (ramp_tends G hp).contDiffAt

lemma ramp_diff (G : ℝ) (hp : Static.Outer m (sp p)) :
    DifferentiableAt ℝ (ramp m G) p :=
  (ramp_cd G hp).differentiableAt (by decide)

lemma ramp_gap (hG : G ≤ 1) (hx : Static.Outer m x) : 0 < Static.F m x - G := by
  rarith [hG, (outerFacts hx).F_lower]

lemma unramp_diff (hG : G ≤ 1) (hp : Static.Outer m (sp p)) :
    DifferentiableAt ℝ (unramp m G) p :=
  have hf := (outerFacts hp).F_smooth.cd.comp p contDiff_sp.contDiffAt
  ((hf.sub (contDiff_apply ℝ ℝ 0).contDiffAt).div (hf.sub contDiffAt_const)
    (show Static.F m (sp p) - G ≠ 0 from (ramp_gap hG hp).ne')).differentiableAt
      (by decide)

lemma unramp_ramp (hG : G ≤ 1) (hp : Static.Outer m (sp p)) :
    unramp m G (ramp m G p) = p 0 := by
  rw [unramp, ramp_sp, ramp_zero, div_eq_iff (ramp_gap hG hp).ne']
  rarith

-- Inverse identity also controls determinant.

lemma d_unramp_ramp (hG : G ≤ 1) (hp : Static.Outer m (sp p)) (v : V 4) :
    fderiv ℝ (unramp m G) (ramp m G p)
      (jacmat (ramp m G) p *ᵥ v) = v 0 := by
  have e : unramp m G ∘ ramp m G =ᶠ[𝓝 p] fun q => q 0 :=
    (continuous_sp.continuousAt.eventually hp.eventually).mono fun _ h => unramp_ramp hG h
  rw [jacmat_mulVec, ← ContinuousLinearMap.comp_apply,
    ← fderiv_comp _ (unramp_diff hG (by simpa)) (ramp_diff G hp), e.fderiv_eq,
    (hasFDerivAt_apply _ _).fderiv]
  rfl

lemma d_ramp_sp (G : ℝ) (hp : Static.Outer m (sp p)) (v : V 4) :
    sp (jacmat (ramp m G) p *ᵥ v) = sp v := by
  have e : (spCLM 3) ∘ ramp m G = (spCLM 3) := rfl
  have d := fderiv_comp p (spCLM 3).differentiableAt (ramp_diff G hp)
  rw [e, (spCLM 3).fderiv, (spCLM 3).fderiv] at d
  rw [jacmat_mulVec]
  exact DFunLike.congr_fun d.symm v

lemma ramp_det (hG : G ≤ 1) (hp : Static.Outer m (sp p)) :
    (jacmat (ramp m G) p).det ≠ 0 := by
  refine mulVec_injective_iff_det_ne.mp fun v w e => ?_
  have e1 := d_unramp_ramp hG hp v
  have e2 := d_ramp_sp G hp v
  rw [e, d_unramp_ramp hG hp] at e1
  rw [e, d_ramp_sp G hp] at e2
  rw [← tx_sp w, e1, e2, tx_sp]

lemma d_ramp_t (G : ℝ) (hp : Static.Outer m (sp p)) :
    jacmat (ramp m G) p *ᵥ Pi.single 0 1 =
      (G - Static.F m (sp p)) • Pi.single 0 1 := by
  have hd : DifferentiableAt ℝ (ramp m G) (tx (p 0) (sp p)) := by
    rw [tx_sp]; exact ramp_diff G hp
  have e := hasDerivAt_tx_left hd
  rw [tx_sp] at e
  rw [jacmat_mulVec]
  apply e.unique
  simp only [ramp, tx_zero, sp_tx]
  have h := hasDerivAt_id' (p 0)
  rw [show G - _ = -1 * Static.F m (sp p) + 1 * G by rarith,
    ← tx_single_zero, ← tx_smul, smul_zero, mul_one]
  exact (((h.const_sub 1).mul_const _).fun_add (h.mul_const G)).tx
    (hasDerivAt_const _ (sp p))

/-! ## The tilt -/

private def slope (m : ℝ) (x : V 3) :=
  let F := Static.F m x
  let z := Static.z m x
  Static.Raw.alpha z * F^2 * (1 - z * F) / 2

private lemma dF (hp : Static.Outer m (sp p)) (v : V 4) :
    fderiv ℝ (Static.F m ∘ sp) p v =
      (slope m (sp p) - Static.F m (sp p)) * (Far.dt p ⬝ᵥ v) := by
  rw [fderiv_comp _ ((outerFacts hp).F_smooth.cd.differentiableAt (by decide))
      (differentiable_sp p), ContinuousLinearMap.comp_apply,
      show fderiv ℝ sp p = spCLM 3 from (spCLM 3).fderiv, spCLM_apply,
      (outerFacts hp).d_F, Far.dt_dot hp.ne_zero]
  congr 1
  rw [dir, smul_dotProduct, smul_eq_mul, pow_two]
  simp only [div_eq_mul_inv, mul_inv_rev]
  rarith

private lemma d_tilt (hG : G ≤ 1) (hp : Static.Outer m (sp p)) (v : V 4) :
    let t := unramp m G p
    let dt := Far.dt p ⬝ᵥ v
    (Static.F m (sp p) - G) * fderiv ℝ (unramp m G) p v =
      ((1 - t) * slope m (sp p) + t * G) * dt - (v 0 + p 0 * dt) := by
  let f := Static.F m ∘ sp
  have hf : DifferentiableAt ℝ f p :=
    ((outerFacts hp).F_smooth.cd.comp p contDiff_sp.contDiffAt).differentiableAt (by decide)
  have e : (fun q => unramp m G q * (f q - G)) =ᶠ[𝓝 p] fun q => f q - q 0 :=
    (continuous_sp.continuousAt.eventually hp.eventually).mono fun _ h =>
      div_mul_cancel₀ _ (ramp_gap hG h).ne'
  have d := DFunLike.congr_fun (e.fderiv_eq (𝕜 := ℝ)) v
  rw [fderiv_fun_mul (unramp_diff hG hp) (hf.sub_const G), fderiv_sub_const,
    fderiv_fun_sub hf (differentiableAt_apply 0 p), (hasFDerivAt_apply _ _).fderiv] at d
  simp only [add_apply, smul_apply, sub_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, f, dF hp, Function.comp_apply] at d
  dsimp only
  have E := e.self_of_nhds
  simp only [f, Function.comp_apply] at E
  rarith [d, E * (Far.dt p ⬝ᵥ v)]

omit [Static.API] in
private lemma slope_arith {F z : ℝ} (f : 19/10 < F) (g : F < 21/10)
    (h : 0 ≤ z) (i : z ≤ 1/100) :
    Static.Raw.alpha z * F^2 * (1 - z * F) / 2 ∈ Icc 1 8 := by
  have d : 0 < 1 - z / 4 := by rarith [i]
  have o : 1 ≤ 1 + z / 4 := by rarith [h]
  have f0 : 0 ≤ F := by rarith [f]
  have a : 1 ≤ Static.Raw.alpha z := (le_div_iff₀ d).mpr <| by
    rarith [h, one_le_pow₀ (n := 3) o]
  have b : Static.Raw.alpha z ≤ 2 := (div_le_iff₀ d).mpr <| by
    have u : 1 + z / 4 ≤ 11/10 := by rarith [i]
    rarith [i, pow_le_pow_left₀ (zero_le_one.trans o) u 3]
  have c : 3 ≤ F^2 := by rarith [f, f * f]
  have d' : F^2 ≤ 5 := by rarith [g, g * f0]
  have e : 9/10 ≤ 1 - z * F := by rarith [i, h * g]
  have e' : 1 - z * F ≤ 1 := by rarith [h * f0]
  have l : 3 ≤ Static.Raw.alpha z * F^2 := by rarith [a, c, a * c]
  have u : Static.Raw.alpha z * F^2 ≤ 10 := by rarith [d', b * (sq_nonneg F)]
  constructor
  · rarith [l, e, l * e]
  · rarith [u, e', l * e']

private lemma tilt_coeff {t : ℝ} (hg : 0 < G) (hG : G ≤ 1)
    (hx : Static.Outer m x) (ht : t ≤ 1 + G / 32) :
    0 < (1 - t) * slope m x + t * G := by
  have ha : slope m x ∈ Icc 1 8 :=
    slope_arith (outerFacts hx).F_lower (outerFacts hx).F_upper
      (div_nonneg (by rarith [hx.1]) hx.rad_pos.le)
      ((div_le_iff₀ hx.rad_pos).mpr (by rarith [hx.1, hx.2]))
  rarith [ht * (hG.trans ha.1), hg * ha.2, hg * hg, hg]

omit [Static.API] in
lemma grad_pair {n : ℕ} (f : V n → ℝ) (x v : V n) : grad f x ⬝ᵥ v = fderiv ℝ f x v := by
  rw [dotProduct_comm]
  exact (fderiv_apply_eq_sum_pd f x v).symm

lemma tilt_zone (hg : 0 < G) (hG : G ≤ 1) (hp : Static.Zone m p)
    (ht : unramp m G p ≤ 1 + G / 32) :
    (Far.cone (Static.h m p) p).temporal (grad (unramp m G) p) := by
  intro v hv hn
  rw [grad_pair, ← mul_pos_iff_of_pos_left (ramp_gap hG hp.outer), d_tilt hG hp.outer]
  have dn := (zoneFacts hp).dn
  have hy := dn.mono_neg_dy v hv
  have hz := dn.temporal v hv hn
  rw [neg_dotProduct, Far.dy_dot hp.sp_ne, neg_nonneg,
    ← not_lt, mul_pos_iff_of_pos_left (Real.exp_pos _), not_lt] at hy
  rcases hy.lt_or_eq with hy|hy
  · exact sub_pos.mpr (hy.trans_le
      (mul_nonneg (tilt_coeff hg hG hp.outer ht).le (dn.mono_dt v hv)))
  rw [sub_dotProduct, Far.dy_dot hp.sp_ne, hy, mul_zero, sub_zero] at hz
  rw [hy, sub_zero]
  exact mul_pos (tilt_coeff hg hG hp.outer ht) hz

theorem tilt (hg : 0 < G) (hG : G ≤ 1)
    (hp : Static.Outer m (sp p)) (hy : G ≤ p 0) (hy' : p 0 ≤ Static.F m (sp p)) :
    (Far.cone (Static.h m p) p).temporal (grad (unramp m G) p) := by
  apply tilt_zone hg hG ⟨hp, by rarith [hg, hy], by rarith [hy', (outerFacts hp).F_upper]⟩
  apply le_trans (b := 1) _ (by rarith [hg])
  exact (div_le_one (ramp_gap hG hp)).mpr (by rarith [hy])

/-! ## Through a collar -/

structure OnRamp (m G : ℝ) (p : V 4) : Prop where
  pos : 0 < G
  gate : G ≤ 1
  outer : Static.Outer m (sp p)
  time : p 0 ∈ Ioo (-(G/32)) (1 + G/32)

namespace OnRamp

variable (r : OnRamp m G p)
include r

omit [Static.API] in
lemma eventually : ∀ᶠ q in 𝓝 p, OnRamp m G q :=
  ((continuous_sp.continuousAt.eventually r.outer.eventually).and
    ((continuous_apply 0).continuousAt.eventually (isOpen_Ioo.eventually_mem r.time))).mono
    fun _ h => ⟨r.pos, r.gate, h.1, h.2⟩

lemma zero_pos : 0 < ramp m G p 0 := by
  rw [ramp_zero]
  rarith [r.time.2 * (ramp_gap r.gate r.outer),
    r.pos, r.pos * (outerFacts r.outer).F_upper, r.pos * r.pos]

lemma zone : Static.Zone m (ramp m G p) := by
  refine ⟨r.outer, by rarith [r.zero_pos], ?_⟩
  have h : -(1/32) ≤ p 0 := by rarith [r.time.1, r.gate]
  rw [ramp_zero]
  rarith [h * (ramp_gap r.gate r.outer), (outerFacts r.outer).F_upper, r.pos]

lemma temporal :
    (Far.cone (Static.h m (ramp m G p)) (ramp m G p)).temporal
      (grad (unramp m G) (ramp m G p)) :=
  tilt_zone r.pos r.gate r.zone (by rw [unramp_ramp r.gate r.outer]; exact r.time.2.le)

lemma sliced : Sliced (rampMet m G p) := by
  have hd := ramp_det r.gate r.outer
  have hy := Far.y_pos.mpr r.zero_pos
  rw [rampMet, Coord.pullback, Far.phys, smul_pull, sliced_smul_iff (by positivity)]
  apply ((zoneFacts r.zone).dn.good.pull hd).sliced
  intro v hv hn
  rw [Cone.pull_causal _ hd] at hv
  rw [single_one_dotProduct, ← d_unramp_ramp r.gate r.outer v, ← grad_pair]
  exact r.temporal _ hv (mulVec_ne_zero (mulVec_injective_iff_det_ne.mpr hd) hn)

lemma vac [CurvatureAPI] (k : ℕ) : VacAt k (rampMet m G) p :=
  VacAt.of_smooth_pull (metric_phys r.zone r.zero_pos.ne')
    (ricci_phys r.zone r.zero_pos.ne')
    (ramp_cd G r.outer) (ramp_det r.gate r.outer) r.sliced k

lemma interior : Static.InteriorFacts m (ramp m G p) :=
  interiorFacts r.zone r.zero_pos

omit [Static.API] in
lemma dil {R : ℝ} (hR : 0 < R) : OnRamp (R*m) G (Static.dil R p) :=
  ⟨r.pos, r.gate, by rw [Static.sp_dil]; exact (Static.outer_smul hR).mpr r.outer, r.time⟩

end OnRamp

/-! ## Isotropic coordinates on the ramp -/

/-- Ramp to static isotropic. -/
def coord (m G : ℝ) : V 4 → V 4 := Static.Ξ m ∘ ramp m G

namespace OnRamp

variable (r : OnRamp m G p)
include r

lemma coord_tends :
    TendsCAt ∞ (𝓝 m) (fun μ => coord μ G) (coord m G) p :=
  (ramp_tends G r.outer).andThen r.interior.Ξ_smooth.tends

lemma coord_cd : ContDiffAt ℝ ∞ (coord m G) p := r.coord_tends.contDiffAt

lemma coord_diff : DifferentiableAt ℝ (coord m G) p := r.coord_cd.differentiableAt (by decide)

lemma coord_dil {R : ℝ} (hR : 0 < R) :
    coord (R*m) G (Static.dil R p) = R • coord m G p := by
  rw [coord, Function.comp_apply, ramp_dil hR, r.interior.Ξ_dil hR]
  rfl

lemma coord_rad : |m| / 2 < rad (sp (coord m G p)) := by
  rw [abs_of_nonneg r.outer.1]
  exact r.interior.Ξ_radius

lemma ξ_diff : DifferentiableAt ℝ (Static.Ξ m) (ramp m G p) :=
  r.interior.Ξ_smooth.cd.differentiableAt (by decide)

lemma coord_metric :
    Coord.pullback (coord m G) (Static.iso m) p = rampMet m G p := by
  rw [coord, Coord.pullback_comp r.ξ_diff (ramp_diff G r.outer),
    Coord.pullback, r.interior.pull_Ξ]
  rfl

lemma coord_det : (jacmat (coord m G) p).det ≠ 0 := by
  rw [coord, jacmat_comp r.ξ_diff (ramp_diff G r.outer), Matrix.det_mul]
  exact mul_ne_zero r.interior.Ξ_det (ramp_det r.gate r.outer)

lemma coord_pos : 0 < jacmat (coord m G) p 0 0 := by
  change 0 < (jacmat (coord m G) p).col 0 0
  rw [← Matrix.mulVec_single_one, coord, jacmat_comp r.ξ_diff (ramp_diff G r.outer),
      ← Matrix.mulVec_mulVec,
      d_ramp_t G r.outer, Matrix.mulVec_smul, Matrix.mulVec_single_one]
  exact mul_pos_of_neg_of_neg (sub_neg.mpr (sub_pos.mp (ramp_gap r.gate r.outer)))
    r.interior.Ξ_neg

end OnRamp

lemma coord_bottom (G : ℝ) (hx : Static.Outer m x) :
    coord m G (tx 0 x) = tx 0 x := by
  rw [coord, Function.comp_apply, ramp_bottom, (bottomFacts hx).Ξ_bottom]

/-! ## Limit in dilated coordinates -/

lemma iso_smul_metric {f : V 4 → V 4} (hf : DifferentiableAt ℝ f p)
    {c : ℝ} (hc : 0 < c) (m : ℝ) :
    Coord.pullback (c • f) (Static.iso (c*m)) p =
      c^2 • Coord.pullback f (Static.iso m) p := by
  rw [Coord.pullback, Coord.pullback, Pi.smul_apply, iso_smul _ _ hc]
  have e : jacmat (c • f) p = c • jacmat f p := by
    ext i j
    change fderiv ℝ (c • f) p (Pi.single j 1) i = _
    rw [fderiv_const_smul hf]
    rfl
  rw [e, pull_smul]

lemma scale_iso {f f' : V 4 → V 4} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableAt ℝ f p) (hf' : DifferentiableAt ℝ f' (Static.dil R p))
    (e : f' ∘ Static.dil R =ᶠ[𝓝 p] R • f) (m : ℝ) :
    scale R (Coord.pullback f' (Static.iso (R*m))) p =
      Coord.pullback f (Static.iso m) p := by
  rw [scale, Pi.smul_apply,
    ← Coord.pullback_comp hf' ((dil_cd (k := 1) R).differentiable one_ne_zero p),
    (Coord.pullback_congr e _).self_of_nhds,
    iso_smul_metric hf hR, inv_smul_smul₀ (pow_ne_zero _ hR.ne')]

omit [Static.API] in
lemma scale_eq {g g' : Met} {R : ℝ} (e : g (Static.dil R p) = g' (Static.dil R p)) :
    scale R g p = scale R g' p := by
  simp only [scale, Pi.smul_apply, Coord.pullback, e]

lemma OnRamp.scale_ramp (r : OnRamp m G p) {R : ℝ} (hR : 0 < R) :
    scale R (rampMet (R*m) G) p = rampMet m G p :=
  (scale_eq (r.dil hR).coord_metric.symm).trans
    ((scale_iso hR r.coord_diff (r.dil hR).coord_diff
      (r.eventually.mono fun _ s => s.coord_dil hR) m).trans r.coord_metric)

lemma iso_tends {ι : Type*} {l : Filter ι} {a : ι → ℝ}
    (ha : Tendsto a l (𝓝 m)) (hp : |m| / 2 < rad (sp p)) :
    TendsCAt ∞ l (fun i => Static.iso (a i)) (Static.iso m) p := by
  exact ((tendsCAt_const ha).prodMk tendsCAt_id).post (isoFacts hp).cd_joint

end

lemma rad_scaled {ι : Type*} {l : Filter ι} {R : ι → ℝ} {z : ι → V 3}
    (hR : Tendsto R l atTop) (hz : Tendsto z l (𝓝 x)) (hx : x ≠ 0) :
    Tendsto (fun i => rad (R i • z i)) l atTop := by
  apply (hR.atTop_mul_pos (rad_pos_iff.mpr hx)
    (continuous_rad.continuousAt.tendsto.comp hz)).congr'
  exact (hR.eventually (eventually_gt_atTop 0)).mono fun i hi => by
    simp only [rad_smul, abs_of_pos hi, Function.comp_apply]

lemma rad_dil {ι : Type*} {l : Filter ι} {R : ι → ℝ}
    (hR : Tendsto R l atTop) (hp : sp p ≠ 0) :
    Tendsto (fun i : ι × V 4 => rad (sp (Static.dil (R i.1) i.2))) (l ×ˢ 𝓝 p) atTop :=
  rad_scaled (hR.comp tendsto_fst)
    (continuous_sp.continuousAt.tendsto.comp tendsto_snd) hp

lemma ramp_flat (hg : 0 < G) (hG : G ≤ 1) (hp : p ∈ coneSlab 1 (G / 32)) :
    OnRamp 0 G p := ⟨hg, hG, Static.outer_zero.mpr hp.2, hp.1⟩

lemma OnRamp.at_scale (r : OnRamp 0 G p) (hm : 0 ≤ m)
    {ι : Type*} {l : Filter ι} {R : ι → ℝ} (hR : Tendsto R l atTop) :
    ∀ᶠ i in l ×ˢ 𝓝 p, OnRamp (m / R i.1) G i.2 := by
  filter_upwards [(rad_dil hR r.outer.ne_zero).eventually (eventually_gt_atTop (20000*m)),
    tendsto_snd.eventually r.eventually,
    (hR.comp tendsto_fst).eventually (eventually_gt_atTop 0)] with i hi ri hr
  change 0 < R i.1 at hr
  refine ⟨r.pos, r.gate, (Static.outer_smul hr).mp ?_, ri.time⟩
  rw [mul_div_cancel₀ _ hr.ne']
  exact ⟨hm, hi⟩

lemma static_tends [Static.API] (hg : 0 < G) (hG : G ≤ 1) (hm : 0 ≤ m)
    {g : Met} {a : ℝ} (he : ∀ p, a < rad (sp p) → g p = rampMet m G p)
    (hp : p ∈ coneSlab 1 (G/32)) :
    TendsCAt ∞ atTop (fun R => scale R g) (rampMet 0 G) p := by
  have hμ : Tendsto (fun R => m / R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have r := ramp_flat hg hG hp
  apply ((iso_tends hμ r.coord_rad).pullMetric (r.coord_tends.reindex hμ)).congr _
    (r.eventually.mono fun _ s => s.coord_metric)
  filter_upwards [r.at_scale hm tendsto_id,
    (rad_dil tendsto_id hp.2).eventually (eventually_gt_atTop a),
    tendsto_fst.eventually (eventually_gt_atTop 0)] with i ri hi hr
  simp only [id_eq] at ri
  rw [ri.coord_metric, ← ri.scale_ramp hr, mul_div_cancel₀ _ hr.ne']
  exact scale_eq (he _ hi).symm

/-! ## Uniform collar -/

def period (b ε : ℝ) := Ioo (-ε) (b + ε)

lemma period_mono {b ε δ : ℝ} (h : ε ≤ δ) : period b ε ⊆ period b δ :=
  Ioo_subset_Ioo (neg_le_neg h) (by rarith [h])

lemma collar {S : Set (V 3)} (hS : IsCompact S) {b : ℝ} (hb : 0 ≤ b)
    (P : V 4 → Prop)
    (h : ∀ p : V 4, p 0 ∈ Icc 0 b → sp p ∈ S → ∀ᶠ q in 𝓝 p, P q) :
    ∃ ε > 0, ∀ p : V 4, p 0 ∈ period b ε → sp p ∈ S → P p := by
  have h' : {p : V 4 | p 0 ∈ Icc 0 b ∧ sp p ∈ S} ⊆ interior {p | P p} :=
    fun p hp => mem_interior_iff_mem_nhds.mpr (h p hp.1 hp.2)
  obtain ⟨ε, he, hε⟩ := (compact_tx isCompact_Icc hS).exists_thickening_subset_open
    isOpen_interior h'
  refine ⟨ε, he, fun p ht hs => interior_subset (hε (Metric.mem_thickening_iff.mpr ?_))⟩
  let u := max 0 (min b (p 0))
  refine ⟨tx u (sp p), ⟨⟨le_max_left .., max_le hb (min_le_left ..)⟩, hs⟩, ?_⟩
  conv_lhs => lhs; rw [← tx_sp p]
  rw [dist_tx, dist_self, max_lt_iff, Real.dist_eq, abs_lt]
  have hu : u < p 0 + ε :=
    max_lt (by rarith [ht.1]) ((min_le_right ..).trans_lt (by rarith [he]))
  have hl : p 0 - ε < u :=
    lt_of_lt_of_le (lt_min (by rarith [ht.2]) (by rarith [he])) (le_max_right ..)
  exact ⟨⟨by rarith [hu], by rarith [hl]⟩, he⟩

lemma Base.Ok.core_compact {B : Base} {b : ℝ} {k : ℕ} (h : B.Ok b k) (q a : ℝ) :
    IsCompact {z | B.A z ≤ q ∧ rad z ≤ a} :=
  (isCompact_rad_le a).inter_left (isClosed_le h.radial.cont continuous_const)

theorem end_static [Static.API] [CurvatureAPI] {B : Base} {k : ℕ} (h : B.Ok 1 k)
    (s : B.StaticTail m) : B.End 1 k (rampMet 0 B.G) := by
  obtain ⟨a, ha⟩ := s.metric
  have he : 0 < B.G / 32 := by rarith [h.pos]
  refine ⟨s.mark, ?_, B.G / 32, he,
    fun p hp => (static_tends h.pos s.gate s.mass ha hp).of_le
      (WithTop.coe_le_coe.mpr le_top),
    fun p hp => (ramp_flat h.pos s.gate hp).sliced⟩
  obtain ⟨ε, he', hc⟩ := collar (h.core_compact B.high (max a (20000*m))) h.time
    (VacAt k B.gm) (fun _ ht hz => h.vac ⟨ht, hz.1.trans_lt h.high_hi⟩)
  refine ⟨min (B.G / 32) ε, lt_min he he', fun p hp => ?_⟩
  rcases le_or_gt (rad (sp p)) (max a (20000*m)) with hz|hz
  · exact hc p (period_mono (min_le_right ..) hp.1) ⟨hp.2.le, hz⟩
  rw [max_lt_iff] at hz
  have r : OnRamp m B.G p := ⟨h.pos, s.gate, ⟨s.mass, hz.2⟩,
    period_mono (min_le_left ..) hp.1⟩
  apply (r.vac k).congr
  exact ((continuous_rad.comp continuous_sp).continuousAt.eventually
    (lt_mem_nhds hz.1)).mono fun q hq => ha q hq

/-! ## Core and tail criterion for uniformity -/

variable {ι : Type*} {l : Filter ι} {B : Base} {b : ℝ} {k : ℕ}

private lemma uniform_collar {S : Set (V 3)} (hS : IsCompact S) (hb : 0 ≤ b)
    (P : ι → V 4 → Prop)
    (h : ∀ p : V 4, p 0 ∈ Icc 0 b → sp p ∈ S → ∀ᶠ j in l ×ˢ 𝓝 p, P j.1 j.2) :
    ∃ ε > 0, ∀ᶠ i in l, ∀ p : V 4, p 0 ∈ period b ε → sp p ∈ S → P i p := by
  have ev : ∀ᶠ j in l ×ˢ 𝓝ˢ {p : V 4 | p 0 ∈ Icc 0 b ∧ sp p ∈ S}, P j.1 j.2 :=
    (compact_tx isCompact_Icc hS).mem_prod_nhdsSet_of_forall fun p hp => h p hp.1 hp.2
  obtain ⟨_, hl, T, hT, h'⟩ := eventually_prod_iff.mp ev
  obtain ⟨ε, he, hc⟩ := collar hS hb T (fun _ ht hz =>
    hT.filter_mono (nhds_le_nhdsSet (s := {p : V 4 | p 0 ∈ Icc 0 b ∧ sp p ∈ S}) ⟨ht, hz⟩))
  exact ⟨ε, he, hl.mono fun _ hi p ht hz => h' hi (hc p ht hz)⟩

lemma Base.Ok.uniform (h : B.Ok b k) (q : ℝ) (P : ι → V 4 → Prop)
    (core : ∀ p : V 4, p 0 ∈ Icc 0 b → B.A (sp p) ≤ q →
      ∀ᶠ j in l ×ˢ 𝓝 p, P j.1 j.2)
    (tail : ∀ p : V 4, p 0 ∈ Icc 0 b → sp p ≠ 0 →
      ∀ᶠ j in (l ×ˢ atTop) ×ˢ 𝓝 p, P j.1.1 (Static.dil j.1.2 j.2)) :
    ∃ ε > 0, ∀ᶠ i in l, ∀ p : V 4, p 0 ∈ period b ε → B.A (sp p) ≤ q → P i p := by
  obtain ⟨ε, he, ht⟩ := uniform_collar (isCompact_rad_eq 1) h.time
    (fun i : ι × ℝ => fun p => P i.1 (Static.dil i.2 p))
    (fun p ht hp => tail p ht (rad_pos_iff.mp (lt_of_lt_of_eq zero_lt_one hp.symm)))
  obtain ⟨_, hl, _, hr, ht'⟩ := eventually_prod_iff.mp ht
  obtain ⟨a, ha⟩ := eventually_atTop.1 (hr.and (eventually_gt_atTop 0))
  obtain ⟨δ, hd, hc⟩ := uniform_collar (h.core_compact q a) h.time P
    (fun p ht hp => core p ht hp.1)
  refine ⟨min ε δ, lt_min he hd, (hl.and hc).mono fun i hi p ht hz => ?_⟩
  rcases le_total (rad (sp p)) a with small|big
  · exact hi.2 p (period_mono (min_le_right ..) ht) ⟨hz, small⟩
  obtain ⟨ha', pos⟩ := ha _ big
  have hp := ht' hi.1 ha' (tx (p 0) (dir (sp p)))
    (period_mono (min_le_left ..) ht) (rad_dir (rad_pos_iff.mp pos))
  rwa [Static.dil_tx, rad_smul_dir, tx_sp] at hp

lemma Base.Ok.tail_lt (h : B.Ok b k) {z : ι → V 3}
    (hr : Tendsto (fun i => rad (z i)) l atTop) (q : ℝ) :
    ∀ᶠ i in l, B.A (z i) < q := by
  obtain ⟨K, hK, hq⟩ := mem_cocompact.mp (h.radial.tail (Iio_mem_atBot q))
  obtain ⟨a, ha⟩ := hK.bddAbove_image continuous_rad.continuousOn
  exact (hr.eventually (eventually_gt_atTop a)).mono fun i hi =>
    hq (fun hz => hi.not_ge (ha (mem_image_of_mem _ hz)))

lemma period_open (b ε : ℝ) : IsOpen (period b ε) := isOpen_Ioo

lemma period_subset {ε : ℝ} (he : 0 < ε) : Icc 0 b ⊆ period b ε :=
  fun _ ht => ⟨by rarith [he, ht.1], by rarith [he, ht.2]⟩

lemma coneSlab_open (b ε : ℝ) : IsOpen (coneSlab b ε) :=
  (isOpen_Ioo.preimage (continuous_apply _)).inter
    (isClosed_singleton.isOpen_compl.preimage continuous_sp)

lemma coneSlab_mono {ε δ : ℝ} (he : ε ≤ δ) : coneSlab b ε ⊆ coneSlab b δ :=
  fun _ hp => ⟨period_mono he hp.1, hp.2⟩
lemma Base.slab_mono {q q' ε δ : ℝ} (hq : q ≤ q') (he : ε ≤ δ) :
    B.slab b q ε ⊆ B.slab b q' δ :=
  fun _ hp => ⟨period_mono he hp.1, hp.2.trans_le hq⟩

lemma Base.Ok.ev_slab (h : B.Ok b k) {R : ι → ℝ} (hR : Tendsto R l atTop)
    {ε : ℝ} (hp : p ∈ coneSlab b ε) (q : ℝ) :
    ∀ᶠ i in l ×ˢ 𝓝 p, Static.dil (R i.1) i.2 ∈ B.slab b q ε :=
  (tendsto_snd.eventually
    ((continuous_apply _).continuousAt.eventually ((period_open _ _).eventually_mem hp.1))).and
      (h.tail_lt (rad_dil hR hp.2) q)

/-! ## Dilation -/

def axis (R : ℝ) : V 4 := tx 1 (fun _ => R)

def D (R : ℝ) : Mat 4 4 := Matrix.diagonal (axis R)

lemma D_mul (R : ℝ) (p : V 4) : D R *ᵥ p = Static.dil R p := by
  ext i
  rw [D, Matrix.mulVec_diagonal]
  cases i using Fin.cases with
  | zero => exact one_mul _
  | succ => rfl

lemma jac_dil (R : ℝ) (p : V 4) : jacmat (Static.dil R) p = D R := by
  apply (matCL 4 4).injective
  rw [matCL_jacmat, show Static.dil R = ⇑(matCL 4 4 (D R)) from
    funext fun x => (D_mul R x).symm, ContinuousLinearMap.fderiv]

variable {R : ℝ}

lemma axis_pos (hR : 0 < R) (i : Fin 4) : 0 < axis R i := by
  cases i using Fin.cases with
  | zero => exact zero_lt_one
  | succ => exact hR

lemma D_det (hR : 0 < R) : (D R).det ≠ 0 := by
  rw [D, Matrix.det_diagonal]
  exact (Finset.prod_pos (fun i _ => axis_pos hR i)).ne'

lemma dil_dil (a b : ℝ) (p : V 4) :
    Static.dil a (Static.dil b p) = Static.dil (a*b) p := by
  simp only [Static.dil, sp_tx, tx_zero, mul_smul]

lemma dil_one (p : V 4) : Static.dil 1 p = p := by rw [Static.dil, one_smul, tx_sp]

lemma dil_inv (hR : 0 < R) (p : V 4) : Static.dil R (Static.dil R⁻¹ p) = p := by
  rw [dil_dil, mul_inv_cancel₀ hR.ne', dil_one]

lemma inv_dil (hR : 0 < R) (p : V 4) : Static.dil R⁻¹ (Static.dil R p) = p := by
  rw [dil_dil, inv_mul_cancel₀ hR.ne', dil_one]

lemma dil_diff (R : ℝ) : Differentiable ℝ (Static.dil R) :=
  (dil_cd (k := 1) R).differentiable one_ne_zero

lemma scale_apply (R : ℝ) (g : Met) (p : V 4) :
    scale R g p = (R^2)⁻¹ • pull (g (Static.dil R p)) (D R) := by
  rw [scale, Pi.smul_apply, Coord.pullback, jac_dil]

lemma scale_scale (a b : ℝ) (g : Met) : scale a (scale b g) = scale (b*a) g := by
  ext1 p
  have e : D b * D a = D (b*a) := by
    simpa only [show Static.dil b ∘ Static.dil a = _ from funext (dil_dil b a), jac_dil] using
      (jacmat_comp (dil_diff b _) (dil_diff a p)).symm
  rw [scale_apply, scale_apply, dil_dil, smul_pull, ← pull_mul, e, smul_smul,
    scale_apply, mul_pow, mul_inv_rev]

lemma scale_one (g : Met) : scale 1 g = g := by
  ext1 p
  rw [scale_apply, ← jac_dil 1 p, dil_one,
    show Static.dil 1 = id from funext dil_one, jacmat_id, pull_one]
  simp

lemma scale_inv (hR : 0 < R) (g : Met) : scale R (scale R⁻¹ g) = g := by
  rw [scale_scale, inv_mul_cancel₀ hR.ne', scale_one]

lemma inv_scale (hR : 0 < R) (g : Met) : scale R⁻¹ (scale R g) = g := by
  rw [scale_scale, mul_inv_cancel₀ hR.ne', scale_one]

variable {g : Met}

lemma sliced_scale (hR : 0 < R) (h : Sliced (g (Static.dil R p))) :
    Sliced (scale R g p) := by
  rw [scale_apply, sliced_smul_iff (by positivity)]
  apply h.pull_of_zero (D_det hR)
  simp only [D_mul, Static.dil_zero]
  exact fun _ e => e

lemma causal_scale (hR : 0 < R) (g : Met) (p v : V 4) :
    (Cone.ofSlice (scale R g p)).causal v ↔
      (Cone.ofSlice (g (Static.dil R p))).causal (Static.dil R v) := by
  rw [scale_apply, Cone.ofSlice_smul (by positivity), Cone.scale_causal _ (by positivity),
    Cone.ofSlice_pull _ (by simp only [D_mul, Static.dil_zero, implies_true]),
    Cone.pull_causal _ (D_det hR), D_mul]

lemma dil_ne (hR : 0 < R) {v : V 4} (hv : v ≠ 0) : Static.dil R v ≠ 0 := by
  rw [← D_mul]
  exact mulVec_ne_zero (mulVec_injective_iff_det_ne.mpr (D_det hR)) hv

lemma L_smul (hR : 0 < R) (hx : x ≠ 0) :
    L (R • x) = L x - Real.log R := by
  rw [L, L, rad_smul, abs_of_pos hR, Real.log_mul hR.ne' (rad_pos_iff.mpr hx).ne']
  rarith

lemma dL_smul (hR : 0 < R) (hx : x ≠ 0) (v : V 3) :
    fderiv ℝ L (R • x) (R • v) = fderiv ℝ L x v := by
  let f : V 3 →L[ℝ] V 3 := R • ContinuousLinearMap.id ℝ _
  have e : L ∘ f =ᶠ[𝓝 x] fun y => L y - Real.log R :=
    (eventually_ne_nhds hx).mono fun _ hy => L_smul hR hy
  have hfx : f x ≠ 0 := smul_ne_zero hR.ne' hx
  have d := e.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ ((L_cd (k := 1) hfx).differentiableAt one_ne_zero) f.differentiableAt,
    f.fderiv, fderiv_sub_const] at d
  exact DFunLike.congr_fun d v

/-! ## A speed buffer -/

/-- Use reciprocal bound `d`, so `d=0` is simply temporal positivity. -/
def Slow (d : ℝ) (F : V 3 → ℝ) (m : Mat 4 4) (p : V 4) : Prop :=
  ∀ v, (Cone.ofSlice m).causal v → v ≠ 0 → |d * fderiv ℝ F (sp p) (sp v)| < v 0

structure Guard (B : Base) (b d : ℝ) (m : Mat 4 4) (p : V 4) : Prop where
  slow : Slow d L m p
  side : B.last ≤ B.A (sp p) → Slow d B.A m p
  exit : 0 < b → B.last ≤ B.A (sp p) → ExitAt B.A m p

section
open Cone.Extensions
variable {d : ℝ} {F : V 3 → ℝ} {m : Mat 4 4}

lemma slow_scale (hR : 0 < R) (hp : sp p ≠ 0) :
    Slow d L (scale R g p) p ↔ Slow d L (g (Static.dil R p)) (Static.dil R p) := by
  constructor
  · intro h v
    rw [← dil_inv hR v, ← causal_scale hR, Static.sp_dil, Static.sp_dil,
      dL_smul hR hp, Static.dil_zero]
    intro hv hn
    rw [dil_inv hR] at hn
    exact h _ hv (dil_ne (inv_pos.mpr hR) hn)
  intro h v hv hn
  have ht := h _ ((causal_scale hR ..).mp hv) (dil_ne hR hn)
  rwa [Static.sp_dil, Static.sp_dil, dL_smul hR hp, Static.dil_zero] at ht

lemma slow_zero (hm : Sliced m) : Slow 0 F m p :=
  fun _ hv hn => by rw [zero_mul, abs_zero]; exact hm.causal_pos hv hn

lemma Slow.bound (h : Slow d F m p) (hd : 0 < d) (v : V 4)
    (hv : (Cone.ofSlice m).causal v) (hn : v ≠ 0) :
    |fderiv ℝ F (sp p) (sp v)| < d⁻¹ * v 0 := by
  rw [lt_inv_mul_iff₀ hd, ← abs_of_pos hd, ← abs_mul]
  exact h v hv hn

private def cov (F : V 3 → ℝ) (p : V 4) : V 4 :=
  fun i => fderiv ℝ F (sp p) (sp (Pi.single i 1))

private lemma cov_dot (F : V 3 → ℝ) (p v : V 4) :
    cov F p ⬝ᵥ v = fderiv ℝ F (sp p) (sp v) := by
  let f := (fderiv ℝ F (sp p)).comp (spCLM 3)
  have e : cov F p = grad f p := by
    ext i; rw [grad, pd, f.fderiv]; rfl
  rw [e, grad_pair, f.fderiv]
  rfl

private lemma cov_cont (h : ContDiffAt ℝ 1 F (sp p)) : ContinuousAt (cov F) p :=
  continuousAt_pi.mpr fun _ =>
    ((h.continuousAt_fderiv one_ne_zero).comp continuous_sp.continuousAt).clm_apply continuousAt_const

private lemma slow_iff :
    Slow d F m p ↔
      (Cone.ofSlice m).temporal (Pi.single 0 1 + d • cov F p) ∧
      (Cone.ofSlice m).temporal (Pi.single 0 1 - d • cov F p) := by
  simp only [Slow, Cone.temporal, add_dotProduct, sub_dotProduct, smul_dotProduct, cov_dot,
    single_one_dotProduct, abs_lt, smul_eq_mul, ← neg_lt_iff_pos_add', sub_pos, forall_and]

private lemma exit_iff : ExitAt F m p ↔ (Cone.ofSlice m).temporal (cov F p) := by
  simp only [ExitAt, Cone.temporal, cov_dot]

variable {G : ι → Mat 4 4} {z : ι → V 4} {e : ι → ℝ}

lemma Slow.ev (h : Slow d F m p) (hF : ContDiffAt ℝ 1 F (sp p))
    (hc : Tendsto (fun i => Cone.ofSlice (G i)) l (𝓝 (Cone.ofSlice m)))
    (hz : Tendsto z l (𝓝 p)) (he : Tendsto e l (𝓝 d)) :
    ∀ᶠ i in l, Slow (e i) F (G i) (z i) := by
  have hv := he.smul ((cov_cont hF).tendsto.comp hz)
  obtain ⟨a, b⟩ := slow_iff.mp h
  exact ((hc.eventually_temporal (hv.const_add _) a).and
    (hc.eventually_temporal (tendsto_const_nhds.sub hv) b)).mono fun _ hi => slow_iff.mpr hi

lemma Guard.ev (h : B.Ok b k) (hp : B.A (sp p) ≤ B.hi) (g : Guard B b d m p)
    (hc : Tendsto (fun i => Cone.ofSlice (G i)) l (𝓝 (Cone.ofSlice m)))
    (hz : Tendsto z l (𝓝 p)) (he : Tendsto e l (𝓝 d)) :
    ∀ᶠ i in l, Guard B b (e i) (G i) (z i) := by
  have hl := g.slow.ev (L_cd (h.radial.ne_zero hp)) hc hz he
  rcases le_or_gt B.last (B.A (sp p)) with hs|hs
  · have cd := (h.radial.cd hp).of_le h.radial.one
    have ha := (g.side hs).ev cd hc hz he
    by_cases hb : 0 < b
    · have hx := hc.eventually_temporal ((cov_cont cd).tendsto.comp hz)
        (exit_iff.mp (g.exit hb hs))
      filter_upwards [hl, ha, hx] with i hli hai hxi
      exact ⟨hli, fun _ => hai, fun _ _ => exit_iff.mpr hxi⟩
    exact (hl.and ha).mono fun _ hi => ⟨hi.1, fun _ => hi.2, fun hb' => (hb hb').elim⟩
  have hlt := ((h.radial.cont.comp continuous_sp).continuousAt.tendsto.comp hz).eventually
    (gt_mem_nhds hs)
  exact (hl.and hlt).mono fun _ hi => ⟨hi.1, fun hh => (hi.2.not_ge hh).elim,
    fun _ hh => (hi.2.not_ge hh).elim⟩

-- Keep the buffer after passing to a limit by halving d.

lemma slow_limit [l.NeBot] (hm : Sliced m)
    (hc : Tendsto (fun i => Cone.ofSlice (G i)) l (𝓝 (Cone.ofSlice m)))
    (hs : ∀ᶠ i in l, Slow d F (G i) p) :
    Slow (d/2) F m p := by
  intro v hv hn
  have h0 := hm.causal_pos hv hn
  have h1 := Cone.mono_of_tendsto hc tendsto_const_nhds
    (hs.mono fun _ hi => (slow_iff.mp hi).1.mono) v hv
  have h2 := Cone.mono_of_tendsto hc tendsto_const_nhds
    (hs.mono fun _ hi => (slow_iff.mp hi).2.mono) v hv
  simp only [add_dotProduct, sub_dotProduct, smul_dotProduct, cov_dot,
    single_one_dotProduct, smul_eq_mul] at h1 h2
  exact abs_lt.mpr ⟨by rarith [h0, h1], by rarith [h0, h2]⟩

lemma Guard.half (g : Guard B b d m p) (hm : Sliced m) : Guard B b (d/2) m p :=
  have hh {F} (h : Slow d F m p) : Slow (d/2) F m p :=
    slow_limit (G := fun _ => m) (l := pure ()) hm tendsto_const_nhds (.of_forall fun _ => h)
  ⟨hh g.slow, fun h => hh (g.side h), g.exit⟩

end

/-! ## Choosing a uniform buffer -/

variable {g₀ : Met} {q : ℝ}

private lemma buffer_core (h : B.Ok b k) (hp : p ∈ B.box b B.hi) :
    ∀ᶠ j in 𝓝 (0:ℝ) ×ˢ 𝓝 p,
      VacAt k B.gm j.2 ∧ Guard B b j.1 (B.gm j.2) j.2 := by
  have hv := (h.vac hp).self_of_nhds
  have hc := hv.cd.continuousAt.tendsto.cone_ofSlice hv.sliced
    ((h.vac hp).mono fun _ hi => hi.sliced.isSymm)
  exact (tendsto_snd.eventually (h.vac hp)).and
    (Guard.ev h hp.2.le
      ⟨slow_zero hv.sliced, fun _ => slow_zero hv.sliced, fun hb hs => h.exit hb hp hs⟩
      (hc.comp tendsto_snd) tendsto_snd tendsto_fst)

private lemma buffer_tail (h : B.Ok b k) (he : B.End b k g₀)
    (hp : p 0 ∈ Icc 0 b) (hz : sp p ≠ 0) :
    ∀ᶠ j in (𝓝 (0:ℝ) ×ˢ atTop) ×ˢ 𝓝 p,
      let x := Static.dil j.1.2 j.2
      VacAt k B.gm x ∧ Guard B b j.1.1 (B.gm x) x := by
  obtain ⟨_, he₁, hv⟩ := he.vac
  obtain ⟨δ, hd, ht, hs⟩ := he.limit
  have hm : p ∈ coneSlab b δ := ⟨period_subset hd hp, hz⟩
  let l := (𝓝 (0:ℝ) ×ˢ (atTop : Filter ℝ)) ×ˢ 𝓝 p
  have v : ∀ᶠ j in l, VacAt k B.gm (Static.dil j.1.2 j.2) :=
    (h.ev_slab tendsto_snd ⟨period_subset he₁ hp, hz⟩ B.high).mono fun _ hj => hv _ hj
  have a : ∀ᶠ j in l, B.A (sp (Static.dil j.1.2 j.2)) < B.last :=
    h.tail_lt (rad_dil tendsto_snd hz) _
  have r : ∀ᶠ j in l, 0 < j.1.2 := tendsto_fst.eventually
    (tendsto_snd.eventually (eventually_gt_atTop 0))
  have t : Tendsto (fun j => scale j.1.2 B.gm j.2) l (𝓝 (g₀ p)) :=
    ((ht p hm).reindex tendsto_snd).tendsto
  have c := t.cone_ofSlice (hs p hm)
    ((r.and v).mono fun _ hj => (sliced_scale hj.1 hj.2.sliced).isSymm)
  have e := (slow_zero (hs p hm)).ev (L_cd hz) c tendsto_snd (tendsto_fst.comp tendsto_fst)
  filter_upwards [r, a, v, e,
    tendsto_snd.eventually (continuous_sp.continuousAt.eventually (eventually_ne_nhds hz))]
    with j rj aj vj ej zj
  exact ⟨vj, (slow_scale rj zj).mp ej, fun h => (aj.not_ge h).elim,
    fun _ h => (aj.not_ge h).elim⟩

theorem guard (h : B.Ok b k) (he : B.End b k g₀) :
    ∃ d > 0, ∃ ε > 0,
      (∀ p ∈ B.slab b B.high ε, VacAt k B.gm p ∧ Guard B b d (B.gm p) p) ∧
      (∀ p ∈ coneSlab b ε, Sliced (g₀ p) ∧ Slow d L (g₀ p) p) := by
  obtain ⟨ε, he₁, ev⟩ := h.uniform B.high (fun d p => VacAt k B.gm p ∧ Guard B b d (B.gm p) p)
    (fun _ ht hz => buffer_core h ⟨ht, hz.trans_lt h.high_hi⟩)
    (fun _ => buffer_tail h he)
  obtain ⟨d, hbuf, hd⟩ :=
    ((ev.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and self_mem_nhdsWithin).exists
  obtain ⟨δ, he₂, ht, hs⟩ := he.limit
  refine ⟨d/2, half_pos hd, min ε δ, lt_min he₁ he₂, ?_, ?_⟩
  · intro p hp
    have hg := hbuf p (period_mono (min_le_left ..) hp.1) hp.2.le
    exact ⟨hg.1, hg.2.half hg.1.sliced⟩
  intro p hp
  have hδ := coneSlab_mono (min_le_right ..) hp
  have ev' : ∀ᶠ R in atTop,
      Sliced (scale R B.gm p) ∧ Slow d L (scale R B.gm p) p := by
    have hz : Tendsto (fun R => rad (sp (Static.dil R p))) atTop atTop :=
      rad_scaled tendsto_id tendsto_const_nhds hp.2
    filter_upwards [eventually_gt_atTop 0, h.tail_lt hz B.high] with R hR hA
    have hg := hbuf (Static.dil R p) (period_mono (min_le_left ..) hp.1) hA.le
    exact ⟨sliced_scale hR hg.1.sliced, (slow_scale hR hp.2).mpr hg.2.slow⟩
  have c := ((ht p hδ).tendsto_apply tendsto_const_nhds).cone_ofSlice (hs p hδ)
    (ev'.mono fun _ hi => hi.1.isSymm)
  exact ⟨hs p hδ, slow_limit (hs p hδ) c (ev'.mono fun _ hi => hi.2)⟩

theorem runs_ref (h : B.Ok b k) (he : B.End b k g₀) : Runs B b k (fun _ => B.gm) := by
  obtain ⟨d, hd, ε, hε, hg, _⟩ := guard h he
  have g p (hp : p ∈ B.slab b B.mid ε) := hg p ⟨hp.1, hp.2.trans h.mid_high⟩
  exact ⟨ε, d⁻¹, hε, inv_pos.mpr hd, fun p hp => (g p hp).1.cd.tendsCAt, .of_forall
    fun _ p hp => ⟨(g p hp).1, (g p hp).2.slow.bound hd, (g p hp).2.exit⟩⟩

theorem referenceAPI [Static.API] [CurvatureAPI] : ReferenceAPI where
  tilt hg hG _ hp := tilt hg hG hp
  end_static _ := end_static
  runs _ := runs_ref

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Middle.referenceAPI

end Middle

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
