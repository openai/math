module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Eye.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Eye.Spin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Eye.ReverseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.PathCourseBasics
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Exact.Blocks
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Jets
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DecArith

/-!
# Both chambers of a spherical station

PRS I.B.5 (for the path argument; central cone tests)
and the wind reading of I.E. The spherical profile gives a unique
trapping horizon at positive rate on each side; apply SB's polar-chamber
analysis. Check that the linearized reading can be done in EF panels.
The exact meridians traced from center have sky rank, and so do rays
starting on those meridians at their sheet crossing (use the transmission
rule for the angular Jacobi field through center as in I.B.5).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Eye

set_option autoImplicit false

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

/-!
## Polar geometry of spherical stations

Both chambers in a box have polar metrics (as in SB Xc, `Sphere.Exact.Blocks`).
Thus each has a constant similarity horizon—a wheel with positive rate, in
an isolating block extending from center to beyond the chamber wall.
-/

section

open Bichar Cyl Sphere Sphere.Exact Geometry _root_.Filter _root_.Set
open Real (exp)
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
  FastInstances FastInstances.Elementwise
sb_fix_matrix

/-! ### Polar form

Copy the short conversion `fits` from Sphere.Exact.Blocks (private there),
specializing to our box lag/height. -/
private lemma dot_down (g : SO) (x y : V 3) :
    ((SO.up g)ᵀ *ᵥ x) ⬝ᵥ ((SO.up g)ᵀ *ᵥ y) =
      x ⬝ᵥ y - (SO.ang g ⬝ᵥ x) * (SO.ang g ⬝ᵥ y) := by
  rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, eq_sub_iff_add_eq.mpr (SO.decomp g y)]
  rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_comm x (SO.ang g), mul_comm]

@[expose] public def polar (S : Box) (i : Bool) :=
  via (S.portal i) (S.q i) (S.b i ∘ (S.portal i).y)

variable {S : Box} (H : S.High 20) (i : Bool)

include H in
lemma fits {z : V 4} (hr : rad (sp z) < 0.14) (hz : sp z ≠ 0) :
    (polar S i).Fits (G S.g i) (z 0) (sp z) := by
  have r := (H.sound i).radius_y hz
  have hlt : S.radius i ((S.portal i).y z) ≤ 0.142 := r.trans_le (hr.le.trans (by norm_num))
  have h := H.zone hlt
  have f := H.pair.frozen _ _ h
  have hy := (H.good h).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  obtain ⟨g, hg⟩ := hy.exists_atFrame hz
  have eq := (H.chamber (t := (S.portal i).loc z) i hlt g).toFrameEq
  rw [hg] at eq
  have hd := ((H.lag_cd i h).differentiableAt (by decide)).exp
  have db := (hd.div f.dR.differentiableAt f.R_pos.ne').pow 2
  have ha := db.comp z (hy.smoothY hz).differentiableAt_one
  have hq := f.dq.differentiableAt
  refine ⟨hz, hy.sign, ?_, ?_, hq, ?_, ?_, ?_⟩
  · rw [← r]
    exact hy.height.differentiableAt_one
  · rw [← r]
    exact left_ne_zero_of_mul (hy.deriv_mul.trans_ne one_ne_zero)
  · rw [tx_sp]
    exact ha
  · rw [tx_sp]
    exact eq.pos
  intro u v
  rw [tx_sp]
  have back (x) := hy.frame_back (t := (S.portal i).loc z) g x
  conv_lhs => rw [←back u, ←back v]
  have d := hy.dir_atFrame ((S.portal i).loc z) g
  rw [hg] at d
  rw [G, eq.bil_mulVec, Portal.back, Portal.back, bil_baseMat, smul_dotProduct,
    dotProduct_smul, dot_down, smul_eq_mul, smul_eq_mul, ← mul_assoc (_⁻¹),
    ← sq, inv_pow, ← div_eq_inv_mul]
  rw [show ((S.portal i).loc z).2 = (S.portal i).y z from rfl, r, ← d]
  rfl

public lemma g_steady {g : Fabric} (hc : ∀ a : ℝ, 0 < a → ∀ x, g (a • x) = g x) :
    SteadyMetric (G g i) :=
  css_back (g := face i g) (fun hr _ => by rw [face_smul_coord _ _ hr, funext (hc _ hr)]) _

include H

public lemma face_cd (x : V 4) (hx : x ∈ X) :
    ContDiffAt ℝ 20 (face i S.g) x :=
  contDiffAt_face (by decide) hx (H.g_cd (turn_mem.mpr hx))

public lemma g_cd : ContDiff ℝ 20 (G S.g i) :=
  contDiff_back (by decide) (fun _ hx => (face_cd H i _ hx).contDiffWithinAt) _

public lemma chamber : (polar S i).Chamber (G S.g i) (Iio 0.14) where
  zone := isOpen_Iio
  steady := g_steady i (fun _ => H.css)
  regular hx := (H.base i).regular_i
    (fun _ h => ((face_cd H i _ h).of_le (by decide)).contDiffWithinAt) (le_of_lt hx)
  fits {t x} := by simpa using fits H i (z := tx t x)

public lemma pol_sign : (polar S i).σ = 1 := H.σ _

public lemma pol_height : (polar S i).height 0.1 = S.p.c i := H.height_c _

public lemma pol_height' : deriv (polar S i).height 0.1 = 1 :=
  H.dheight_mark i (by constructor <;> norm_num)

public lemma pol_q' : deriv (polar S i).q (S.p.c i) = S.p.κ i :=
  (H.pair.frozen _ _ (H.c_lt_top i)).dq.deriv

public lemma wheel : (polar S i).Wheel (G S.g i) (Iio 0.14) 0.1 1 (S.p.κ i) where
  toChamber := chamber H i
  here := by norm_num
  pos := by norm_num
  zero := by rw [pol_height H]; exact H.pair.q_c _
  k := by rw [pol_height H, pol_sign H, pol_q' H, one_mul]
  unit := abs_one
  side := by rw [pol_sign H, pol_height' H]; norm_num

public lemma wheel_round [Sheet.CSSAPI] :
    round.Gentle (G S.g i) (-1) (S.p.κ i) ∧ ∀ j, round.Strict (G S.g i) (-1) j := by
  have h := (wheel H i).round (σ := -1) (by norm_num) (by simpa using H.pair.κ_pos i)
  rwa [abs_of_pos (H.pair.κ_pos i)] at h

/-! ### Center -/

omit H in
lemma jac_center (u : V 4) :
    jacmat (into i) (tx 0 0) *ᵥ u = tx (Box.sign i * u 0) (sp u) := by
  rw [jacmat_mulVec]
  have d := hasDerivAt_id' (0 : ℝ)
  have dt := d.mul_const (u 0)
  have dx := d.smul_const (sp u)
  have hf := (diff_into i _).hasFDerivAt.comp_hasDerivAt 0 (dt.tx dx)
  have hd := (dt.neg.exp.const_mul (-Box.sign i)).tx (dt.neg.exp.smul dx)
  simp only [zero_mul, zero_smul, one_mul, one_smul, tx_sp, neg_zero, Real.exp_zero,
    neg_mul_neg, smul_zero, add_zero, Pi.neg_apply] at hf hd
  apply hf.unique (hd.congr_of_eventuallyEq ?_)
  have lt : rad ((0:ℝ) • sp u) < exp (-90) := by rw [zero_smul, rad_zero]; exact Real.exp_pos _
  filter_upwards [dx.continuousAt.eventually
    (continuous_rad.continuousAt.eventually (gt_mem_nhds lt))] with t ht
  rw [Function.comp_apply, into_near_axis i _ ht.le]
  cases i <;> simp [Box.sign]

public lemma center (t : ℝ) (u v : V 4) :
    bil (G S.g i (tx t 0)) u v =
      S.C i ^ 2 * (-(u 0 * v 0) + Box.speed⁻¹ ^ 2 * (sp u ⬝ᵥ sp v)) := by
  have h := congrFun ((wheel H i).steady t) (tx 0 0)
  rw [Bichar.shift, ← tx_add, zero_add, zero_add] at h
  have he := pull_into i S.g (tx 0 0)
  rw [tx_zero, mul_zero, Real.exp_zero, one_smul,
    H.met_core i (by rw [S.into_core, sp_tx, rad_zero]; exact H.radius_pos i _)] at he
  have sgn (a : ℝ) : -Box.sign i * (Box.sign i * a) = -a := by
    rw [← mul_assoc, neg_mul, Box.sign_mul_self, neg_one_mul]
  rw [h, G, ← he, bil_pull, bil_pull, jac_center, jac_center, S.D_mulVec,
    S.D_mulVec, bil_smul_left, bil_smul_right, bil_eta_tx, tx_zero, tx_zero, sp_tx, sp_tx,
    sgn, sgn, neg_mul_neg, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, ← sq, ← mul_assoc (Box.speed⁻¹), ← sq]

public lemma center_time (t : ℝ) : G S.g i (tx t 0) 0 0 < 0 := by
  rw [← bil_single (G S.g i _), ← tx_single_zero, center H, tx_zero, sp_tx, dotProduct_zero,
    mul_zero, add_zero, one_mul, mul_neg_one, neg_lt_zero]
  exact sq_pos_of_pos (H.C_pos i)

variable {x : V 3}

public lemma zone (hr : rad x < 0.14) (hn : x ≠ 0) :
    (polar S i).y x < S.top i :=
  H.zone (by
    change S.radius i (S.height i (rad x)) ≤ _
    rw [H.radius_height i (rad_pos_iff.mpr hn)]
    exact hr.le.trans (by norm_num))

public lemma ring {K : Set (V 3)} (hk : IsCompact K) (hi : ∀ x ∈ K, rad x < 0.14) :
    (polar S i).Ring (G S.g i) (Iio 0.14) 0.1 1 (S.p.κ i) K where
  toWheel := wheel H i
  compact := hk
  inside := hi _
  unique hx hn hq := by
    have e := not_not.mp (fun ne => H.q_ne ne (zone H i (hi _ hx) hn) hq)
    rw [← H.height_c] at e
    exact (H.height_mono i).injOn (rad_pos_iff.mpr hn) (by norm_num) e
  rising {x} hx hn hq := by
    have ht := zone H i (hi _ hx) hn
    have hl := le_of_not_gt (fun hh => (H.q_pos hh ht).not_gt hq)
    refine mul_pos ?_ (H.height_deriv i (rad_pos_iff.mpr hn))
    change 0 < deriv (S.p.rad i).q ((polar S i).y x)
    rw [(H.pair.frozen _ _ ht).dq.deriv]
    exact neg_pos.mpr (H.pair.k_neg i _ hl)
  center _ := (center_time H i 0).ne

/-! ### Crown at a spherical station -/

lemma area (hx : rad x = 1) :
    (polar S i).area (pt 0.1 x) = S.b i (S.p.c i) := by
  change S.b i ((polar S i).height (rad (sp (tx 0 _)))) = _
  rw [sp_tx, (wheel H i).rad_unit hx, pol_height H]

public lemma slope_eq (hx : rad x = 1) :
    slope S.g i x = S.b i (S.p.c i) * (2 * S.p.κ i) := by
  have dr : HasDerivAt (fun r : ℝ => r • x) x 0.1 := by
    simpa using (hasDerivAt_id' (0.1 : ℝ)).smul_const x
  have hd : DifferentiableAt ℝ (timeSq (G S.g i)) ((0.1 : ℝ) • x) :=
    (entryL (0 : Fin 4) (0 : Fin 4)).differentiableAt.comp _ <|
      ((g_cd H i).differentiable (by decide) _).comp _
        ((differentiableAt_const 0).tx differentiableAt_id)
  refine (hd.hasFDerivAt.comp_hasDerivAt _ dr).deriv.trans ?_
  rw [(wheel H i).time_deriv hx, Polar.rate, pol_height H, pol_height' H, pol_q' H,
    mul_one, ← area H i hx]; rfl

lemma mixed (hx : rad x = 1) (w : V 3) :
    bil (G S.g i (pt 0.1 x)) T (tx 0 w) = -S.b i (S.p.c i) * (x ⬝ᵥ w) := by
  have p := wheel H i
  refine (p.radial 0 (p.rad_unit hx) w).trans ?_
  rw [pol_sign H, pol_height' H, one_mul, neg_one_mul, dir_smul p.pos, dir_eq hx,
    ← area H i hx]; rfl

public lemma scale_eq (hx : rad x = 1) :
    scale S.g i x = S.b i (S.p.c i) := by
  change -(sp (G S.g i _ 0) ⬝ᵥ _) = _
  rw [← bil_T, mixed H i hx, rad_eq_one.mp hx, mul_one, neg_neg]

omit H in
lemma dy_zero (hx : rad x = 1) {r : ℝ} (hr : 0 < r) {w : V 3} (hw : x ⬝ᵥ w = 0) :
    (polar S i).dy (r • x) (wing w) = 0 ∧ (polar S i).ds (r • x) (wing w) = 0 := by
  simp [Polar.ds, Polar.dy, wing, dir_smul hr, dir_eq hx, dotProduct_smul, hw]

public lemma crown (x : V 3) (hx : rad x = 1) : Crown S.g i x where
  slope_ne := by
    rw [slope_eq H i hx]
    exact (mul_pos (H.b_pos (H.c_lt_top i)) (mul_pos (by norm_num) (H.pair.κ_pos i))).ne'
  scale_ne := by rw [scale_eq H i hx]; exact (H.b_pos (H.c_lt_top i)).ne'
  mixed w := by rw [mixed H i hx, scale_eq H i hx]
  cross {w} hw := by
    have p := wheel H i
    filter_upwards [lt_mem_nhds p.pos, p.zone.mem_nhds p.here] with r hr hi
    have e : rad (r • x) = r := by rw [rad_smul, abs_of_pos hr, hx, mul_one]
    obtain ⟨a, b⟩ := dy_zero (S := S) i hx hr hw
    rw [pt, (p.fits (e.symm ▸ hi) (rad_pos_iff.mp (e.symm ▸ hr))).eq,
      Polar.form, a, b]
    simp [ang, T]
  angular {_ w} _ hw := by
    have p := wheel H i
    obtain ⟨a, b⟩ := dy_zero (S := S) i hx p.pos hw
    rw [scale_eq H i hx, ← area H i hx, pt, (p.at_fits 0 (p.rad_unit hx)).eq]
    congr 1
    rw [Polar.form, a, b, ang, p.rad_unit hx, dir_smul p.pos, dir_eq hx, wing, wing,
      sp_tx, sp_tx, smul_dotProduct, dotProduct_smul, dotProduct_smul, dotProduct_smul, hw]
    simp only [smul_eq_mul]
    ring

public lemma still [Sheet.CSSAPI] : Still S.g i where
  crown := crown H i
  css := (wheel H i).css
  strict := (wheel_round H i).2 _
  zero x _ := (wheel H i).wind x

end

/-!
## Angular wind reading in a polar frame

The two components tangential to the sphere are simply `-v_A/(2κ) - Z_A`
in area-normalized EF components. Subscript on v denotes angular derivative;
Z collects the metric's mixed perturbation in that frame.
-/

section

open Bichar Cyl Sphere Sphere.Exact Geometry _root_.Filter _root_.Set
open Real (exp)
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
  FastInstances FastInstances.Elementwise
sb_fix_matrix

lemma dot_grad (f : V 3 → ℝ) (x v) :
    v ⬝ᵥ grad f x = fderiv ℝ (f ∘ dir) x v := by
  let L := fderiv ℝ (f ∘ dir) x
  change ∑ j, v j • L (Pi.single j 1) = L v
  simp_rw [← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one, ← map_sum, Finset.univ_sum_single]

public lemma tangent (g h : Fabric) (i : Bool) {x : V 3} (hx : rad x = 1) :
    x ⬝ᵥ read g h i x = 0 := by
  rw [read, dotProduct_sub, dot_grad]
  have : x ⬝ᵥ drag g h i x = 0 := by
    simp [drag, dotProduct_smul, dotProduct_sub, rad_eq_one.mp hx]
    rw [dotProduct_comm]; simp
  rw [this, sub_zero]
  let f := displacement g h i ∘ dir
  by_cases hd : DifferentiableAt ℝ f x
  · have e := (hasDerivAt_id' (1 : ℝ)).smul_const x
    rw [one_smul] at e
    have h := hd.hasFDerivAt.comp_hasDerivAt_of_eq 1 e (one_smul _ _).symm
    refine h.unique ((hasDerivAt_const _ (f x)).congr_of_eventuallyEq ?_)
    filter_upwards [lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with r hr
    simp [f, dir_smul hr]
  · rw [fderiv_zero_of_not_differentiableAt hd]; rfl

public lemma target {g h : Fabric}
    (goal : ∀ i q, (SO.up q)ᵀ *ᵥ read g h i (SO.ang q) = SO.up q 0) :
    GoodRead g h := by
  apply GoodRead.exact_aim
  intro i x hx
  obtain ⟨q, rfl⟩ := SO.exists_ang hx
  rw [← q.up_down (tangent g h i hx), goal, aim,
    show q.up 0 = q.upᵀ *ᵥ Pi.single 0 1 by rw [Matrix.mulVec_single_one]; rfl,
    eq_sub_iff_add_eq, ← dotProduct_single_one (v := q.ang)]
  exact q.decomp _

variable {S : Box} (H : S.High 20) (i : Bool) (g : SO)

lemma a_cut : S.a i (cut S i) = S.b i (S.p.c i) := by
  simp [Box.a, cut, Box.b]

include H

lemma cut_read (h : Fabric) (s : ℝ) (w : V 2) :
    bil ((S.panel i).read (met h) (cut S i) g) (Pi.single 0 1) (pack4 s 0 w) =
      bil (G h i (pt 0.1 g.ang)) T (tx s ((0.1 : ℝ) • (g.up *ᵥ w))) := by
  have ht : (cut S i).2 < S.top i := H.c_lt_top i
  have r := (H.good ht).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  have e : (S.portal i).radius (cut S i).2 = 0.1 := H.radius_c i
  have p : (S.portal i).panel.atFrame (cut S i) g = pt 0.1 g.ang := by
    rw [Panel.atFrame, Portal.panel_point, e]
    simp [cut, pt]
  rw [Panel.read, S.atFrame, H.frame ht, pull_mul, pull_into, p]
  rw [bil_pull, single_pack4_zero, r.frame_mulVec, r.frame_mulVec, H.σ, e]
  simp [pt, G, T]

lemma cut_disp (h : Fabric) (v : SO → ℝ)
    (ss : ∀ g, (S.panel i).read (met h) (cut S i) g 0 0 = S.a i (cut S i) * v g) :
    v g = -(2 * S.p.κ i) * displacement S.g h i g.ang := by
  have r := cut_read H i g h 1 0
  rw [← single_pack4_zero, bil_single, ss, a_cut, Matrix.mulVec_zero, smul_zero,
    show (tx 1 0 : V 4) = T from rfl, bil_TT, G] at r
  have hb := (H.b_pos (H.c_lt_top i)).ne'
  have hk := (H.pair.κ_pos i).ne'
  rw [displacement, slope_eq H i g.rad_ang, ← r]
  field_simp

omit H in lemma frameDot (x : V 3) (j : Fin 2) :
    (g.upᵀ *ᵥ x) j = (g.up *ᵥ Pi.single j 1) ⬝ᵥ x := by
  rw [Matrix.mulVec_single_one]; rfl

lemma cut_drag (h : Fabric) (Z : SO → V 2)
    (sa : ∀ g (j : Fin 2), (S.panel i).read (met h) (cut S i) g 0 j.succ.succ =
      S.a i (cut S i) * Z g j) :
    g.upᵀ *ᵥ drag S.g h i g.ang = Z g := by
  funext j
  have d := wing_drag h (crown H i _ g.rad_ang).scale_ne (g.up *ᵥ Pi.single j 1)
  have r := cut_read H i g h 0 (Pi.single j 1)
  rw [proj_eq (g.ang_dot_up _), scale_eq H i g.rad_ang] at d
  rw [← single_pack4_succ_succ, bil_single, sa, a_cut] at r
  rw [frameDot, dotProduct_comm]
  exact mul_left_cancel₀ (H.b_pos (H.c_lt_top i)).ne' (r.trans d).symm

omit H in public lemma cd3 {h : Fabric} (cd : ∀ x ∈ X, ContDiffAt ℝ 3 h x) :
    ContDiff ℝ 3 (G h i) :=
  contDiff_back (by decide)
    (fun _ hx => (contDiffAt_face (by decide) hx (cd _ (turn_mem.mpr hx))).contDiffWithinAt) _

lemma g_cd3 : ContDiff ℝ 3 (G S.g i) := (g_cd H i).of_le (by decide)

public lemma ef (h : Fabric)
    (cd : ∀ x ∈ X, ContDiffAt ℝ 3 h x)
    (v : SO → ℝ) (Z : SO → V 2)
    (ss : ∀ g, (S.panel i).read (met h) (cut S i) g 0 0 = S.a i (cut S i) * v g)
    (sa : ∀ g (j : Fin 2), (S.panel i).read (met h) (cut S i) g 0 j.succ.succ =
      S.a i (cut S i) * Z g j) :
    g.upᵀ *ᵥ read S.g h i g.ang = framed (S.p.κ i) v Z g := by
  rw [read, Matrix.mulVec_sub, cut_drag H i g h Z sa, framed]
  congr 1
  let f := displacement S.g h i ∘ dir
  have hd : DifferentiableAt ℝ f (g.param 0) := g.param_zero.symm ▸
    ((crown H i _ g.rad_ang).displacement_cd (g_cd3 H i)
      (cd3 i cd) g.rad_ang).differentiableAt (by decide)
  have ev : (fun ξ => v (g * SO.r ξ)) = (-(2 * S.p.κ i)) • (f ∘ g.param) := by
    funext ξ
    simp [cut_disp H i _ h v ss, f, SO.param, dir_eq (SO.rad_ang _)]
  have dp := (g.contDiff_param (k := 1)).differentiable (by decide) 0
  funext j
  rw [frameDot, dot_grad, Pi.smul_apply, ev, fderiv_const_smul (hd.comp _ dp), fderiv_comp _ hd dp,
    smul_apply, neg_smul (2 * _), neg_smul_neg, inv_smul_smul₀
      (mul_ne_zero (by norm_num) (H.pair.κ_pos i).ne'), ContinuousLinearMap.comp_apply,
    g.param_zero, SO.fderiv_param, SO.c_zero, SO.r_zero, one_smul, mul_one]

/-! ### Neighborhoods -/

open Ultra

public lemma mix {h k : Fabric}
    (ch : IsCd 3 h) (ck : IsCd 3 k) (rh : GoodRead S.g h) (rk : GoodRead S.g k)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    GoodRead S.g (a • h + b • k) :=
  rh.mix rk (crown H) (g_cd3 H)
    (fun i => cd3 i (fun _ hx => ch.contDiffAt hx))
    (fun i => cd3 i (fun _ hx => ck.contDiffAt hx)) ha hb hab
    (fun _ => by simp [G, gi, face_add, face_smul, back_add, back_smul])

omit H

public lemma tiny_ball {n : ℕ} {g : Fabric} {ε : Hy ℝ} {f : Hy Fabric}
    (hε : Near (𝓝 0) ε) (hf : Ev (cdGauge n (f - g) ε)) (hg : IsCd n g) :
    TendsCOn n uf (@f) g X := by
  apply of_cdGauge_tendsto hg
  intro r hr
  exact ((hε.ev (ge_mem_nhds hr)).and hf).mono fun h => CdBall.mono h.2 h.1

public lemma tiny_g {n : ℕ∞ω} {g : Fabric} {f : Hy Fabric}
    (hn : n ≤ ∞) (hf : TendsCOn n uf (@f) g X) (i : Bool) (z : V 4) :
    TendsCAt n uf (fun _ => G f i) (G g i) z :=
  tendsCOn_back hn (tendsCOn_face hn hf i) _ z trivial

public lemma tiny_exists {p : ℝ → Prop}
    (h : ∀ ε : Hy ℝ, Near (𝓝 0) ε → Ev (p ε)) :
    ∃ ε > 0, p ε :=
  (Eventually.and (eventually_mem_nhdsWithin (a := 0) (s := Ioi (0 : ℝ)))
    ((eventually_iff_near.mpr h).filter_mono nhdsWithin_le_nhds)).exists

include H in
public lemma neighborhood {h : Fabric} (ch : IsCd 3 h) (rh : GoodRead S.g h) :
    ∃ ε > 0, ∀ f k, cdGauge 3 (f - S.g) ε → cdGauge 3 (k - h) ε → GoodRead f k := by
  apply tiny_exists
  intro ε hε
  apply ev_forall.mpr; intro f
  apply ev_forall.mpr; intro k
  apply ev_imp.mpr; intro hf
  apply ev_imp.mpr; intro hk
  have cg : IsCd 3 S.g := ⟨H.g_zero, fun hx => (H.g_cd hx).of_le (by decide)⟩
  exact rh.ev (crown H) (tiny_g (by decide) (tiny_ball hε hf cg))
    (tiny_g (by decide) (tiny_ball hε hk ch))

end

/-!
## Gentle rates

Apply the ring criteria to both chambers. The outward collar test in
`Cyl.Base` means rays in this block are automatically past trapped.
Reverse to the D core by the spacetime coordinate change.
-/

section

open Bichar Cyl Sphere Sphere.Exact Geometry _root_.Filter _root_.Set
open Real (exp)
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
  FastInstances FastInstances.Elementwise
sb_fix_matrix
open Geometry.Sheet Flight

variable {S : Box} (H : S.High 20) (i : Bool)
include H

variable [RayAPI] [CSSAPI] [BasinAPI]

public lemma gentle [Damping.CycleAPI] [ReverseAPI] {n : ℕ}
    (hκ : ∀ i, S.p.κ i < 1 / ((n:ℝ) + 5)) :
    Damping.Gentle n S.g := by
  have h i : Damping.Calm (1 / ((n:ℝ) + 5)) (G S.g i) Damping.coreI := by
    have w := ring H i Damping.isCompact_coreI
      (fun x (hx : rad x ≤ 0.138) => hx.trans_lt (by norm_num))
    exact w.calm ((abs_of_pos (H.pair.κ_pos i)).trans_lt (hκ i))
      (w.only (H.pair.κ_pos i).ne')
  exact ⟨H.base false, h false,
    ReverseAPI.calmD H.base (fun _ hx => (H.g_cd hx).of_le (by decide)) (h true)⟩

public lemma arena :
    round.Arena (G S.g i) (Cyl.shift (1:ℕ)) Flight.radius (S.p.κ i) where
  setting := {
    valid := (wheel H i).css.valid
    periodic := (wheel H i).periodic (shift_pos (by decide))
    facing := fun _ _ => by rw [round, sphere_facing]; exact zero_lt_one
    inside := fun _ _ => show (0.1:ℝ) ∈ Ioo 0 0.139 by constructor <;> norm_num
    setup := (H.base i).setup_i
      (fun _ hx => ((face_cd H i _ hx).of_le (by decide)).contDiffWithinAt)
      (by constructor <;> norm_num [Flight.radius])
    cd := fun _ _ => ((g_cd H i).of_le (by decide)).contDiffAt
  }
  gentle := (wheel_round H i).1
  only := by
    let K := {x : V 3 | rad x ≤ Flight.radius}
    have : shell 0 Flight.radius = {z | sp z ∈ K} := Set.ext fun z =>
      and_iff_right (rad_nonneg (sp z))
    rw [this]
    exact (ring H i (isCompact_rad_le _)
      (fun _ h => lt_of_le_of_lt h (by norm_num [Flight.radius]))).only
        (H.pair.κ_pos i).ne'

end

/-!
## Through the pole

Radial ODE facts used with conserved energy and angular momentum in a spherical
chamber. See PRS I.B.5. Includes how the angular variation transmits through the
Cartesian center: on either side of the center, angular variation is affine in
the optical coordinate y. If both vanish at the horizon (one as a past limit and
the other at a finite crossing), then this common expression on the two sides
would make the transverse Jacobi field non-differentiable at center unless
it too vanishes identically.
-/

section

open _root_.Filter _root_.Set
open scoped Topology

/-! ### Radius kink -/

variable {s t : ℝ} {x : ℝ → V 3} {w : V 3}

lemma kink (hx : x s = 0) (hx' : HasDerivAt x w s) (hw : w ≠ 0) :
    ¬DifferentiableAt ℝ (fun t => rad (x t)) s := by
  let r u := rad (x u)
  have hrs : r s = 0 := by simp [r, hx]
  intro hd
  have hm : IsLocalMin r s := Eventually.of_forall fun u =>
    hrs.trans_le (rad_nonneg _)
  have h1 := (hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt).abs
  rw [hm.hasDerivAt_eq_zero hd.hasDerivAt, abs_zero] at h1
  apply (rad_pos_iff.mpr hw).ne
  refine tendsto_nhds_unique h1 ?_
  refine (continuous_rad.continuousAt.tendsto.comp
    (hasDerivAt_iff_tendsto_slope.mp hx')).congr' ?_
  filter_upwards with u
  simp only [Function.comp_apply, slope_def_module, hx, rad_smul, rad_zero, sub_zero,
    smul_eq_mul, abs_mul, abs_of_nonneg (rad_nonneg _)]

lemma kink' (hx : x s = 0) (hx' : HasDerivAt x w s) (hw : w ≠ 0)
    {p : ℝ → V 3} (dp : DifferentiableAt ℝ p s) (K : V 3)
    (h : ∀ᶠ u in 𝓝[≠] s, rad (x u) • K = p u) :
    K = 0 := by
  have hp := tendsto_nhds_unique
    (((continuous_rad.continuousAt.tendsto.comp hx'.continuousAt.tendsto).smul
      (tendsto_const_nhds (x := K))).mono_left nhdsWithin_le_nhds |>.congr' h)
    (dp.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  funext i
  change K i = 0
  by_contra hi
  apply kink hx hx' hw
  refine ((differentiableAt_pi.mp dp i).div_const (K i)).congr_of_eventuallyEq ?_
  filter_upwards [eventually_nhdsWithin_iff.mp h] with u hu
  refine (eq_div_iff hi).mpr (congrFun (show rad (x u) • K = p u from ?_) i)
  obtain rfl | ne := eq_or_ne u s
  · exact hp
  · exact hu ne

/-! ### Angular Jacobi fields -/

@[expose] public def d {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (X : ℝ × ℝ → F) (u : ℝ) := deriv (fun e => X (u, e)) 0

private lemma partial_curve {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → E →L[ℝ] F}
    {L : E →L[ℝ] E →L[ℝ] F} {γ : ℝ → E} {v : E}
    (h : HasDerivAt γ v t) (hf : HasFDerivAt f L (γ t)) (u : E) :
    HasDerivAt (fun t => f (γ t) u) (L v u) t := by
  simpa only [map_zero, add_zero, Function.comp_apply] using
    ((hf.comp_hasDerivAt t h).clm_apply (hasDerivAt_const _ u))

private lemma stripe {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (γ : ℝ → ℝ → E) {v w : E}
    (h : HasDerivAt (γ · t) v s) (k : ∀ s, HasDerivAt (γ s) w t)
    (hf : ContDiffAt ℝ 2 f (γ s t)) :
    HasDerivAt (fun u => deriv (fun x => f (γ u x)) t)
      (fderiv ℝ (fderiv ℝ f) (γ s t) v w) s := by
  apply (partial_curve h _ w).congr_of_eventuallyEq
  · filter_upwards [h.continuousAt.eventually (hf.eventually (by decide))] with u hu
    exact ((hu.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t (k _)).deriv
  · exact ((hf.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)).hasFDerivAt

lemma d_deriv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {X : ℝ × ℝ → F} {u : ℝ} (h : ContDiffAt ℝ 2 X (u, 0)) :
    HasDerivAt (d X) (deriv (fun e => deriv (fun y => X (y, e)) u) 0) u := by
  have dt s t := (hasDerivAt_id' (s:ℝ)).prodMk (hasDerivAt_const s (t:ℝ))
  have dp s t := (hasDerivAt_const _ (s:ℝ)).prodMk (hasDerivAt_id' (t:ℝ))
  rw [(stripe (fun e y => (y, e)) (dp u 0) (dt u) h).deriv,
    h.isSymmSndFDerivAt (by simp) _ _]
  exact stripe Prod.mk (dt u 0) (fun s => dp s 0) h

public lemma mv_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hst : s ≤ t)
    (h : ∀ u ∈ Icc s t, HasDerivAt f 0 u) : f s = f t :=
  (constant_of_has_deriv_right_zero
    (fun u hu => (h u hu).continuousAt.continuousWithinAt)
    (fun u hu => (h u (Ico_subset_Icc_self hu)).hasDerivWithinAt)
    t (right_mem_Icc.mpr hst)).symm

lemma both_zero (hst : s < t) {f : ℝ → V 3}
    (hl : Tendsto f atBot (𝓝 0)) (ht : f t = 0)
    (h : ∀ u ≤ t, u ≠ s → HasDerivAt f 0 u)
    (u) (lt : u ≤ t) (ne : u ≠ s) :
    f u = 0 := by
  rcases ne.lt_or_gt with ult | ugt
  · refine tendsto_nhds_unique ?_ hl
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_le_atBot u] with a ha
    exact (mv_zero ha (fun x hx => h x (hx.2.trans (ult.trans hst).le)
      (hx.2.trans_lt ult).ne)).symm
  · exact (mv_zero lt (fun x hx => h x hx.2 (ugt.trans_le hx.1).ne')).trans ht

def project (n : V 3) (x : V 3) := x - (n ⬝ᵥ x) • n

lemma proj_neg (n x) : project (-n) x = project n x := by
  rw [project, neg_dotProduct, neg_smul_neg]; rfl

variable {X : ℝ × ℝ → V 3} {n : V 3}

lemma proj_d (h : ContDiffAt ℝ 2 X (s, 0)) (hne : X (s, 0) ≠ 0)
    (hd : dir (X (s, 0)) = n ∨ dir (X (s, 0)) = -n) :
    rad (X (s, 0)) • d (dir ∘ X) s = project n (d X s) := by
  have df : HasDerivAt (fun e => X (s, e)) (d X s) 0 :=
    ((h.differentiableAt (by decide)).comp _
      ((differentiableAt_const s).prodMk differentiableAt_id)).hasDerivAt
  have hk : d (dir ∘ X) s = _ :=
    ((differentiableAt_dir hne).hasFDerivAt.comp_hasDerivAt 0 df).deriv
  rw [hk, fderiv_dir hne, smul_inv_smul₀ (rad_pos_iff.mpr hne).ne']
  change project _ _ = _
  rcases hd with hd|hd
  · rw [hd]
  rw [hd, proj_neg]

/-- Transmission rule. The trajectory (`X` at perturbation zero) passes through
the center at s with nonzero speed. At other times its direction is ±n, and y
is its optical height. The angular velocity law is used here via `law`, the
response of angular velocity to a perturbation, factored through unperturbed
height velocity. If the angular displacement response `d` vanishes at both
endpoint heights c (past limit and finite crossing), then K vanishes. -/
public theorem pole_test {y : ℝ → ℝ} {c b : ℝ} (hst : s < t) (K : V 3)
    (hx : X (s, 0) = 0) (hx' : HasDerivAt (fun u => X (u, 0)) w s) (hw : w ≠ 0)
    (cd : ∀ u ≤ t, ContDiffAt ℝ 2 X (u, 0))
    (near : ∀ᶠ u in 𝓝[≠] s, rad (X (u, 0)) * (y u + 1) = b)
    (hc : c ≠ -1) (y_lim : Tendsto y atBot (𝓝 c)) (y_t : y t = c)
    (d_lim : Tendsto (d (dir ∘ X)) atBot (𝓝 0))
    (d_t : d (dir ∘ X) t = 0)
    (off : ∀ u ≤ t, u ≠ s → X (u, 0) ≠ 0 ∧
      (dir (X (u, 0)) = n ∨ dir (X (u, 0)) = -n))
    (law : ∀ u ≤ t, u ≠ s → ∃ v, HasDerivAt y v u ∧
      HasDerivAt (fun e => deriv (fun r => dir (X (r, e))) u) (v • K) 0) :
    K = 0 := by
  have hz : ∀ u ≤ t, u ≠ s → d (dir ∘ X) u - (y u - c) • K = 0 := by
    apply both_zero hst
    · simpa only [sub_self, zero_smul] using d_lim.sub ((y_lim.sub_const c).smul_const K)
    · rw [d_t, y_t, sub_self, zero_smul, sub_self]
    intro u hu hn
    obtain ⟨v, dy, hv⟩ := law u hu hn
    have h := d_deriv ((contDiffAt_dir (off u hu hn).1).comp _ (cd u hu))
    simp only [Function.comp_apply, hv.deriv] at h
    rw [← sub_self (v • K)]
    exact h.sub ((dy.sub_const c).smul_const K)
  have df := (d_deriv (cd _ hst.le)).differentiableAt
  have dp : DifferentiableAt ℝ (fun u => project n (d X u)) s :=
    df.sub (((differentiableAt_const n).dotProduct df).smul_const n)
  refine (smul_eq_zero.mp (kink' hx hx' hw (dp.const_sub (b • K))
    ((c + 1) • K) ?_)).resolve_left (fun h => hc (eq_neg_of_add_eq_zero_left h))
  filter_upwards [near, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hst)]
    with u hu hn (hut : u ≤ t)
  rw [← proj_d (cd u hut) (off u hut hn).1 (off u hut hn).2,
    sub_eq_zero.mp (hz u hut hn), ← hu, mul_smul, ← smul_sub, ← sub_smul,
    show y u + 1 - (y u - c) = c + 1 by abel]

/-! ### Central radial paths -/

lemma endpoint (hst : s < t) (hx : x s = 0) (hv : HasDerivAt x w s) (hw : w ≠ 0)
    (hc : ContinuousOn x (Icc s t))
    (rd : ∀ u ∈ Icc s t, x u ≠ 0 → ∃ v, HasDerivAt (rad ∘ x) v u ∧ v ≠ 0) :
    x t ≠ 0 ∧ ∃ v, HasDerivAt (rad ∘ x) v t ∧ 0 < v := by
  obtain ⟨u, hu, he⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hst.le)
    (continuous_rad.comp_continuousOn hc)
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hv).mono_left (nhdsGT_le_nhdsNE s)
  obtain ⟨a, ha, hna⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hst)).and (hslope.eventually_ne hw)).exists
  have hxa : x a ≠ 0 := fun e => hna (by rw [slope_def_module, e, hx, sub_zero, smul_zero])
  have hxu := rad_pos_iff.mp ((rad_pos_iff.mpr hxa).trans_le (he (Ioo_subset_Icc_self ha)))
  have hsu := hu.1.lt_of_ne (fun e => hxu (e ▸ hx))
  obtain ⟨v, hd, hn⟩ := rd u hu hxu
  rcases hu.2.lt_or_eq with hut | rfl
  · exact (hn ((he.isLocalMax (Icc_mem_nhds hsu hut)).hasDerivAt_eq_zero hd)).elim
  refine ⟨hxu, _, hd, lt_of_le_of_ne' (ge_of_tendsto
    ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsLT_le_nhdsNE _)) ?_) hn⟩
  filter_upwards [Ioo_mem_nhdsLT hsu] with c hc
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (he (Ioo_subset_Icc_self hc)))
    (sub_nonpos.mpr hc.2.le)

lemma radial_pos (hst : s < t) (hx : x s = 0) (hv : HasDerivAt x w s) (hw : w ≠ 0)
    (hc : ContinuousOn x (Icc s t))
    (hd : ∀ u ∈ Icc s t, x u ≠ 0 → (∃ v, HasDerivAt (rad ∘ x) v u ∧ v ≠ 0) ∧
      HasDerivAt (dir ∘ x) 0 u) :
    dir (x t) = dir w ∧ x t ≠ 0 ∧ ∃ v, HasDerivAt (rad ∘ x) v t ∧ 0 < v := by
  have H (u) (hu : u ∈ Ioc s t) := endpoint hu.1 hx hv hw
    (hc.mono (Icc_subset_Icc_right hu.2))
    (fun _ h ne => (hd _ (Icc_subset_Icc_right hu.2 h) ne).1)
  refine ⟨?_, H _ ⟨hst, le_rfl⟩⟩
  refine tendsto_nhds_unique ?_ ((differentiableAt_dir hw).continuousAt.tendsto.comp
    ((hasDerivAt_iff_tendsto_slope.mp hv).mono_left (nhdsGT_le_nhdsNE _)))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hst] with u hu
  rw [Function.comp_apply, slope_def_module, hx, sub_zero,
    dir_smul (inv_pos.mpr (sub_pos.mpr hu.1))]
  refine (mv_zero (f := dir ∘ x) hu.2.le fun a ha => ?_).symm
  have hb := hu.1.trans_le ha.1
  exact (hd _ ⟨hb.le, ha.2⟩ (H _ ⟨hb, ha.2⟩).1).2

lemma neg_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {v : E} (h : HasDerivAt f v (-t)) :
    HasDerivAt (fun u => f (-u)) (-v) t := by
  have dh := h.scomp t (hasDerivAt_id' t).neg
  rw [neg_one_smul] at dh
  exact dh

/-- Continue a center-launched path with stationary angle
and non-stationary radius through a given interval. -/
public lemma radial_path (hne : t ≠ s) (hx : x s = 0) (hv : HasDerivAt x w s) (hw : w ≠ 0)
    (hc : ContinuousOn x (uIcc s t))
    (hd : ∀ u ∈ uIcc s t, x u ≠ 0 → (∃ v, HasDerivAt (rad ∘ x) v u ∧ v ≠ 0) ∧
      HasDerivAt (dir ∘ x) 0 u) :
    let a : ℝ := if s < t then 1 else -1
    x t ≠ 0 ∧ dir (x t) = a • dir w ∧ ∃ v, HasDerivAt (rad ∘ x) v t ∧ 0 < a*v := by
  dsimp only
  rcases lt_or_gt_of_ne hne.symm with h | h
  · rw [uIcc_of_le h.le] at hc hd
    obtain ⟨hd, hn, h'⟩ := radial_pos h hx hv hw hc hd
    simp only [ite_eq_left h, one_smul, one_mul]
    exact ⟨hn, hd, h'⟩
  rw [uIcc_of_ge h.le] at hc hd
  have hm : MapsTo (fun u => -u) (Icc (-s) (-t)) (Icc t s) :=
    fun _ hu => ⟨le_neg.mp hu.2, neg_le.mp hu.1⟩
  obtain ⟨he, hn, v, hdv, hv⟩ := radial_pos (x := fun u => x (-u))
    (neg_lt_neg h) (by rw [neg_neg, hx]) (neg_deriv (by rw [neg_neg]; exact hv))
    (neg_ne_zero.mpr hw) (hc.comp continuous_neg.continuousOn hm)
    (fun _ hu ne => by
      obtain ⟨⟨v, hdv, hv⟩, hθ⟩ := hd _ (hm hu) ne
      have hθ := neg_deriv hθ
      rw [neg_zero] at hθ
      exact ⟨⟨_, neg_deriv hdv, neg_ne_zero.mpr hv⟩, hθ⟩)
  rw [neg_neg] at he hn
  rw [dir_neg] at he
  rw [ite_eq_right h.not_gt, neg_one_smul]
  refine ⟨hn, he, -v, ?_, by rw [neg_one_mul, neg_neg]; exact hv⟩
  have d := neg_deriv hdv
  simp only [Function.comp_apply, neg_neg] at d
  exact d

end

/-!
## Rays from center

Their labels and spatial directions are (signed) launch directions throughout the
polar belt. Also the angular linearization at such a meridian, up to a scalar,
is just the variation in conserved angular momentum.
-/

section

open Bichar Cyl Sphere Sphere.Exact Geometry _root_.Filter _root_.Set
open Real (exp)
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
  FastInstances FastInstances.Elementwise
sb_fix_matrix

variable {S : Box} (H : S.High 20) {i : Bool}
  {s u t : ℝ} {e : Phase} {p : V 3}

local notation "P" => polar S i
local notation "M" => G S.g i

public abbrev belt14 := belt (Iio 0.14)
public abbrev field139 := shell 0 Flight.radius

public lemma widen : field139 ⊆ belt14 :=
  fun _ h => h.2.trans_lt (by norm_num [Flight.radius])

public lemma open14 : IsOpen belt14 := open_belt isOpen_Iio

include H

public lemma lit (h : Through M belt14 s e t) (hne : (ray M s e t).1 ≠ 0) :
    (P).Lit M t (ray M s e t) :=
  ⟨(wheel H i).fits (belt_tx.mp h.finish) hne, h.lives.finish⟩

public lemma angle_deriv (h : Through M belt14 s e t) (hne : (ray M s e t).1 ≠ 0) :
    HasDerivAt (fun u => dir (ray M s e u).1)
      ((P).factor M t (ray M s e t) • (J e ⨯₃ dir (ray M s e t).1)) t := by
  rw [← (chamber H i).J_const h, ← (lit H h hne).velocity_dir, vec, sp_tang]
  exact (differentiableAt_dir hne).hasFDerivAt.comp_hasDerivAt _ h.lives.deriv.fst

public lemma speed_sq (h : Through M belt14 s e t) (hne : (ray M s e t).1 ≠ 0)
    (hj : J e = 0) :
    (P).speed M t (ray M s e t) ^ 2 =
      ((P).factor M t (ray M s e t) * energy M s e) ^ 2 := by
  rw [(lit H h hne).speed_sq, energy_const (wheel H i).steady h.lives,
    (chamber H i).J_const h, hj, rad_zero, mul_pow]
  ring

/-! ### Rays from center -/

public lemma energy_center (hp : (s, (0, p)) ∈ domain M) :
    0 < energy M s (0, p) := by
  have a := wav_dot hp.1.sliced hp.2 (tx 1 0)
  rw [Bichar.dot_tx, dotProduct_zero, add_zero, mul_one, center H, tang,
    tx_zero, tx_zero, sp_tx, sp_tx, dotProduct_zero, mul_zero, add_zero, one_mul, mul_neg_one] at a
  rw [energy, cov, a]
  exact mul_pos_of_neg_of_neg (aff_neg hp.1.sliced hp.2)
    (neg_lt_zero.mpr (sq_pos_of_pos (H.C_pos i)))

public lemma launch (hp : (s, (0, p)) ∈ domain M) :
    let v := (field M (s, (0, p))).1
    v ≠ 0 ∧ dir v = -dir p := by
  let v := (field M (s, (0, p))).1
  let c := aff (M (tx s 0)) p * (S.C i ^ 2 * Box.speed⁻¹ ^ 2)
  have hv : p = c • v := by
    apply dot_inj
    intro x
    have a := wav_dot hp.1.sliced hp.2 (tx 0 x)
    rw [dot_tx_zero, sp_wav, center H, sp_tang, tx_zero, sp_tx, mul_zero,
      neg_zero, zero_add] at a
    rw [dotProduct_comm, a, dotProduct_smul, smul_eq_mul, dotProduct_comm x,
      ← mul_assoc (S.C i ^ 2), ← mul_assoc]; rfl
  have hc : c < 0 := mul_neg_of_neg_of_pos (aff_neg hp.1.sliced hp.2)
    (mul_pos (sq_pos_of_pos (H.C_pos i)) (sq_pos_of_pos (inv_pos.mpr Box.speed_pos)))
  constructor
  · intro h
    apply hp.2
    exact hv.trans (by rw [show v = 0 from h, smul_zero])
  · change dir v = _
    rw [← dir_neg, hv, ← neg_smul, dir_smul (neg_pos.mpr hc)]

local notation "x" => ray (G S.g i) s (0, p)

@[expose] public def side (s t : ℝ) : ℝ := if s < t then 1 else -1

public lemma meridian (h : Through M belt14 s (0, p) t) (hne : t ≠ s) :
    (x t).1 ≠ 0 ∧ dir (x t).1 = side s t • (-dir p) ∧
    (P).speed M t (x t) = side s t * ((P).factor M t (x t) * energy M s (0, p)) := by
  have hp := h.lives.start
  have hj : J (0, p) = 0 := by simp [J]
  have he := energy_center H hp
  have hd := (lives_refl hp).deriv.fst
  rw [ray_self] at hd
  obtain ⟨hn, ha, v, dr, hv⟩ := radial_path hne (by rw [ray_self]) hd (launch H hp).1
    (fun _ hu => (h.sub hu).lives.deriv.continuousAt.fst.continuousWithinAt)
    (fun u hu hn => by
      have ht := h.sub hu
      have a := angle_deriv H ht hn
      simp only [hj, zero_cross, smul_zero] at a
      refine ⟨⟨_, rad_deriv ht.lives hn, fun heq => ?_⟩, a⟩
      have s := speed_sq H ht hn hj
      rw [Polar.speed, Polar.dy, heq, mul_zero, sq, mul_zero] at s
      exact (sq_pos_of_pos (mul_pos (lit H ht hn).positive he)).ne s)
  rw [(launch H hp).2] at ha
  refine ⟨hn, ha, ?_⟩
  have hpos : 0 < side s t * (P).speed M t (x t) := by
    rw [Polar.speed, Polar.dy, ← dr.unique (rad_deriv h.lives hn), mul_left_comm]
    exact mul_pos (H.height_deriv _ (rad_pos_iff.mpr hn)) hv
  have sq : side s t ^ 2 = 1 := by unfold side; split <;> norm_num
  have eq := (sq_eq_sq₀ hpos.le (mul_pos (lit H h hn).positive he).le).mp
    (by rw [mul_pow, sq, one_mul, speed_sq H h hn hj])
  rw [← eq, ← mul_assoc, ← pow_two, sq, one_mul]

public lemma future (h : Through M belt14 s (0, p) t) (hr : rad (x t).1 = 0.1) :
    s < t := by
  have hn := rad_pos_iff.mp (hr.symm ▸ (wheel H i).pos)
  have hl := lit H h hn
  have e := hl.time
  have hne : t ≠ s := by rintro rfl; exact hn (by rw [ray_self])
  rw [pol_sign H, (wheel H i).at_zero hr, mul_zero, zero_mul, sub_zero, one_mul,
    energy_const (wheel H i).steady h.lives, (meridian H h hne).2.2] at e
  have hs := (mul_eq_right₀ (mul_pos hl.positive (energy_center H h.lives.start)).ne').mp e.symm
  exact of_not_not fun hh => (by norm_num : (-1 : ℝ) ≠ 1) ((ite_eq_right hh).symm.trans hs)

/-! ### Angular variation at any radial ray -/

omit H in lemma factor_diff {q : Polar} {m : Met} (a : q.Lit m t e) :
    DifferentiableAt ℝ (q.factor m t) e := by
  let z (f : Phase) := tx t f.1
  have d : DifferentiableAt ℝ z e := (differentiableAt_const t).tx differentiableAt_fst
  have dg := (a.dom.1.cd.differentiableAt (by decide)).comp (f := z) e d
  have db := a.area.comp (f := z) e d
  have da := ((cd_aff a.dom.1.sliced a.dom.2).differentiableAt
    (by decide : (1 : ℕ∞ω) ≠ 0)).comp (f := fun f => (m (z f), f.2)) e
      (dg.prodMk differentiableAt_snd)
  exact (da.mul db).neg.inv (neg_ne_zero.mpr (mul_ne_zero a.aff.ne a.pos.ne'))

omit H in
lemma product_d {j n : ℝ → V 3} {k : ℝ → ℝ} {w : V 3}
    (dj : HasDerivAt j w 0) (hj : j 0 = 0)
    (dn : DifferentiableAt ℝ n 0) (dk : DifferentiableAt ℝ k 0) :
    HasDerivAt (fun b => k b • (j b ⨯₃ n b)) (k 0 • (w ⨯₃ n 0)) 0 := by
  simpa only [hj, zero_cross, smul_zero, add_zero] using!
    dk.hasDerivAt.smul (hasDerivAt_cross dj dn.hasDerivAt)

public lemma variation {f : ℝ → Phase} {w : V 3}
    (h : Through M belt14 s (f 0) t) (hne : (ray M s (f 0) t).1 ≠ 0)
    (df : DifferentiableAt ℝ f 0) (dj : HasDerivAt (J ∘ f) w 0) (hz : J (f 0) = 0) :
    HasDerivAt (fun b => deriv (fun u => dir (ray M s (f b) u).1) t)
      ((P).factor M t (ray M s (f 0) t) • (w ⨯₃ dir (ray M s (f 0) t).1)) 0 := by
  let r b := ray M s (f b) t
  have dr : DifferentiableAt ℝ r 0 :=
    (phaseD_deriv h.lives.cd1).differentiableAt.comp 0 df
  have dn := (differentiableAt_dir hne).comp (f := fun b => (r b).1) 0 dr.fst
  have dk := (factor_diff (lit H h hne)).comp (f := r) 0 dr
  refine (product_d dj hz dn dk).congr_of_eventuallyEq ?_
  filter_upwards [(continuousAt_const.prodMk
      (df.continuousAt.prodMk continuousAt_const)).eventually (h.eventually open14),
    dr.fst.continuousAt.eventually_ne hne] with b hb hne
  exact (angle_deriv H hb hne).deriv

/-! ### Rank from angular readings -/

omit H

public lemma read_rank {a : ℝ} {v w : V 3} (hp : rad p = 1) (hv : p ⬝ᵥ v = 0)
    (ha : a ≠ 0) {f : V 3 → V 3}
    (he : f =ᶠ[𝓝 p] fun q => a • dir q)
    (hd : HasDerivAt (fun b : ℝ => f (p + b • v)) w 0) (hz : w = 0) : v = 0 := by
  have hne := rad_pos_iff.mp (hp.symm ▸ zero_lt_one)
  have r := ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add p
  have rp : p = p + (0 : ℝ) • v := by simp
  have t : Tendsto (fun b : ℝ => p + b • v) (𝓝 0) (𝓝 p) :=
    by simpa only [zero_smul, add_zero] using r.continuousAt.tendsto
  have h := hd.unique (((differentiableAt_dir hne).hasFDerivAt.comp_hasDerivAt_of_eq
    0 r rp).const_smul a |>.congr_of_eventuallyEq (t.eventually he))
  rw [hz, fderiv_dir hne, one_smul, hp, dir_eq hp, hv, zero_smul, sub_zero, inv_one,
    one_smul] at h
  exact (smul_eq_zero.mp h.symm).resolve_left ha

public lemma dir_rank {a : ℝ} {v : V 3} (hp : rad p = 1) (hv : p ⬝ᵥ v = 0)
    (ha : a ≠ 0) {f : V 3 → V 3}
    (he : dir ∘ f =ᶠ[𝓝 p] fun q => a • dir q) (hn : f p ≠ 0)
    (hd : HasDerivAt (fun b : ℝ => f (p + b • v)) 0 0) : v = 0 :=
  read_rank hp hv ha he
    ((differentiableAt_dir hn).hasFDerivAt.comp_hasDerivAt_of_eq 0 hd (by simp)) (map_zero _)

public lemma vertical_d {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Phase → E} {L : Phase →L[ℝ] E} (df : HasFDerivAt f L e) (v) :
    HasDerivAt (fun b : ℝ => f (e.1, e.2 + b • v)) (L (0, v)) 0 :=
  df.comp_hasDerivAt_of_eq 0 ((hasDerivAt_const _ _).prodMk
    (by simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add e.2))
    (by simp)

include H

public lemma lens (hp : rad p = 1) (h : Through M belt14 s (0, p) t) (hne : t ≠ s) :
    Lens M s (0, p) t := by
  intro v hv hz
  have dh := deriv_fst (vertical_d (phaseD_deriv h.lives.cd1) v)
  rw [hz] at dh
  have ha : -side s t ≠ 0 := by unfold side; split <;> norm_num
  refine dir_rank (f := fun q => (ray M s (0, q) t).1) hp hv ha ?_ (meridian H h hne).1 dh
  filter_upwards [(continuousAt_const.prodMk
    ((continuousAt_const.prodMk continuousAt_id).prodMk continuousAt_const)).eventually
      (h.eventually open14)] with q hq
  rw [neg_smul, ← smul_neg]
  exact (meridian H hq hne).2.1

/-! ### Past labels -/

open Geometry.Sheet
variable [CSSAPI]

public lemma project_eq (hne : (ray M s e t).1 ≠ 0) :
    round.project M s e t = dir (ray M s e t).1 :=
  ((wheel H i).step _ _ _ (rad_angle _)).trans (angle_eq_dir hne)

public lemma label_of_const {w : V 3}
    (h : ∀ᶠ t in atBot, (ray M s e t).1 ≠ 0 ∧ dir (ray M s e t).1 = w) :
    round.label M s e = w := by
  apply Tendsto.limUnder_eq
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h] with t ht using ((project_eq H ht.1).trans ht.2).symm

omit H [CSSAPI] in
lemma ball_center : rad (0 : V 3) ≤ Flight.radius := by norm_num [Flight.radius]

variable [RayAPI] [BasinAPI]

public lemma label_center (hp : p ≠ 0) :
    round.label M s (0, p) = dir p := by
  apply label_of_const H
  filter_upwards [eventually_lt_atBot s] with t ht
  have h := (arena H i).through_past (e := (0, p)) ball_center hp t ht.le
  obtain ⟨hn, hd, _⟩ := meridian H (h.mono widen) ht.ne
  exact ⟨hn, hd.trans (by rw [side, ite_eq_right ht.not_gt, neg_one_smul, neg_neg])⟩

variable [LabelAPI]

public lemma rank_center (hp : rad p = 1) :
    round.SkyRank M s (0, p) := by
  intro v hv hz
  have hn := rad_pos_iff.mp (hp.symm ▸ zero_lt_one)
  have a := arena H i
  have hd : DifferentiableAt ℝ (round.label M s) (0, p) :=
    ((a.labeling.label_cd (a.approaches s (e := (0, p)) ball_center hn)).differentiableAt
      (by decide)).comp (0, p) ((differentiableAt_const s).prodMk differentiableAt_id)
  refine read_rank (f := fun q => round.label M s (0, q)) hp hv one_ne_zero ?_
    (vertical_d hd.hasFDerivAt v) hz
  filter_upwards [eventually_ne_nhds hn] with q hq
  rw [label_center H hq, one_smul]

end

/-!
## Rank at the crossing

The meridian ray from center, when it reaches the similarity horizon, also has
full vertical-to-past-label rank there. Use transmission of angular Jacobi fields:
if the vertical variation were to have vanishing past label, the angular displacement
variation on each side of center would have exactly the same profile, linear in y-c.
Incompatible at center in Cartesian coordinates unless zero.
-/

section

open Bichar Cyl Sphere Sphere.Exact Geometry _root_.Filter _root_.Set
open Real (exp)
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
  FastInstances FastInstances.Elementwise
sb_fix_matrix
open Geometry.Sheet

structure Crossing (S : Box) (i : Bool) (s t : ℝ) (p : V 3) (e : Phase) : Prop where
  H : S.High 20
  lt : s < t
  rad_eq : rad e.1 = 0.1
  launch_eq : ray (G S.g i) t e s = (0, p)
  past : ∀ u ≤ t, Through (G S.g i) belt14 t e u
  app : round.Approaches (G S.g i) t e

def perturb (e : Phase) (v : V 3) (b : ℝ) : Phase := (e.1, e.2 + b • v)

@[simp] lemma initial (e : Phase) (v : V 3) : perturb e v 0 = e := by simp [perturb]

lemma dJ (e : Phase) (v : V 3) :
    HasDerivAt (J ∘ perturb e v) (-(e.1 ⨯₃ v)) 0 := by
  have h := hasDerivAt_cross (hasDerivAt_const (0:ℝ) e.1)
    (((hasDerivAt_id' _).smul_const v).const_add e.2)
  rw [zero_cross, zero_add, one_smul] at h
  exact h.neg

lemma perturb_cd (e : Phase) (v : V 3) : ContDiff ℝ 2 (perturb e v) :=
  contDiff_const.prodMk (contDiff_const.add (contDiff_id.smul contDiff_const))

lemma detect {e : Phase} {v : V 3} (hx : e.1 ≠ 0) (hp : e.2 ≠ 0) (hj : J e = 0)
    (hv : e.2 ⬝ᵥ v = 0) (hk : (-(e.1 ⨯₃ v)) ⨯₃ dir e.1 = 0) :
    v = 0 := by
  rw [J, neg_eq_zero] at hj
  have h := cross_cross_eq_smul_sub_smul e.1 e.2 v
  rw [hj, zero_cross, hv, zero_smul, sub_zero] at h
  have hv := (smul_eq_zero.mp h.symm).resolve_right hp
  rw [← neg_one_smul ℝ _, smul_cross, neg_one_smul, neg_eq_zero, cross_cross_eq_smul_sub_smul, dotProduct_comm e.1,
    Polar.dir_x, dir, dotProduct_smul, dotProduct_comm v, hv, smul_zero, zero_smul,
    sub_zero] at hk
  exact (smul_eq_zero.mp hk).resolve_left (rad_pos_iff.mpr hx).ne'

namespace Crossing
open scoped DecArith RealArith

variable {S : Box} {i : Bool} {s t u : ℝ} {p : V 3} {e : Phase}
  (c : Crossing S i s t p e) (v : V 3)
include c

local notation "M" => G S.g i
local notation "P" => polar S i
local notation "R" => ray M t e
local notation "Y" => fun u => Polar.y P (Prod.fst (R u))
local notation "E" => energy M s (0, p)

lemma center_dom : (s, (0, p)) ∈ domain M :=
  c.launch_eq ▸ (c.past _ c.lt.le).lives.finish

lemma pos : 0 < E := energy_center c.H c.center_dom

lemma J_zero : J e = 0 := by
  rw [← (chamber c.H i).J_const (c.past _ c.lt.le), c.launch_eq]
  simp [J]

lemma info (hu : u ≤ t) (hn : u ≠ s) :
    (R u).1 ≠ 0 ∧ dir (R u).1 = side s u • (-dir p) ∧
      (P).speed M u (R u) = side s u * ((P).factor M u (R u) * E) := by
  have a := c.past _ c.lt.le
  have b := c.past _ hu
  rw [← a.lives.comp b.lives, c.launch_eq]
  exact meridian c.H (c.launch_eq ▸ a.changeStart b) hn

lemma y_end : (Y) t = S.p.c i := by
  dsimp only
  rw [Polar.y, ray_self, c.rad_eq, pol_height c.H]

lemma y_lim : Tendsto (Y) atBot (𝓝 (S.p.c i)) := by
  have h : Tendsto (fun u => rad (R u).1 - 0.1) atBot (𝓝 0) := (continuous_fst.tendsto _).comp c.app.defect
  have hr := h.add_const 0.1
  simp only [sub_add_cancel, zero_add] at hr
  rw [← c.H.height_c]
  exact (c.H.height_cd i (wheel c.H i).pos).continuousAt.tendsto.comp hr

lemma near : ∀ᶠ u in 𝓝[≠] s, rad (R u).1 * ((Y) u + 1) = -Box.speed := by
  have h := (continuous_rad.tendsto _).comp
    (c.past _ c.lt.le).lives.deriv.continuousAt.fst.tendsto
  have hx : rad (R s).1 < S.radius i (-3.7) := by
    rw [c.launch_eq, rad_zero]
    exact c.H.radius_pos _ _
  filter_upwards [mem_nhdsWithin_of_mem_nhds (h (ge_mem_nhds hx)),
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds c.lt), self_mem_nhdsWithin] with u hr hu hn
  have hp := rad_pos_iff.mpr (c.info hu hn).1
  have hc : (Y) u ≤ -3.7 := (c.H.le_radius i hp).mp hr
  have he : S.radius i ((Y) u) = _ := c.H.radius_height i hp
  have hc' := (eq_div_iff (by darith [hc] : 0 < -1 - (Y) u).ne').mp
    (c.H.radius_core i hc)
  rw [he] at hc'
  rarith [hc']

def point (_c : Crossing S i s t p e) (v : V 3) (z : ℝ × ℝ) :=
  (ray M t (perturb e v z.2) z.1).1

def slope (_c : Crossing S i s t p e) (v : V 3) :=
  (E)⁻¹ • ((-(e.1 ⨯₃ v)) ⨯₃ (-dir p))

lemma pv : c.point v (u, 0) = (R u).1 := by simp [point]

lemma cd (hu : u ≤ t) : ContDiffAt ℝ 2 (c.point v) (u, 0) := by
  have h : ContDiffAt ℝ 2 (inputs (ray M)) (t, perturb e v 0, u) := by
    rw [initial]
    apply (c.past _ hu).lives.cd (by decide) (by decide)
    intro z hz
    exact ((g_cd c.H i).of_le (by decide)).contDiffAt
  exact (h.comp (f := fun z => (t, perturb e v z.2, z.1)) (u, 0)
    (contDiffAt_const.prodMk (((perturb_cd e v).comp contDiff_snd).contDiffAt.prodMk
      contDiffAt_fst))).fst

lemma law (hu : u ≤ t) (hn : u ≠ s) :
    ∃ w, HasDerivAt (Y) w u ∧
      HasDerivAt (fun b => deriv (fun r => dir (c.point v (r, b))) u) (w • c.slope v) 0 := by
  have h := c.past _ hu
  obtain ⟨hne, hd, hs⟩ := c.info hu hn
  refine ⟨_, (lit c.H h hne).toFits.speed_deriv h.lives, ?_⟩
  have d := variation c.H (s := t) (t := u) (by simpa) (by simpa)
    ((perturb_cd e v).differentiable (by decide) _)
    (dJ e v) (by simpa using c.J_zero)
  rw [initial, hd, map_smul, smul_comm] at d
  rw [hs, slope, mul_smul, mul_smul, smul_inv_smul₀ c.pos.ne']
  exact d

omit c in
lemma response {g : ℝ → ℝ × Phase → V 3} {l : ℝ × Phase → V 3}
    (h : TendsCAt 1 atBot g l (t, e))
    (hz : fderiv ℝ (fun a => l (t, a)) e (0, v) = 0) :
    Tendsto (fun u => deriv (fun b => g u (t, perturb e v b)) 0) atBot (𝓝 0) := by
  have hd : DifferentiableAt ℝ (fun a => l (t, a)) e :=
    (h.contDiffAt.differentiableAt (by decide)).comp e
      ((differentiableAt_const t).prodMk differentiableAt_id)
  have he : deriv (fun b => l (t, perturb e v b)) 0 = 0 :=
    (vertical_d hd.hasFDerivAt v).deriv.trans hz
  rw [← initial e v] at h
  have f := (contDiffAt_const.prodMk
    ((perturb_cd e v).of_le (by decide : (1 : ℕ∞ω) ≤ 2)).contDiffAt).tendsCAt.andThen h
  rw [← he]
  exact (((f.fderiv_right (m := 0) (by decide)).clm_apply
    (tendsCAt_fixed (c := (1:ℝ)))).tendsto.comp (tendsto_id.prodMk tendsto_const_nhds))

variable [RayAPI] [BasinAPI] [CSSAPI] [LabelAPI]

lemma d_lim (hz : fderiv ℝ (round.label M t) e (0, v) = 0) :
    Tendsto (d (dir ∘ c.point v)) atBot (𝓝 0) := by
  have h := (arena c.H i).labeling.project_tendsC c.app
  have g := response v h hz
  refine g.congr' ?_
  filter_upwards [eventually_lt_atBot s] with u hu
  apply EventuallyEq.deriv_eq
  have hlt := (hu.trans c.lt).le
  have hp : c.point v (u, 0) ≠ 0 := by rw [pv]; exact (c.info hlt hu.ne).1
  filter_upwards [((c.cd v hlt).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)).eventually_ne hp]
    with b hb using project_eq c.H hb

lemma rank (hc : S.p.c i ≠ -1) : round.SkyRank M t e := by
  intro v hv hz
  have ae : dir e.1 = -dir p := by
    simpa [ray_self, side, c.lt] using (c.info le_rfl c.lt.ne').2.1
  have hp := c.past _ c.lt.le
  have hx := rad_pos_iff.mp (c.rad_eq.symm ▸ (wheel c.H i).pos)
  apply detect hx hp.lives.start.2 c.J_zero hv
  rw [ae]
  suffices c.slope v = 0 from
    (smul_eq_zero.mp this).resolve_left (inv_ne_zero c.pos.ne')
  have dh := deriv_fst hp.lives.deriv
  rw [c.launch_eq] at dh
  refine pole_test (b := -Box.speed) (n := -dir p) c.lt (c.slope v)
    ?_ ?_ (launch c.H c.center_dom).1 (fun _ => c.cd v)
    ?_ hc c.y_lim c.y_end (c.d_lim v hz) ?_ ?_ (fun _ => c.law v)
  · rw [pv, c.launch_eq]
  · simpa only [pv] using dh
  · simpa only [pv] using c.near
  · unfold d
    simp [point, ray_self, perturb]
  intro u hu hn
  obtain ⟨hne, hd, _⟩ := c.info hu hn
  rw [pv]
  refine ⟨hne, ?_⟩
  rw [hd, side]
  split <;> simp

end Crossing

variable [RayAPI] [BasinAPI] [CSSAPI] [LabelAPI]
  {S : Box} (H : S.High 20) {i : Bool} (hc : S.p.c i ≠ -1) {s t : ℝ} {p : V 3}

local notation "M" => G S.g i

include H hc in
lemma crossing (h : Through M field139 s (0, p) t)
    (hr : rad (ray M s (0, p) t).1 = 0.1) :
    round.SkyRank M t (pRay M s (0, p) t) := by
  have a := arena H i
  have hn := h.lives.finish.2
  have hl := hr.trans_le (by norm_num [Flight.radius] : (0.1 : ℝ) ≤ Flight.radius)
  have c : Crossing S i s t p (ray M s (0, p) t) :=
    ⟨H, future H (h.mono widen) hr, hr, h.lives.back,
      fun u hu => (a.through_past hl hn u hu).mono widen, a.approaches t hl hn⟩
  exact (a.labeling.rank_rescale c.app
    (inv_pos.mpr (rad_pos_iff.mpr hn))).mpr (c.rank hc)

omit [RayAPI] [BasinAPI] [CSSAPI] [LabelAPI] in
public lemma gap (s : ℝ) (x : V 3) :
    round.gap (tx s x) = rad x - 0.1 := by
  change rad (sp (tx s x)) - 0.1 = _
  rw [sp_tx]

include H hc in
public lemma rail : round.Rail M Flight.radius 0 := by
  intro s
  constructor
  · rw [Eye.gap, rad_zero]; norm_num
  · exact ⟨by rw [tx_single_zero 1, bil_single]; exact center_time H i s, zero_lt_one⟩
  all_goals rw [sp_tx, tx_zero]
  · exact fun _ hp => rank_center H hp
  · exact fun _ hp _ hn h => lens H hp (h.mono widen) hn
  · exact fun _ _ _ hn h => (meridian H (h.mono widen) hn).1
  · intro p _ t h hg
    rw [Eye.gap] at hg
    exact crossing H hc h (sub_eq_zero.mp hg)

end

/-!
## Outer leg

The away momentum has zero angular momentum too, and its energy is negative,
so it cannot return to center; its position angle is determined exactly by
initial angle. As with the home branch this gives the two rank tests directly.
-/

open Bichar Cyl Sphere Sphere.Exact Geometry _root_.Filter _root_.Set
open Real (exp)
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
  FastInstances FastInstances.Elementwise
sb_fix_matrix
open Geometry.Sheet Flight Stab.Port

/-! ### Conservation through the overlap -/

lemma energy_sky (m : Met) (u : Sky) :
    energy m u.t u.phase = u.cov m 0 := by
  simp [energy, Bichar.cov, Sky.t, Sky.phase, Sky.cov]

lemma spin_J (m : Met) (u : Sky) (d : V 3) :
    u.cov m ⬝ᵥ tx 0 (sp u.1 ⨯₃ d) = d ⬝ᵥ J u.phase := by
  rw [Sky.cov, dot_tx_zero, sp_wav, ← triple_product_permutation, J]
  rw [← neg_cross]
  rfl

lemma across_J {g : Fabric} {i : Bool} {u : Sky} (h : AcrossLaw g i u) :
    J (acrossSky g i u).phase = -J u.phase := by
  apply dot_inj
  intro d
  have he : swap.jac u.1 *ᵥ tx 0 (sp u.1 ⨯₃ d) = tx 0 (sp (acrossSky g i u).1 ⨯₃ d) := by
    rw [h.jac_angular _ (dot_self_cross ..)]
    simp [acrossSky, swap]
  rw [← spin_J (shrink (!i) g), ← he, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, h.cov, neg_dotProduct, spin_J, dotProduct_neg]

/-! ### Center exclusion -/

variable {S : Box} {i : Bool} {s t : ℝ} {e : Phase} {p : V 3}
local notation "M" => G S.g i

lemma no_center (H : S.High 20) (he : energy M s e < 0) (h : Lives M s e t) :
    (ray M s e t).1 ≠ 0 := by
  intro hn
  have hr : ray M s e t = (0, (ray M s e t).2) := Prod.ext hn rfl
  have hpos : 0 < energy M t (ray M s e t) := by
    rw [hr]
    exact energy_center H (by rw [← hr]; exact h.finish)
  rw [energy_const (chamber H i).steady h] at hpos
  exact he.not_gt hpos

lemma fixed_dir (H : S.High 20) (he : energy M s e < 0) (hj : J e = 0)
    (h : Through M belt14 s e t) :
    dir (ray M s e t).1 = dir e.1 := by
  rw [const_uIcc (f := fun u => dir (ray M s e u).1) (s := s) (t := t), ray_self]
  intro u hu
  have a := angle_deriv H (h.sub hu) (no_center H he (h.sub hu).lives)
  rwa [hj, zero_cross, smul_zero] at a

lemma widen' : {x : V 4 | rad (sp x) ≤ Flight.radius} ⊆ belt14 :=
  fun _ h => widen ⟨rad_nonneg _, h⟩

lemma phase_center : (Sky.phase (tx s 0, p)) = (0, p) := by simp [Sky.phase]

public structure RoundBox (S : Box) (n : ℕ) : Prop where
  H : S.High 20
  basic : Course.Basic n 1 S.g
  eqn (i : Bool) : sheet S.g i = round

namespace RoundBox

local notation "A" => G S.g (!i)
local notation "u" => (tx s 0, p)
local notation "w" => seat S.g i u

variable [BasicAPI] {n : ℕ} (b : RoundBox S n)
include b

lemma exists_center (hp : p ≠ 0) : ExistsRay S.g i u :=
  b.basic.existsRay (by rw [b.eqn, Eye.gap, rad_zero]; norm_num) hp

lemma seat_info (hp : p ≠ 0) :
    energy A (w).t (w).phase < 0 ∧ J (w).phase = 0 ∧ dir (w).phase.1 = -dir p := by
  let t := pass S.g i u enter
  let v := home S.g i u t
  have d : ExistsRay S.g i u := b.exists_center hp
  have lt : s < t := d.lt_enter
  have a : AcrossLaw S.g i v :=
    b.basic.acrossLaw (by
      rw [show rad (sp v.1) = enter from d.home_rad]
      exact ⟨le_rfl, enter_range.2.le.trans (by norm_num [Flight.radius])⟩)
  have h := d.home_enter.mono widen'
  rw [phase_center] at h
  change Through M belt14 s (0, p) t at h
  have he : v.phase = ray M s (0, p) t := by
    unfold v home Sky.atTime
    rw [phase_center]
    simp only [Sky.ofPhase, Sky.phase, sp_tx]
    rfl
  change energy (shrink (!i) S.g) (acrossSky S.g i v).t (acrossSky S.g i v).phase < 0 ∧
    J (acrossSky S.g i v).phase = 0 ∧ dir (sp (acrossSky S.g i v).1) = -dir p
  rw [across_J a, a.dir_eq]
  refine ⟨?_, ?_, ?_⟩
  · rw [energy_sky, a.cov_time, ← energy_sky, he]
    change -energy M t _ < _
    rw [energy_const (chamber b.H i).steady h.lives]
    exact neg_neg_of_pos (energy_center b.H h.lives.start)
  · rw [he, (chamber b.H i).J_const h]
    simp [J]
  · change dir v.phase.1 = _
    rw [he, (meridian b.H h lt.ne').2.1, side, ite_eq_left lt, one_smul]

lemma through (hp : p ≠ 0) (ht : t ≤ (w).t) : Through A belt14 (w).t (w).phase t :=
  ((b.exists_center hp).away_through ht).mono widen'

lemma angle (hp : p ≠ 0) (h : Through A belt14 (w).t (w).phase t) :
    (ray A (w).t (w).phase t).1 ≠ 0 ∧ dir (ray A (w).t (w).phase t).1 = -dir p :=
  let d := b.seat_info (i := i) (s := s) hp
  ⟨no_center b.H d.1 h.lives, (fixed_dir b.H d.1 d.2.1 h).trans d.2.2⟩

lemma away_label [CSSAPI] (hp : p ≠ 0) (t : ℝ) :
    awayLabel S.g i u t = -dir p := by
  have l : round.label A (w).t (w).phase = -dir p :=
    label_of_const b.H ((eventually_le_atBot _).mono fun _ ht => b.angle hp (b.through hp ht))
  rw [awayLabel, b.eqn, labelAt]
  change round.step A _ (round.label A _ _) _ = _
  rw [l]
  exact (wheel b.H _).step _ _ _ (by rw [rad_neg, rad_dir hp])

lemma away_rank [CSSAPI] (hp : rad p = 1) :
    awayRank S.g i (tx s 0) p := by
  intro v hv h
  have hn := rad_pos_iff.mp (hp.symm ▸ zero_lt_one)
  rw [tx_zero] at h
  have e : (fun q => awayLabel S.g i (tx s 0, q) s) =ᶠ[𝓝 p] -dir :=
    (eventually_ne_nhds hn).mono fun _ hq => b.away_label hq _
  rw [e.fderiv_eq, fderiv_neg, neg_apply, fderiv_dir hn, hp, dir_eq hp, hv] at h
  simpa using h

lemma through_nearby (hp : p ≠ 0) (ht : t ≤ (w).t) :
    ∀ᶠ q in 𝓝 p, Through A belt14 (seat S.g i (tx s 0, q)).t
      (seat S.g i (tx s 0, q)).phase t := by
  have d := ((b.exists_center (i := i) (s := s) hp).cd_seat.continuousAt.comp
    (continuousAt_const.prodMk continuousAt_id))
  have dt := (continuous_apply 0).continuousAt.comp d.fst
  have dp := (continuous_sp.continuousAt.comp d.fst).prodMk d.snd
  exact (dt.prodMk (dp.prodMk continuousAt_const)).eventually
    ((b.through hp ht).eventually open14)

omit b [BasicAPI] in lemma pos :
    sp (away S.g i u t).1 = (ray A (w).t (w).phase t).1 := sp_tx t _

lemma away_lens (hp : rad p = 1) (ht : t ≤ (w).t) :
    awayLens S.g i (tx s 0) p t := by
  intro v hv h
  have hn := rad_pos_iff.mp (hp.symm ▸ zero_lt_one)
  let f := fun q => sp (away S.g i (tx s 0, q) t).1
  change fderiv ℝ f p v = 0 at h
  refine dir_rank (f := f) hp hv (a := -1) (by norm_num) ?_
    (pos.trans_ne (b.angle hn (b.through hn ht)).1) ?_
  · filter_upwards [b.through_nearby hn ht, eventually_ne_nhds hn] with q hq hn
    exact (congrArg dir pos).trans ((b.angle hn hq).2.trans (neg_one_smul ℝ _).symm)
  have df : DifferentiableAt ℝ f p := by
    have d := ((b.exists_center hn).cd_away ht).comp p
      ((contDiffAt_const.prodMk contDiffAt_id).prodMk contDiffAt_const)
    exact (contDiff_sp.comp_contDiffAt p d.fst).differentiableAt (by decide)
  have dv := ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add p
  rw [one_smul] at dv
  rw [← h]
  exact df.hasFDerivAt.comp_hasDerivAt_of_eq 0 dv (by simp)

public lemma bare [CSSAPI] [BasinAPI] [RayAPI] [LabelAPI]
    (hc : ∀ i, S.p.c i ≠ -1) : Course.Bare n 1 S.g where
  toBasic := b.basic
  track i := {
    rail := by rw [b.eqn]; exact rail b.H (hc i)
    lens := fun _ _ hp _ => b.away_lens hp
    rank := fun _ _ => b.away_rank
  }

end RoundBox

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Eye
