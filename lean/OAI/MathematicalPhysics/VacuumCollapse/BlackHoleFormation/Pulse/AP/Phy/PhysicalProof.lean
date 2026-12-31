module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.PhysicalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.PhysicalExtractAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.GeometryAPI
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Phy.PhysicalReadout
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManWeyl
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TacticTangent
import OAI.MathematicalPhysics.VacuumCollapse.VIPulseAPSystemCalc
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Syz.Identities

/-!
# AP physical interpretation: verification and uniqueness of extraction, assembly

Concludes the proof in both directions:

* AP solutions give Ricci-flat metrics.
* One can read off canonical AP fields in a Bondi chart.

The first direction is already completed in Physical.Connection. The second
uses Physical.Carry (ray transport) and Physical.Readout (candidate field,
with continuous dependence); here we finish verifying the AP equations and
proving uniqueness.

Providers for the Physical and Extract APIs are registered
at the end.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

open SmoothBranching SmoothBranching.Extensions

set_option autoImplicit false
noncomputable section
namespace Pulse.AP.Phy
open scoped VacuumCollapse.Extensions.Matrix
open scoped _root_.Matrix Matrix.Norms.Elementwise _root_.ContDiff ComplexConjugate
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
open scoped SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

/-!
## Scri normalization as an initial tractor frame

The AP variables z, k are normalized at scri. By the solder
formula this exactly prescribes the connection frame at scri.
-/

section Normalization

open _root_.Matrix SmoothBranching.Cartan

/-- AP connection with unit lapse. -/
abbrev conn₁ (f : V 3 → Q) (s : Pt → State) := conn f (fun _ => 1) s

variable {p : Pt} {f : V 3 → Q} (s : Pt → State)

lemma Through.solder (h : Through f p) (ξ : V 4) :
    (∃ k : ℝ, (k : ℂ) = AP.pair ((s p).k p.w) (vrow p ξ) ∧
      evalOne (e (conn₁ f s (event p))) ξ =
        ofMiddle (pack (hval 1 (s p) p ξ)) - k • Cartan.X) := by
  unfold conn₁
  rw [h.patch.eval_e, h.patch.herm]
  refine ⟨kval (sec f (event p)).w (genForm (fun _ => 1) s (sec f (event p))
    (fderiv ℝ (sec f) (event p) ξ)), ?_, ?_⟩
  · rw [kval_genForm, Bundle.form_apply, h.patch.line, h.eq]
  · rw [h.eq]

lemma Through.normalize (h : Through f p) :
    ((s p).z p.w = basis 1 ∧ (s p).k p.w = 0) ↔
      ∀ i, e (conn₁ f s (event p)) i = split (bare p) *ᵥ ofMiddle (Pi.single i 1) := by
  constructor
  · rintro ⟨hz, hk⟩ i
    obtain ⟨k, he, hv⟩ := h.solder s (Pi.single i 1)
    rw [hk, AP.pair_zero_left, Complex.ofReal_eq_zero] at he
    rw [he, zero_smul, sub_zero, evalOne_single] at hv
    rw [hv, split_mid, bare_mul, hval, yval, one_mul, zval, hz, AP.pair_basis_left,
      xval, State.x_row, hk, smul_zero, add_zero, AP.pair_X_left]
  · intro he
    have h' (ξ : V 4) : zval (s p) p ξ = vrow p ξ 1 ∧
        AP.pair ((s p).k p.w) (vrow p ξ) = 0 := by
      have eq : evalOne (e (conn₁ f s (event p))) ξ = split (bare p) *ᵥ ofMiddle ξ :=
        IsLinearMap.ext_single (evalOne_linear _) (IsLinearMap.mulVec.comp linMid)
          (fun _ => (evalOne_single ..).trans (he _)) ξ
      obtain ⟨k, hk, hv⟩ := h.solder s ξ
      rw [hv, split_mid, bare_mul] at eq
      constructor
      · have e' := congrArg unpack (congrArg middle eq)
        rw [middle_sub, middle_ofMiddle, middle_smul, middle_X, smul_zero, sub_zero,
          middle_ofMiddle, unpack_pack, unpack_pack] at e'
        exact congrArg (fun u => u.2.1) e'
      · rw [← hk, Complex.ofReal_eq_zero]
        simpa using congrFun eq 1
    constructor
    · exact row_ext h.hu h.hw fun ξ => (h' ξ).1.trans (AP.pair_basis_left ..).symm
    · exact row_ext h.hu h.hw fun ξ => (h' ξ).2.trans (AP.pair_zero_left ..).symm

lemma Through.based_eq (h : Through f p) {g : Mat 4 4}
    (hs : TrivX g (split (bare p)))
    (hz : (s p).z p.w = basis 1) (hk : (s p).k p.w = 0) :
    based (conn₁ f s (event p)) = split (bare p) := by
  have hm : quotientMap (split (bare p)) = bare p := by
    apply ext_of_mulVec_single
    intro i
    rw [quotientMap_mulVec, split_mid, middle_ofMiddle]
  have hd := hs.det_mid
  rw [hm] at hd
  have he : e (conn₁ f s (event p)) = frameMid (bare p) := by
    funext i
    rw [(h.normalize s).mp ⟨hz, hk⟩ i, split_mid, mulVec_single_one]
    rfl
  rw [based, Y, he, dual_frameMid hd]
  rfl

end Normalization

/-!
## Verification of the readout: current

On Bondi solutions with w positive the matrix current lies in the
Poincaré algebra. Metric preservation gives skewness, preservation
of the scale tractor shows annihilation of E. The vertical directions
are fixed by spin equivariance (giving the omega term); the radial direction vanishes by
construction. The y component is determined by the radial cross
normalization. Hence on every tangent the current is exactly recovered
from the extracted connection coefficients.
-/

section Current

open _root_.Filter _root_.Matrix SmoothBranching.Cartan Bundle
open Kerr (x)
open scoped Topology

namespace Ray
open scoped SmoothBranching.VRing

variable {b : BondiChart} {p : Pt} (h : Ray b p)
include h

lemma event_diff : DifferentiableAt ℝ event p :=
  (cd_event h.hu).differentiableAt one_ne_zero

lemma current_dw : current b p dw = 0 := by
  rw [current, h.fd_carry_dw, fderiv_event_dw h.hu h.hw, coeff, sub_self, zero_mul]

lemma tan_inner (hw : 0 < p.w) {d}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u v : Pt → F} {du dv} (hu : HasTan p d u du) (hv : HasTan p d v dv)
    (he : ∀ q, Ray b q → u q = v q) : du = dv := by
  have he' : u =ᶠ[𝓝 p] v := (h.in_ev hw).mono fun q hq => he q hq.1
  rw [← hu.eq, ← hv.eq, he'.fderiv_eq]

variable [CurvatureAPI]

lemma current_mul (d) :
    current b p d * carry b p =
      carry b p * evalOne (nominal b.h (event p)) (fderiv ℝ event p d)
        - fderiv ℝ (carry b) p d := by
  rw [current, Matrix.mul_assoc, h.triv.eq_inv, mat_inv_mul h.triv.det, mul_one]

lemma carry_unit : IsUnit (carry b p) :=
  (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h.triv.det)

omit h [CurvatureAPI] in
lemma skew_of_metric {P T dT A : Mat 6 6} (ht : IsUnit T)
    (hp : P * T = T * A - dT)
    (hm : dTᵀ * tau * T + Tᵀ * tau * dT =
      Aᵀ * SmoothBranching.pull tau T + SmoothBranching.pull tau T * A) : skew P := by
  have ht' : IsUnit Tᵀ := by rwa [isUnit_iff_isUnit_det, det_transpose, ← isUnit_iff_isUnit_det]
  apply ht.mul_right_cancel
  apply ht'.mul_left_cancel
  rw [zero_mul, mul_zero]
  calc
    _ = (P * T)ᵀ * tau * T + Tᵀ * tau * (P * T) := by
      simp only [add_mul, mul_add, transpose_mul, Matrix.mul_assoc]
    _ = 0 := by
      rw [hp, transpose_sub, sub_mul, sub_mul, mul_sub, ← add_sub_add_comm, hm]
      simp only [transpose_mul, SmoothBranching.pull, Matrix.mul_assoc, sub_self]

lemma skew_current (hw : 0 < p.w) (d) : skew (current b p d) := by
  apply skew_of_metric h.carry_unit (h.current_mul d)
  have hg := h.good.metric.of_le (show (1 : ℕ∞ω) ≤ 6 by decide)
  have df := (cd_block hg.contDiffAt).differentiableAt one_ne_zero
  rw [h.triv.pull, ← nominal_metric hg]
  have t := HasTan.of_diff (v := d) h.carry_diff
  have l := (t.transpose.matrix_mul (.const p d tau)).matrix_mul t
  rw [mul_zero, add_zero] at l
  exact h.tan_inner hw l ((HasTan.of_diff h.event_diff).comp (.of_diff df)) fun q hq =>
    hq.triv.pull

lemma current_vertical (z) :
    current b p (vertical p z) = pn (omega p (vertical p z), 0, 0, 0) := by
  have ee : fderiv ℝ event p (vertical p z) = 0 :=
    vertical_deriv h.event_diff (fun _ hc => event_turn hc) (hasDerivAt_const _ _)
  have d := (spin6_hasDerivAt (vertLine_rot z)).matrix_mul (hasDerivAt_const 0 (carry b p))
  rw [mul_zero, add_zero] at d
  have ec := vertical_deriv h.carry_diff (fun _ hc => carry_turn b h.hu hc) d
  apply h.carry_unit.mul_right_cancel
  rw [h.current_mul, ee, ec, (evalOne_linear _).map_zero, mul_zero, zero_sub,
    omega_vertical h.hu, neg_mul, neg_neg]

lemma read_current (d) :
    readPn (current b p d) = horizGen b p d + (omega p d, 0, 0, 0) := by
  have ho : omega p (vertical p (vertForm p.u d.u)) = omega p d := by
    rw [omega_vertical h.hu, omega_apply, aForm_eq]
  have hl := current_linear b p
  rw [horizGen, leaf_eq, hl.map_sub, hl.map_sub, hl.map_smul, h.current_dw, smul_zero, sub_zero,
    h.current_vertical, ho, readPn_linear.map_sub, readPn_pn, sub_add_cancel]

variable [GeometryAPI]

lemma current_E (hw : 0 < p.w) (d) : current b p d *ᵥ E = 0 := by
  -- Differentiate the constant scale-tractor reading in this frame.
  have t := (HasTan.of_diff (v := d) h.event_diff).comp (.of_diff h.diff_scale)
  have f := h.tan_inner hw ((HasTan.of_diff h.carry_diff).mulVec t)
    (.const p d (-E)) fun q hq => hq.carry_scale
  apply neg_eq_zero.mp
  rw [← mulVec_neg, ← h.carry_scale, mulVec_mulVec, h.current_mul, sub_mulVec,
    ← mulVec_mulVec, ← neg_eq_of_add_eq_zero_left f, sub_neg_eq_add, ← mulVec_add,
    h.parallel_scale hw, mulVec_zero]

lemma pn_current (hw : 0 < p.w) (d) :
    pn (readPn (current b p d)) = current b p d :=
  pn_readPn (h.skew_current hw d) (h.current_E hw d)

omit [GeometryAPI] in
lemma current_X (hw : 0 < p.w) (d) :
    current b p d *ᵥ (Cartan.X + p.w • R) =
      carry b p *ᵥ ofMiddle (fderiv ℝ event p d) - d.w • R := by
  -- Differentiate the canonical tractor reading in this frame.
  have t := (HasTan.id p d).fst.snd.smul (.const p d R)
  have f := h.tan_inner hw ((HasTan.of_diff h.carry_diff).mulVec (.const p d Cartan.X))
    ((HasTan.const p d Cartan.X).add t) fun q hq => hq.carry_X
  rw [smul_zero, mulVec_zero, add_zero, add_zero, zero_add] at f
  rw [← h.carry_X, mulVec_mulVec, h.current_mul, sub_mulVec, ← mulVec_mulVec,
    eval_nominal_X, f]

lemma current_y (hw : 0 < p.w) (d) :
    gy (readPn (current b p d)) = d.v := by
  -- Pair the preceding identity with the radial tractor.
  have hy (g : Gen) : -g.2.2.2.1 = Cartan.pair R (pn g *ᵥ (Cartan.X + p.w • R)) := by
    rw [pair_R]; vring
  have hr : Cartan.pair R R = 0 := by rw [pair_R]; vring
  apply Complex.ofReal_inj.mpr
  apply neg_injective
  change -(readPn (current b p d)).2.2.2.1 = _
  rw [hy, h.pn_current hw, h.current_X hw, Cartan.pair_sub_right,
    Cartan.pair_smul_right, hr, mul_zero, sub_zero, ← h.carry_R, h.triv.mid_eq,
    h.good.cross, fderiv_event h.hu h.hw]
  rfl

lemma recover_current (hw : 0 < p.w) (d) :
    pn (genForm (fun _ => 1) (extr b) p d) = current b p d := by
  suffices e : genForm (fun _ => 1) (extr b) p d = readPn (current b p d) by
    rw [e, h.pn_current hw]
  refine (gen_ext ..).mpr ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change form p (extr b p).a d + omega p d = _
    rw [extr_a, form_row b h.hu, h.read_current]; rfl
  · change form p (extr b p).b d = _
    rw [extr_b, form_row b h.hu, h.read_current, map_add]
    exact (add_zero _).symm
  · change form p (extr b p).c d = _
    rw [extr_c, form_row b h.hu, h.read_current, map_add]
    exact (add_zero _).symm
  · change ((yf (fun _ => 1) p d).re : ℂ) = _
    rw [yf_eq, one_mul, Complex.ofReal_re, h.current_y hw]
  · change form p (extr b p).t d = _
    rw [extr_t, form_row b h.hu, h.read_current, map_add]
    exact (add_zero _).symm
  · change ((qf (extr b) p d).re : ℂ) = _
    rw [qf_real, qf, extr_q b h.hu, form_row b h.hu, h.read_current, map_add]
    exact (add_zero _).symm

end Ray

end Current

/-!
## Verification of the readout: geometry

Pull the current identity back to any patch, to see the developed AP
connection in the interior is exactly the dressed coordinate connection.
This proves metric agreement and provides normality and curvature equations.
Extend frame identification to past null infinity and verify normalization.
-/

section Realize

open _root_.Matrix SmoothBranching.Cartan _root_.Filter _root_.Set BondiChart
open Kerr (x contDiffAt_x)
open scoped Topology

variable {b : BondiChart} {p : Pt} {f : V 3 → Q}

lemma Ray.in_freq_depth (h : Ray b p) :
    ∃ᶠ t in 𝓝 p.w, Ray b (atDepth p t) ∧ 0 < t := by
  have hf : ∃ᶠ t in 𝓝 p.w, t ∈ Ioi 0 := by
    rw [← mem_closure_iff_frequently, closure_Ioi]; exact h.nonneg
  have ht : Tendsto (atDepth p) (𝓝 p.w) (𝓝 p) := (hd_atDepth p p.w).continuousAt
  exact (hf.and_eventually (ht.eventually h.eventually)).mono
    fun _ hs => ⟨hs.2 (le_of_lt hs.1), hs.1⟩

lemma Ray.in_freq (h : Ray b p) : ∃ᶠ q in 𝓝 p, Ray b q ∧ 0 < q.w :=
  (hd_atDepth p p.w).continuousAt.tendsto.frequently h.in_freq_depth

lemma Through.inner_freq {R : V 4 → Prop} (hf : Through f p) (h : Ray b p)
    (hs : ∀ q, Ray b q → 0 < q.w → Through f q → R (event q)) :
    ∃ᶠ z in 𝓝 (event p), R z := by
  have ht : Tendsto (event ∘ atDepth p) (𝓝 p.w) (𝓝 (event p)) :=
    (hd_event h.hu h.hw).continuousAt
  exact ht.frequently (h.in_freq_depth.mono fun _ hu =>
    hs _ hu.1 hu.2 (hf.depth hu.1.hw))

namespace Ray
open scoped AP.Reg

variable (h : Ray b p)
include h

lemma extr_conn_cd (hf : Through f p) :
    ContDiffAt ℝ 3 (conn₁ f (extr b)) (event p) :=
  hf.patch.cd_conn contDiffAt_const (by rw [hf.eq]; exact h.extr_cd)

variable [CurvatureAPI] [GeometryAPI]

lemma extr_connection (hw : 0 < p.w) (hf : Through f p) :
    conn₁ f (extr b) (event p) =
      changeGauge (nominal b.h) (dress b ∘ sec f) (event p) := by
  let P := Bundle.pull (sec f) (genForm (fun _ => 1) (extr b))
  have dc : DifferentiableAt ℝ (carry b) (sec f (event p)) := by rw [hf.eq]; exact h.carry_diff
  have ht : ((carry b ∘ sec f) (event p)).det ≠ 0 := by
    rw [Function.comp_apply, hf.eq]; exact h.triv.det
  have e : rep P (event p) = changeGauge (nominal b.h) (carry b ∘ sec f) (event p) := by
    apply (eq_changeGauge_iff ht).mpr
    intro i
    have de : fderiv ℝ event p (pd i (sec f) (event p)) = Pi.single i 1 := by
      have dh := hf.patch.fd_ev (Pi.single i 1)
      rwa [hf.eq] at dh
    change pn (genForm _ _ _ (pd i (sec f) (event p))) * _ = _
    rw [pd_comp dc hf.patch.diff, Function.comp_apply, hf.eq, h.recover_current hw,
      h.current_mul, de, evalOne_single]
  have dh : DifferentiableAt ℝ (fun z => G (-x z)) (event p) :=
    (cd_G (contDiffAt_x h.xlt).neg).differentiableAt one_ne_zero
  change develop x P (event p) = _
  rw [develop_eq (Kerr.differentiableAt_x h.xlt), changeGauge_congr e (EventuallyEq.refl _ _)]
  exact changeGauge_comp (dc.comp _ hf.patch.diff) dh ht (G_ortho _).det_ne

/-- Dress identifies the connection frame. By continuity this holds even at scri. -/
lemma extr_frame (hf : Through f p) (i) :
    e (conn₁ f (extr b) (event p)) i = dress b p *ᵥ ofMiddle (Pi.single i 1) := by
  have ha := (contDiffAt_pi.mp (cd_e (h.extr_conn_cd hf)) i).continuousAt
  have ht := ((h.dress_sec_cd hf).matrix_mulVec
    (contDiffAt_const (c := ofMiddle (Pi.single i 1)))).continuousAt
  have he := tendsto_nhds_unique_of_frequently_eq ha ht (hf.inner_freq h fun q hq hw hqf => by
    rw [hq.extr_connection hw hqf,
      e_trivX ((hq.dress_sec_cd hqf).differentiableAt (by decide)) (hq.trivX_sec hw hqf)])
  simpa only [Function.comp_apply, hf.eq] using he

lemma extr_coframe (hf : Through f p) :
    coframe (conn₁ f (extr b) (event p)) = quotientMap (dress b p) := by
  apply ext_of_mulVec_single
  intro i
  rw [coframe_mulVec, evalOne_single, h.extr_frame hf, quotientMap_mulVec]

lemma extr_metric (hf : Through f p) :
    metric (conn₁ f (extr b) (event p)) = b.h (event p) := by
  rw [Cartan.metric_eq (conn_skew _ _), h.extr_coframe hf]
  exact h.trivX.pull_mid

lemma extr_cg : cg (fun _ => 1) (extr b) (event p) = b.h (event p) := by
  obtain ⟨f, hf⟩ := exists_through h.hu h.hw
  exact (hf.patch.cg_eq (fun _ _ => rfl) (extr_equiv b _ hf.patch.hu)).trans (h.extr_metric hf)

lemma extr_scri (h0 : p.w = 0) :
    (extr b p).z 0 = basis 1 ∧ (extr b p).k 0 = 0 := by
  obtain ⟨f, hf⟩ := exists_through h.hu h.hw
  rw [← h0, hf.normalize]
  intro i
  rw [h.extr_frame hf, dress_self b h0]

lemma extr_det_ne : (extr b p).det p.w ≠ 0 := by
  apply state_det_ne (p := p) one_ne_zero
  rw [← cg_event h.hu h.hw (l := fun _ => 1) (fun _ _ => rfl) (extr_equiv b _ h.hu),
    h.extr_cg]
  exact h.good.metric.det_ne

/-- Stay on the same component, following each ray. -/
lemma extr_good : (extr b p).Good p.w 1 := by
  let D t := (extr b (atDepth p t)).det t
  have hr : 0 < D 0 := by
    unfold D State.det
    rw [(h.zero.extr_scri rfl).1]
    simp [basis]
  have hc : ContinuousOn D (Icc 0 p.w) := by
    intro t ht
    have he' : ContDiffAt ℝ 3 (fun t => extr b (atDepth p t)) t :=
      (h.depth ht).extr_cd.comp (f := atDepth p) t (cd_atDepth_right p).contDiffAt
    have : ContDiffAt ℝ 3 D t := by unfold D; ap_reg
    exact this.continuousAt.continuousWithinAt
  refine ⟨one_pos, lt_of_not_ge fun hle => ?_⟩
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc' h.nonneg hc (show 0 ∈ Icc (D p.w) (D 0)
    from ⟨hle, hr.le⟩)
  exact (h.depth ht).extr_det_ne he

variable [GaugeAPI]

lemma extr_normal (hw : 0 < p.w) (hf : Through f p) :
    Normal (conn₁ f (extr b)) (event p) :=
  (normal_trivX (h.dress_sec_cd hf) (h.trivX_sec hw hf)).congr
    (hf.localize (h.in_ev hw) fun _ hq hqf => hq.1.extr_connection hq.2 hqf)

lemma extr_curved (hw : 0 < p.w) (hf : Through f p) :
    Curved (conn₁ f (extr b)) (event p) (x (event p)) (extr b p).psi := by
  have hr : Regular (conn₁ f (extr b)) 2 (event p) :=
    hf.patch.regular contDiffAt_const
      (by rw [hf.eq]; exact h.extr_cd.of_le (by decide))
      (by rw [hf.eq]; exact h.extr_good)
  have hn : ∀ᶠ z in 𝓝 (event p), Normal (conn₁ f (extr b)) z :=
    hf.localize (h.in_ev hw) fun _ hq hqf => hq.1.extr_normal hq.2 hqf
  have hg : toMetric (conn₁ f (extr b)) =ᶠ[𝓝 (event p)] b.h :=
    hf.localize (h.in_ev hw) fun _ hq hqf => hq.1.extr_metric hqf
  have hx := h.xeq.symm ▸ hw
  have hd := (Coord.weyl_congr hg).trans (h.good.weyl hx)
  rw [extr_psi, psi, h.trivX.back_mid, ← h.extr_coframe hf]
  apply curved_of_normal hr (ne_of_gt hx) hn _ hd
  exact F_mulVec_of_parallel (hr.cd.differentiableAt (by decide)) (cd_scale (contDiffAt_x h.xlt))
    (hf.patch.eventually.mono fun _ hz => hz.conn_parallel _ _)

lemma extr_curv (hw : 0 < p.w) : ∀ i j, AP.F 1 (fun _ => 1) (extr b) p i j = 0 := by
  obtain ⟨f, hf⟩ := exists_through h.hu h.hw
  have hc := hf.patch.curved_iff_residual (l := fun _ => 1) contDiffAt_const
    (by rw [hf.eq]; exact h.extr_cd.of_le (by decide))
    (fun _ _ => rfl) (extr_equiv b _ hf.patch.hu)
  rw [hf.eq] at hc
  exact hc.mp (h.extr_curved hw hf)

/-! Recover the full equations by syzygies, then extend up to scri. -/

lemma extr_full_pos (hw : 0 < p.w) : FullAt 1 (fun _ => 1) (extr b) p :=
  Syz.fullAt_of_F_zero hw.ne' (extr_equiv b p h.hu) (fun _ _ => rfl)
    (h.extr_cd.of_le (by decide)) contDiffAt_const h.extr_good
    ((h.in_ev hw).mono fun _ hq => funext fun i => funext fun j =>
      hq.1.extr_curv hq.2 i j)

lemma extr_full : FullAt 1 (fun _ => 1) (extr b) p :=
  FullAt.of_frequently (h.extr_cd.of_le (by decide)) contDiffAt_const h.extr_good
    (h.in_freq.mono fun _ hq => hq.1.extr_full_pos hq.2)

lemma represents : b.Represents (extr b) p :=
  ⟨h.extr_cd.of_le (by decide), h.extr_full, h.extr_cg,
    fun h0 => (h.extr_scri h0).1, fun h0 => (h.extr_scri h0).2⟩

end Ray

end Realize

/-!
## Uniqueness via radial gauge

Any AP field realizing the given metric yields on each patch a normal
tractor connection in the interior. On any fixed ray:

* The based matrix satisfies a radial ODE, by intertwining with the
  coordinate connection and using the nilpotent radial normalization.
* Its initial value is fixed by normalization at scri.
* Therefore it coincides with the dressed transport.

Hence on the patch in the interior, the connection is determined.
This lets us recover all of the AP field in the interior, hence up
to scri by continuity.
-/

section Uniqueness

open _root_.Filter _root_.Set _root_.Matrix SmoothBranching.Cartan BondiChart Bundle
open Kerr (x)
open scoped Topology

structure Candidate (b : BondiChart) (s : Pt → State) (p : Pt) : Prop where
  ray : Ray b p
  equiv : IsEquiv s
  segmt : Along (b.Represents s) p

variable {b : BondiChart} {p : Pt} {f : V 3 → Q} {s : Pt → State}

namespace Candidate

variable (c : Candidate b s p)
include c

lemma depth {t} (ht : t ∈ Icc 0 p.w) : Candidate b s (atDepth p t) :=
  ⟨c.ray.depth ht, c.equiv, along_depth c.segmt ht.2⟩

lemma ev (hw : 0 < p.w) : ∀ᶠ q in 𝓝 p, Candidate b s q ∧ 0 < q.w :=
  ((c.ray.in_ev hw).and (eventually_along c.segmt c.ray.nonneg)).mono
    fun _ h => ⟨⟨h.1.1, c.equiv, h.2⟩, h.1.2⟩

lemma repr : b.Represents s p := along_self c.segmt c.ray.nonneg

lemma sec_repr (hf : Through f p) : b.Represents s (sec f (event p)) := by
  rw [hf.eq]; exact c.repr

lemma regular (hf : Through f p) : Regular (conn₁ f s) 2 (event p) :=
  hf.patch.regular contDiffAt_const (c.sec_repr hf).cd (c.sec_repr hf).full.good

lemma curved (hf : Through f p) :
    Curved (conn₁ f s) (event p) (x (event p)) (s p).psi := by
  have h := (hf.patch.curved_iff_residual contDiffAt_const (c.sec_repr hf).cd
    (fun _ _ => rfl) (c.equiv _ hf.patch.hu)).mpr (c.sec_repr hf).full.curv
  rwa [hf.eq] at h

lemma normals (hw : 0 < p.w) (hf : Through f p) :
    ∀ᶠ z in 𝓝 (event p), Normal (conn₁ f s) z :=
  hf.localize (c.ev hw) fun _ hq hqf =>
    (hq.1.curved hqf).normal ((hq.1.regular hqf).of_le (by decide))
      (hq.1.ray.xeq.symm ▸ hq.2.ne')

lemma metrics (hw : 0 < p.w) (hf : Through f p) :
    toMetric (conn₁ f s) =ᶠ[𝓝 (event p)] b.h :=
  hf.localize (c.ev hw) fun _ hq hqf =>
    (hqf.patch.cg_eq (fun _ _ => rfl) (c.equiv _ hqf.patch.hu)).symm.trans hq.1.repr.metric

lemma initial (h0 : p.w = 0) (hf : Through f p) :
    G p.w * based (conn₁ f s (event p)) = carry b p := by
  rw [h0, G_zero, one_mul, carry_self b h0]
  exact hf.based_eq s (c.ray.trivX_initial h0)
    (by rw [h0]; exact c.repr.z h0) (by rw [h0]; exact c.repr.k h0)

/-- Also undoing the development, for a clean ODE comparison with `carry`. -/
def total (s : Pt → State) (f : V 3 → Q) (p : Pt) : Mat 6 6 :=
  G p.w * based (conn₁ f s (event p))

omit c in
lemma hd_G (t) : HasDerivAt G nilB t := by
  have h := ((hasDerivAt_id' t).smul_const nilB).const_add 1
  rwa [one_smul] at h

lemma total_cont (hf : Through f p) : ContinuousAt (total s f ∘ atDepth p) p.w :=
  (hd_G p.w).continuousAt.matrix_mul
    ((cd_based (c.regular hf)).continuousAt.comp
      (f := event ∘ atDepth p) (hd_event c.ray.hu c.ray.hw).continuousAt)

variable [GeometryAPI]

lemma total_radial (hw : 0 < p.w) (hf : Through f p) :
    HasDerivAt (total s f ∘ atDepth p) (total s f p * coeff b p) p.w := by
  have de : evalOne (conn₁ f s (event p)) (depthVec (event p)) = nilB :=
    hf.patch.eval_conn_depth _ _
  have d := ((cd_based (c.regular hf)).differentiableAt
    (by decide)).hasFDerivAt.comp_hasDerivAt p.w (hd_event c.ray.hu c.ray.hw)
  have d' := (hd_G p.w).matrix_mul d
  rw [intertwine_fd (c.regular hf) (c.normals hw hf) (c.metrics hw hf),
    atDepth_self, de, mul_sub, ← mul_assoc, ← mul_assoc, G_nilB] at d'
  simp only [Function.comp_apply, atDepth_self, add_sub_cancel] at d'
  exact d'

variable [CurvatureAPI]

lemma rel_radial (hw : 0 < p.w) (hf : Through f p) :
    HasDerivAt (fun t => total s f (atDepth p t) * (carry b (atDepth p t))⁻¹) 0 p.w := by
  have d := (c.total_radial hw hf).matrix_mul (c.ray.hd_carry.matrix_inv c.ray.triv.det)
  simp only [Function.comp_apply, atDepth_self, ← Matrix.mul_assoc,
    mat_inv_mul c.ray.triv.det, Matrix.one_mul, Matrix.mul_neg, add_neg_cancel] at d
  exact d

lemma based_dress (hf : Through f p) :
    based (conn₁ f s (event p)) = dress b p := by
  have cz := c.depth (left_mem_Icc.mpr c.ray.nonneg)
  have hfz := hf.depth zero_lt_two
  have e := endpoint
    (f := fun t => total s f (atDepth p t) * (carry b (atDepth p t))⁻¹)
    c.ray.nonneg
    ((cz.total_cont hfz).matrix_mul (cz.ray.hd_carry.matrix_inv cz.ray.triv.det).continuousAt)
    (fun t ht =>
      let ct := c.depth (Ioc_subset_Icc_self ht)
      ct.rel_radial ht.1 (hf.depth ct.ray.hw))
  have ez : total s f (atDepth p 0) = carry b (atDepth p 0) := cz.initial rfl hfz
  have ed := congrArg (· * carry b p) e
  simp only [atDepth_self, ez, mat_mul_inv cz.ray.triv.det, one_mul,
    mul_assoc, mat_inv_mul c.ray.triv.det, mul_one] at ed
  rw [dress, ← ed, total, ← mul_assoc, G_neg_mul, one_mul]

lemma connection_eq (hw : 0 < p.w) (hf : Through f p) :
    conn₁ f s (event p) = changeGauge (nominal b.h) (dress b ∘ sec f) (event p) := by
  rw [eq_gauge_based (c.regular hf) (c.normals hw hf) (c.metrics hw hf)]
  refine changeGauge_congr rfl (hf.localize (c.ev hw) fun q hq hqf => ?_)
  rw [Function.comp_apply, hqf.eq]; exact hq.1.based_dress hqf

lemma via_extr (hw : 0 < p.w) (hf : Through f p) :
    conn₁ f s (event p) = conn₁ f (extr b) (event p) :=
  (c.connection_eq hw hf).trans (c.ray.extr_connection hw hf).symm

lemma psi_eq (hw : 0 < p.w) (hf : Through f p) :
    (s p).psi = (extr b p).psi := by
  have hx : 0 < x (event p) := c.ray.xeq.symm ▸ hw
  have hn := c.normals hw hf
  have hr := c.regular hf
  have hc := (normal_to_curvature hr (hn.mono fun _ h => h.k) hn.self_of_nhds.l).2
  rw [Coord.weyl_congr (c.metrics hw hf), c.ray.good.weyl hx] at hc
  rw [(c.curved hf).spinor hr.good hx.ne' hc, c.via_extr hw hf, c.ray.extr_coframe hf,
    extr_psi, psi, c.ray.trivX.back_mid]

end Candidate

lemma Patch.conn_injective {z : V 4} {s' : Pt → State} {l : Pt → ℝ}
    (hf : Patch f z) (he : conn f l s z = conn f l s' z) :
    (s (sec f z)).conn = (s' (sec f z)).conn := by
  let p := sec f z
  let d i := pd i (sec f) z
  have eq i : genForm l s p (d i) = genForm l s' p (d i) := by
    have ei := congrFun he i
    rw [hf.conn_slot, hf.conn_slot] at ei
    dsimp only [p, d]
    exact enc_injective _ (add_left_cancel ei)
  have aux {r r' : Row} (h : ∀ i, form p r (d i) = form p r' (d i)) : r = r' := by
    dsimp only [p, d] at h
    refine sub_eq_zero.mp (hf.test_zero fun i => ?_)
    rw [← form_apply, form_sub]
    exact sub_eq_zero.mpr (h i)
  refine AP.Conn.ext (aux fun i => ?_) (aux fun i => ?_) (aux fun i => ?_)
    (aux fun i => ?_) (aux fun i => ?_)
  · exact add_right_cancel (b := omega p (d i)) (congrArg ga (eq i))
  · exact congrArg gb (eq i)
  · exact congrArg gc (eq i)
  · exact congrArg gt (eq i)
  · change qf s p (d i) = qf s' p (d i)
    rw [← qf_real s, ← qf_real s']
    exact congrArg gq (eq i)

variable [CurvatureAPI] [GeometryAPI]

lemma Candidate.eq_pos (c : Candidate b s p) (hw : 0 < p.w) : s p = extr b p := by
  obtain ⟨f, hf⟩ := exists_through c.ray.hu c.ray.hw
  have he := hf.patch.conn_injective (c.via_extr hw hf)
  rw [hf.eq] at he
  exact State.ext he (c.psi_eq hw hf)

lemma Candidate.unique (c : Candidate b s p) : s p = extr b p :=
  tendsto_nhds_unique_of_frequently_eq c.repr.cd.continuousAt c.ray.extr_cd.continuousAt
    ((c.ray.in_freq.and_eventually (eventually_along c.segmt c.ray.nonneg)).mono
      fun _ h => Candidate.eq_pos ⟨h.1.1, c.equiv, h.2⟩ h.1.2)

end Uniqueness

end Pulse.AP.Phy
end

/-! ## API providers -/

public section

section
namespace Pulse.AP.Phy

theorem physicalProvider [Cartan.GeometryAPI] : PhysicalAPI where
  x_event := Phy.x_event
  ang_event := Phy.ang_event
  event_turn _ _ hc := Phy.event_turn hc
  liftPt_ne := Phy.liftPt_ne
  event_liftPt := Phy.event_liftPt
  liftPt_event := Phy.liftPt_event
  event_section := Phy.event_section
  cd_event := Phy.cd_event
  vrow_depthVec := Phy.vrow_depthVec
  vrow_polar := Phy.vrow_polar
  bil_gmat := Phy.bil_gmat
  bil_gmat_depthVec := Phy.bil_gmat_depthVec
  lorentz_gmat := fun hu hw _ _ hg => Phy.lorentz_gmat hu hw hg
  bil_invgmat := fun hu hw _ _ hg _ _ hr => Phy.bil_invgmat hu hw hg hr
  cg_event := Phy.cg_event
  good_oriented := Phy.good_oriented
  cont_oriented _ := Phy.cont_oriented
  cd_vrow := Phy.cd_vrow
  cd_gmat := fun l s _ hu hw => Phy.cd_gmat l s hu hw
  cd_cg hu hw _ _ hl hs _ := Phy.cd_cg hu hw hl hs
  ricci_pg := fun hu hw hx _ _ hl hs => Phy.ricci_pg hu hw hx hl hs

section

open BondiChart _root_.Filter
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable [Cartan.GeometryAPI] [Cartan.GaugeAPI] [CurvatureAPI]

theorem hasExtractAPI : Nonempty ExtractAPI :=
  ⟨{ extract := extr
     isEquiv_extract := extr_equiv
     represents_extract := fun hb => Ray.represents hb
     extract_unique := fun hb _ he hs => Candidate.unique ⟨hb, he, hs⟩
     zero_extract := extr_zero _ _
     cd_extract := fun hk => cd_extr hk
     tends_extract_ram := by
       intro ι l k hk bs b p m hm hb hc3 hc hc1 hc2 hd
       let a : Axis := ⟨fun w => w ^ m, zero_pow hm.ne', contDiff_id.pow m⟩
       refine Track.extracted (a := a) (bs := bs) (b := b) (track hk fun w hw => ?_)
       have h : Ray b (a.act (atDepth p w)) := Ray.ram_depth hb hw
       have hn := h.good.metric.det_ne
       have ca := a.continuous_act (atDepth p w)
       have cπ := (cd_event (k := 1) h.hu).continuousAt.comp ca
       refine ⟨h.hu, h.hw, hn, hc w hw, tends_nominal cπ (hc w hw) (hc1 w hw) (hc2 w hw) hn
         (h.good.metric.contDiffAt.of_le (by decide))
         ((hc3 w hw).mono fun _ hy => hy.of_le (by decide)), hd w hw,
         cd_coeff h.hu h.hw (h.good.metric.contDiffAt.of_le (by decide)) hn, ?_⟩
       filter_upwards [hc3 w hw, tendsto_snd.eventually (ca.snd.eventually_ne h.hu),
         tendsto_snd.eventually (ca.fst.snd.eventually_lt continuousAt_const h.hw),
         (hc w hw).tendsto.matrix_det.eventually_ne hn]
       exact fun _ hc' hu' hw' hn' => cd_coeff hu' hw' hc' hn' }⟩

@[expose, instance_reducible]
noncomputable def extractProvider : ExtractAPI := Classical.choice hasExtractAPI

end

end Pulse.AP.Phy
end

namespace Assembly.Main
open Pulse.AP.Phy
attribute [scoped instance] physicalProvider extractProvider
end Assembly.Main

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
