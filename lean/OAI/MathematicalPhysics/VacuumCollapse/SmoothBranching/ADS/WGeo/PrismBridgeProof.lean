module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.PrismGaugeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Ray.FlowProof
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact

/-!
# Infinitesimal gauge and gauge estimates

We prove `GaugeBridge`. First, the boundary-term identity for a pure
gauge: extend the null ray into a surface using the deformation. By
the characteristic property the exterior derivative of the
tautological form restricted to the surface vanishes on the central
line, giving an identity between two derivatives there.

We also develop quantitative estimates through the doubling procedure.
These are used e.g. for comparing the loop return in different gauges;
see ADS ysetup.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo

set_option autoImplicit false

noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix

open _root_.Set _root_.Filter Matrix
open scoped Real _root_.ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

namespace Ray.Surface

open Extended

/-! ## A characteristic variation -/

section

variable {G A : ℝ → Mat 4 4} {ξ : V 3}

lemma read_gauge_term (s : Sense) {B : Mat 4 4} (hb : RootReg B)
    (D J : Mat 4 4) (v : V 3) :
    readReal B s v (Dᵀ * B + J + B * D) =
      readReal B s v J + rootCov B s v ⬝ᵥ (D *ᵥ rootRay B s v) := by
  rw [add_comm _ J, add_assoc, readReal_add]
  congr 1
  simp only [readReal]
  rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec, vecMul_transpose, swap_pair hb.symm (rootVec B s v),
    hb.base.lower_rootVec, dotProduct_comm, rootRay_eq, mulVec_smul, dotProduct_smul,
    smul_eq_mul, div_eq_mul_inv, mul_inv]
  ring

lemma deriv_tan {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {z : E} (h : HasTan 0 1 f z) : HasDerivAt f z 0 := by
  rw [← h.eq]; exact h.diff.hasFDerivAt.hasDerivAt

/-- Varying a metric `G` viewed through an also varying frame transformation
`A`, at a point with `A` identity. Freeze a velocity null at this point.
The tautological form, on the image velocity and with fixed spatial
momentum, varies at a rate given by reading the *total* metric variation.
-/
lemma first (s : Sense) (hg : ∀ r, RootReg (G r))
    (hd : DifferentiableAt ℝ G 0) (ha : DifferentiableAt ℝ A 0)
    (he : A 0 = 1) (hn : ξ ≠ 0) :
    HasDerivAt (fun r => rootCov (G r) s ξ ⬝ᵥ (A r *ᵥ rootRay (G 0) s ξ))
      (readReal (G 0) s ξ (deriv (fun r => pull (G r) (A r)) 0)) 0 := by
  have ht := HasTan.of_diff (v := 1) hd
  have hv := HasTan.of_diff (v := 1) ha
  have hj := tan_eq ht.transpose ht (Eventually.of_forall fun r => (hg r).symm)
  have hc := HasTan.const (0:ℝ) 1 ξ
  have hp := tan_signed s ht hc (hg 0) hn hj
  rw [zero_dotProduct, zero_sub] at hp
  have hk := tan_vecT hp.neg hc
  rw [neg_neg] at hk
  have hw := hv.mulVec (HasTan.const (0:ℝ) 1 (rootRay (G 0) s ξ))
  rw [mulVec_zero, add_zero] at hw
  have ht' := hk.dot hw
  rw [he, one_mulVec, dot_vecT, zero_dotProduct, add_zero, (hg 0).base.time_rootRay s hn,
    mul_one] at ht'
  unfold pull
  rw [(deriv_tan ((hv.transpose.matrix_mul ht).matrix_mul hv)).deriv,
    he, transpose_one, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul,
    read_gauge_term s (hg 0)]
  exact deriv_tan ht'

end

section

abbrev Plane := ℝ × ℝ

variable {b : ℝ}

lemma row {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Plane → E} {a : ℝ} (hf : DifferentiableAt ℝ f (a,b)) :
    HasDerivAt (fun r => f (r,b)) (fderiv ℝ f (a,b) (1,0)) a :=
  hf.hasFDerivAt.comp_hasDerivAt a ((hasDerivAt_id a).prodMk (hasDerivAt_const a b))

lemma col {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Plane → E} {a : ℝ} (hf : DifferentiableAt ℝ f (a,b)) :
    HasDerivAt (fun t => f (a,t)) (fderiv ℝ f (a,b) (0,1)) b :=
  hf.hasFDerivAt.comp_hasDerivAt b ((hasDerivAt_const b a).prodMk (hasDerivAt_id b))

lemma cross {β : Plane → Plane →L[ℝ] ℝ} (hd : DifferentiableAt ℝ β (0,b))
    (hz : alt β (0,b) (1,0) (0,1) = 0) {z : ℝ}
    (hr : HasDerivAt (fun r => β (r,b) (0,1)) z 0) :
    HasDerivAt (fun t => β (0,t) (1,0)) z b := by
  have h₁ := (row hd).clm_apply (hasDerivAt_const 0 (0,1))
  have h₂ := (col hd).clm_apply (hasDerivAt_const b (1,0))
  rw [map_zero,add_zero] at h₁ h₂
  rw [alt_apply, sub_eq_zero] at hz
  rw [hr.unique h₁, hz]; exact h₂

/-- Pull back to a surface. The second-coordinate direction is characteristic
at our point of interest. If the corresponding coefficient of the
tautological form varies across at rate `z`, so does the other coefficient
along the second-coordinate line. -/
lemma rectangle {g : Metric} (hg : Good g) (s : Sense)
    {F : Plane → Total} (hc : ContDiffAt ℝ 2 F (0,b))
    (hn : (F (0,b)).2 ∈ valid)
    (ht : HasDerivAt (fun t => F (0,t)) (ray g s (F (0,b))) b)
    {z : ℝ} (hr : HasDerivAt
      (fun r => alpha g s (F (r,b)) (fderiv ℝ F (r,b) (0,1))) z 0) :
    HasDerivAt (fun t => alpha g s (F (0,t)) (fderiv ℝ F (0,t) (1,0))) z b := by
  have ha := diff_alpha hg s hn
  let β (y : Plane) := (alpha g s (F y)).comp (fderiv ℝ F y)
  have hd := hc.of_le (by decide : (1:ℕ∞ω) ≤ 2)
  have hb : DifferentiableAt ℝ β (0,b) :=
    (ha.comp _ hd.differentiableAt_one).clm_comp
      (hc.fderiv_right le_rfl).differentiableAt_one
  refine cross hb ?_ hr
  rw [← pull_alt hd ha hb (Eventually.of_forall fun _ _ => rfl),
    (col hd.differentiableAt_one).unique ht, char hg s hn]

end

variable {ψ : ℝ → ESU → ESU}

def Regular (ψ : ℝ → ESU → ESU) (x : ESU) : Prop :=
  ContDiffAt ℝ 2 (Function.uncurry fun r => liftMap (ψ r)) (0,incl x)

lemma mk_regular {x : ESU}
    (h : CdAt (line ×ᵐ ESU) ESU 2 (Function.uncurry ψ) (0,x)) :
    Regular ψ x := by
  have hc := (cm_incl _).comp _ h
  rw [← project_incl x] at hc
  have he : CdAt (line ×ᵐ (line ×ᵐ flat 4)) (line ×ᵐ ESU) 2
      (Prod.map id project) (0,incl x) :=
    CdAt.prodMap _ (reg_line.id _) (cd_project (incl_ne x))
  exact (cmAt_iff_contDiffAt (line ×ᵐ (line ×ᵐ flat 4))).mp
    (without_expected_type hc.comp (N := line ×ᵐ ESU) (M := line ×ᵐ (line ×ᵐ flat 4))
      (p := Prod.map id project) (0,incl x) he)

lemma Regular.incl_cd {x : ESU} (h : Regular ψ x) :
    ContDiffAt ℝ 2 (fun r => incl (ψ r x)) 0 :=
  ((show ContDiffAt .. from h).comp (f := fun r => (r,incl x)) 0
    (contDiffAt_id.prodMk contDiffAt_const)).congr_of_eventuallyEq
      (Eventually.of_forall fun r => (lift_incl (incl ∘ ψ r) x).symm)

lemma Regular.jac {x : ESU} (h : Regular ψ x) :
    DifferentiableAt ℝ (fun r => frameJac (ψ r) x) 0 := by
  have hi := h.incl_cd.of_le (by decide : (1:ℕ∞ω) ≤ 2)
  have hf : ContDiffAt ℝ 1 (fun r => fderiv ℝ (liftMap (ψ r)) (incl x)) 0 :=
    ContDiffAt.fderiv h contDiffAt_const le_rfl
  apply ContDiffAt.differentiableAt_one
  apply contDiffAt_matrix.mpr
  intro i j
  have hd := hf.clm_apply (contDiffAt_const (c := boxFrame x (Pi.single j 1)))
  exact contDiffAt_pi.mp (cd_vecT hd.fst (cd_coframe hi.snd hd.snd (incl_ne _))) i

lemma Regular.slice {x : ESU} (h : Regular ψ x) :
    ∀ᶠ r in 𝓝 0, ContDiffAt ℝ 1 (liftMap (ψ r)) (incl x) := by
  unfold Regular at h
  filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually
    (h.eventually (by decide))] with r hr
  exact (hr.comp (f := fun z => (r,z)) (incl x)
    (contDiffAt_const.prodMk contDiffAt_id)).of_le (by decide)

section

variable {g : Metric} (hg : Good g) (s : Sense) {b : ℝ}
  {x : ℝ → ESU} {ξ : ℝ → V 3}

def sheet (ψ : ℝ → ESU → ESU) (x : ℝ → ESU) (ξ : ℝ → V 3) (y : Plane) : Total :=
  seat (ψ y.1 (x y.2)) (ξ y.2)

lemma cd_sheet (h : Regular ψ (x b))
    (hx : ContDiffAt ℝ 2 (incl ∘ x) b) (hp : ContDiffAt ℝ 2 ξ b) :
    ContDiffAt ℝ 2 (sheet ψ x ξ) (0,b) := by
  unfold Regular at h
  have e : ContDiffAt ℝ 2 (fun y : Plane => incl (ψ y.1 (x y.2))) (0,b) :=
    (without_expected_type h.comp (f := fun y : Plane => (y.1,incl (x y.2))) (0,b)
      (contDiffAt_fst.prodMk (without_expected_type hx.comp ((0:ℝ),b) contDiffAt_snd))).congr_of_eventuallyEq
        (Eventually.of_forall fun y => (lift_incl (incl ∘ ψ y.1) (x y.2)).symm)
  exact e.fst.prodMk (e.snd.prodMk (hp.comp _ contDiffAt_snd))

lemma deriv_base {f : ℝ → Total} {v : Total} (hf : HasDerivAt f v b) :
    HasDerivAt (fun t => ((f t).1,(f t).2.1)) (v.1,v.2.1) b :=
  ((ContinuousLinearMap.fst ℝ ℝ Space).hasFDerivAt.comp_hasDerivAt b hf).prodMk
    (((ContinuousLinearMap.fst ℝ _ _).comp
      (ContinuousLinearMap.snd ℝ ℝ Space)).hasFDerivAt.comp_hasDerivAt b hf)

lemma alpha_row (g : Metric)
    (hf : DifferentiableAt ℝ (sheet ψ x ξ) (0,b)) (he : ψ 0 (x b) = x b) :
    alpha g s (sheet ψ x ξ (0,b)) (fderiv ℝ (sheet ψ x ξ) (0,b) (1,0)) =
      rootCov (g (x b)) s (ξ b) ⬝ᵥ dx ψ (x b) := by
  have h := deriv_base (row hf)
  change HasDerivAt (fun r => incl (ψ r (x b))) _ _ at h
  rw [sheet, alpha_seat]
  dsimp only
  rw [he, dx, h.deriv]

lemma alpha_col (g : Metric) {r : ℝ} {v : V 4}
    (hf : DifferentiableAt ℝ (sheet ψ x ξ) (r,b))
    (hx : HasDerivAt (incl ∘ x) (boxFrame (x b) v) b)
    (hc : ContDiffAt ℝ 1 (liftMap (ψ r)) (incl (x b))) :
    alpha g s (sheet ψ x ξ (r,b)) (fderiv ℝ (sheet ψ x ξ) (r,b) (0,1)) =
      rootCov (g (ψ r (x b))) s (ξ b) ⬝ᵥ (frameJac (ψ r) (x b) *ᵥ v) := by
  have hd := hc.differentiableAt_one.hasFDerivAt.comp_hasDerivAt b hx
  have h := deriv_base (col hf)
  have e := h.unique (hd.congr_of_eventuallyEq
    (Eventually.of_forall fun t => (lift_incl (incl ∘ ψ r) (x t)).symm))
  rw [sheet, alpha_seat, frameJac_mulVec, e]

variable [GaugeTheory]
include hg

lemma read (h : Regular ψ (x b)) (he : ψ 0 =ᶠ[𝓝 (x b)] id)
    (hx : ContDiffAt ℝ 2 (incl ∘ x) b) (hp : ContDiffAt ℝ 2 ξ b) (hn : ξ b ≠ 0)
    (hd : HasDerivAt (fun t => seat (x t) (ξ t))
      (ray g s (seat (x b) (ξ b))) b) :
    HasDerivAt (fun t => rootCov (g (x t)) s (ξ t) ⬝ᵥ dx ψ (x t))
      (readReal (g (x b)) s (ξ b) (ds g ψ (x b))) b := by
  have hu (z : ESU) : ContinuousAt project (incl z) :=
    (cd_project (k := 1) (incl_ne z)).continuousAt
  have hc : ContinuousAt x b :=
    ((hu _).comp (f := incl ∘ x) hx.continuousAt).congr
      (Eventually.of_forall fun _ => project_incl _)
  have ht := hc.eventually he
  have h0 : ψ 0 (x b) = x b := he.eq_of_nhds
  have hf := cd_sheet h hx hp
  have hf' := (hf.eventually (by decide)).mono fun _ hz => hz.differentiableAt (by decide)
  refine (rectangle hg s hf (valid_seat _ hn) ?_ ?_).congr_of_eventuallyEq ?_
  rotate_right
  · filter_upwards [ht, (continuousAt_const.prodMk continuousAt_id).eventually hf']
      with t he' hd'
    exact (alpha_row s g hd' he').symm
  · rw [show sheet ψ x ξ (0,b) = seat (x b) (ξ b) from congrArg (seat · (ξ b)) h0]
    exact hd.congr_of_eventuallyEq (ht.mono fun t ht' => congrArg (seat · (ξ t)) ht')
  · have hj : frameJac (ψ 0) (x b) = 1 := by
      rw [frameJac_eq (Cylinder.cd_of_liftMap h.slice.self_of_nhds),
        h0, jac_congr he, jac_id, Matrix.mul_one, ESU.coframe_mul_frame]
    have hc' : ContDiffAt ℝ 2 (fun r => g (ψ r (x b))) 0 :=
      ((hg.cd _ (incl_ne _)).comp (f := fun r => incl (ψ r (x b))) 0 h.incl_cd
        ).congr_of_eventuallyEq (Eventually.of_forall fun _ => (lift_incl ..).symm)
    have hw := first s (fun r => hg.reg (ψ r (x b)))
      (hc'.differentiableAt (by decide)) h.jac hj hn
    simp only [h0] at hw
    apply hw.congr_of_eventuallyEq
    filter_upwards [h.slice, (continuousAt_id.prodMk continuousAt_const).eventually hf']
      with r hc'' hd'
    refine alpha_col s g hd' ?_ hc''
    rw [← base_ray_seat hg s _ hn]; exact deriv_base hd

end

variable [FlowTheory]

lemma cd_track {g : Metric} (hg : Good g) (s : Sense) (a : ℝ) {p : Point} (hp : p.2 ≠ 0) :
    ContDiff ℝ 2 (fun t => pack (flow g s a t p)) := by
  refine (contDiff_succ_iff_deriv (n := 1)).mpr
    ⟨fun t => (hg.flow_deriv s a t hp).differentiableAt,
      fun he => ((by decide : (1:ℕ∞ω) ≠ ω) he).elim, ?_⟩
  rw [funext (fun t => (hg.flow_deriv s a t hp).deriv), contDiff_iff_contDiffAt]
  intro t
  let q u := pack (flow g s a u p)
  have hc : ContDiffAt ℝ 1 q t :=
    ((hg.cd_joint s a t (pack_valid hp)).comp (f := fun u => (a,u,pack p)) t
      (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))
      ).congr_of_eventuallyEq (Eventually.of_forall fun _ => (liftFlow_pack ..).symm)
  exact (hg.cd_field s t (pack_valid (hg.flow_ne s a t hp))).comp
    (f := fun u => (u,q u)) t (contDiffAt_id.prodMk hc)

lemma infinitesimal [GaugeTheory] {g : Metric} (hg : Good g)
    {ψ : ℝ → ESU → ESU} (t b : ℝ) {q : Point} (hq : q.2 ≠ 0) :
    let p := fun u => flow g .pos t u q
    let x := fun u => ((u,(p u).1) : ESU)
    CdAt (line ×ᵐ ESU) ESU 2 (Function.uncurry ψ) (0,x b) →
    ψ 0 =ᶠ[𝓝 (x b)] id →
    HasDerivAt (fun u => rootCov (g (x u)) .pos (p u).2 ⬝ᵥ dx ψ (x u))
      (readReal (g (x b)) .pos (p b).2 (ds g ψ (x b))) b := by
  intro p x h he
  have hc := (cd_track hg .pos t hq).contDiffAt (x := b)
  exact read hg .pos (x := x) (ξ := fun u => (p u).2) (mk_regular h) he
    (contDiffAt_id.prodMk hc.fst) hc.snd (hg.flow_ne .pos t b hq)
    ((hasDerivAt_id b).prodMk (hg.flow_deriv .pos t b hq))

end Ray.Surface

/-! ## Compact jet comparisons -/

namespace Ray

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {x : E} {f g : E → F} {h : E → G} {R S : ℝ}

@[expose] public section

def jetFee (n : ℕ) (R : ℝ) : ℝ := n.factorial * max 1 R ^ n

lemma jetFee_pos (n : ℕ) (R : ℝ) : 0 < jetFee n R := by
  unfold jetFee
  have := Nat.factorial_pos n
  positivity

namespace JetOK

lemma self (hc : ContDiffAt ℝ n f x) : JetOK n f x (jnorm n f x) := ⟨hc,le_rfl⟩

lemma nonneg (hf : JetOK n f x R) : 0 ≤ R := (norm_nonneg _).trans hf.norm

lemma sub (hf : JetOK n f x R) (hg : JetOK n g x S) : JetOK n (f - g) x (R + S) :=
  ⟨hf.cd.sub hg.cd,(jnorm_sub hf.cd hg.cd).trans (add_le_add hf.le hg.le)⟩

lemma pair (hf : JetOK n f x R) (hh : JetOK n h x S) :
    JetOK n (fun y => (f y,h y)) x (max R S) :=
  let hc := hf.cd.prodMk hh.cd
  ⟨hc,(jnorm_prod hc).le.trans (max_le_max hf.le hh.le)⟩

lemma const {c : F} (hle : ‖c‖ ≤ R) : JetOK n (fun _ => c) x R :=
  ⟨contDiffAt_const,(jnorm_const ..).le.trans hle⟩

lemma comp {p : F → G} (hf : JetOK n f x R) (hp : JetOK n p (f x) S) :
    JetOK n (p ∘ f) x (jetFee n R * S) := by
  refine ⟨hp.cd.comp x hf.cd, (jnorm_comp hp.cd hf.cd).trans ?_⟩
  rw [jetFee, mul_right_comm _ (_ ^ _)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hp.le (by positivity))
    (pow_le_pow_left₀ (by positivity) (max_le_max le_rfl hf.le) n)
    (by positivity) (mul_nonneg (by positivity) hp.nonneg)

lemma compact {s : Set E} (hs : IsCompact s) (hf : ∀ z ∈ s, ContDiffAt ℝ n f z) :
    ∃ C, 0 < C ∧ ∀ z ∈ s, JetOK n f z C := by
  have hc : ContinuousOn (jnorm n f) s :=
    fun z hz => (hf z hz).continuousAt_jnorm.continuousWithinAt
  obtain ⟨C,hC⟩ := (hs.image_of_continuousOn hc).bddAbove
  exact ⟨max C 1, by positivity, fun z hz => ⟨hf z hz,
    (hC (mem_image_of_mem _ hz)).trans (le_max_left ..)⟩⟩

lemma order {m : ℕ} (hf : JetOK n f x R) (hm : m ≤ n) : JetOK m f x R :=
  ⟨hf.cd.of_le (Nat.cast_le.mpr hm),(jnorm_mono hm).trans hf.le⟩

lemma clm (hf : JetOK n f x R) (L : F →L[ℝ] G) (hl : ‖L‖ ≤ 1) :
    JetOK n (L ∘ f) x R :=
  ⟨L.contDiff.contDiffAt.comp x hf.cd,(jnorm_clm_comp_of_le_one L hf.cd hl).trans hf.le⟩

lemma derivJet (hf : JetOK (n+1) f x R) : JetOK n (fderiv ℝ f) x R :=
  ⟨hf.cd.fderiv_right (by simp),jnorm_fderiv_le.trans hf.le⟩

lemma on (hf : JetOK n f x R) {s : Set E} (hs : UniqueDiffOn ℝ s) (hx : x ∈ s)
    (hg : ContDiffAt ℝ n g x) (he : EqOn g f s) : JetOK n g x R := by
  refine ⟨hg,jnorm_le_iff.mpr fun m hm => ?_⟩
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv hs (hg.of_le (Nat.cast_le.mpr hm)) hx,
    he.iteratedFDerivWithin m hx,
    iteratedFDerivWithin_eq_iteratedFDeriv hs (hf.cd.of_le (Nat.cast_le.mpr hm)) hx]
  exact jnorm_le_iff.mp hf.le m hm

lemma scale_down (hf : JetOK n f x R) {r : ℝ} (hr : 0 < r) (hle : R ≤ r) :
    JetOK n (r⁻¹ • f) x 1 := by
  simpa only [abs_of_pos (inv_pos.mpr hr),inv_mul_cancel₀ hr.ne'] using
    (hf.mono hle).smul r⁻¹

end JetOK

lemma le_mul_of_right {a b c : ℝ} (h : ∀ᶠ r in 𝓝[>] b, a ≤ c*r) : a ≤ c*b :=
  ge_of_tendsto (tendsto_const_nhds.mul (tendsto_id'.mpr nhdsWithin_le_nhds)) h

lemma cd_sl_both [CompleteSpace F] {k : ℕ∞ω} (hk : k ≠ ω) {v : E} {r : ℝ}
    (hf : ContDiffAt ℝ (k+1) f x) (hf' : ContDiffAt ℝ (k+1) f (x+r • v)) :
    ContDiffAt ℝ k (sl f) (x,v,r) := by
  rcases eq_or_ne r 0 with rfl|hr
  · exact cd_sl hk hf v
  let p := (x,v,r)
  have h1 := hf.comp p contDiffAt_fst
  have h2 := hf'.comp (f := fun z => z.1 + z.2.2 • z.2.1) p
    (contDiffAt_fst.add (contDiffAt_snd.snd.smul contDiffAt_snd.fst))
  have h3 := (contDiffAt_snd.snd.inv (x := p) hr).smul (h2.sub h1)
  exact (h3.of_le (le_add_of_nonneg_right bot_le)).congr_of_eventuallyEq <|
    (continuousAt_snd.snd.eventually_ne hr).mono fun _ hz => ite_eq_right hz

/-- Smooth postcomposition is uniformly Lipschitz on bounded jets with values
in compact sets. The divided difference even has bounded jets. -/
lemma jet_lip [ProperSpace F] [CompleteSpace G] {s : Set F} {p : F → G}
    (hs : IsCompact s) (hp : ∀ z ∈ s, ContDiffAt ℝ (n+1) p z) (L : ℝ) :
    ∃ C, 0 < C ∧ ∀ {u v : E → F} {z}, JetOK n u z L → JetOK n v z L →
      u z ∈ s → v z ∈ s → jnorm n (p ∘ u - p ∘ v) z ≤ C * jnorm n (u-v) z := by
  let d := s ×ˢ _root_.Metric.closedBall (0 : F) 1 ×ˢ Icc 0 (L+L+1)
  have hd : IsCompact (d ∩ {q | q.1 + q.2.2 • q.2.1 ∈ s}) :=
    (hs.prod ((isCompact_closedBall ..).prod isCompact_Icc)).inter_right
      (hs.isClosed.preimage (continuous_fst.add (continuous_snd.snd.smul continuous_snd.fst)))
  obtain ⟨C,hC,h⟩ := JetOK.compact (n := n) (f := sl p) hd fun q hq =>
    cd_sl_both (by simp) (hp _ hq.1.1) (hp _ hq.2)
  let D := max L (max 1 (L+L+1))
  refine ⟨jetFee n D * C, mul_pos (jetFee_pos ..) hC, ?_⟩
  intro u v z hu hv hu' hv'
  apply le_mul_of_right
  filter_upwards [Ioc_mem_nhdsGT ((hu.sub hv).le.trans_lt (lt_add_one _))]
    with r hr
  have hr' : 0 < r := lt_of_le_of_lt (jnorm_nonneg ..) hr.1
  let w := r⁻¹ • (u-v)
  have hw : JetOK n w z 1 := (JetOK.self (hu.sub hv).cd).scale_down hr' hr.1.le
  have e (y) : v y + r • w y = u y := by
    simp only [w, Pi.smul_apply, Pi.sub_apply, smul_inv_smul₀ hr'.ne', add_sub_cancel]
  have hs := h (v z,w z,r)
    ⟨⟨hv', by simpa using hw.norm, hr'.le, hr.2⟩, show v z + r • w z ∈ s by rwa [e]⟩
  have ha := hv.pair (hw.pair (JetOK.const (show ‖r‖ ≤ L+L+1 by
    rw [Real.norm_of_nonneg hr'.le]; exact hr.2)))
  have hb := ((ha.comp hs).smul r).le
  have he : r • ((sl p) ∘ fun y => (v y,w y,r)) = p ∘ u - p ∘ v :=
    funext fun y => (smul_sl ..).trans (by rw [e]; rfl)
  rw [abs_of_pos hr', mul_comm r, he] at hb
  exact hb

end
end Ray

namespace Panel

/-! ## Uniform estimates on the stereographic panels -/

open Ray DiskChart

@[expose] public section

def flip : Sense → ESU → ESU
  | .pos => id
  | .neg => ESU.mirror

def coord (s : Sense) : ESU → V 4 := ESU.stereo ∘ flip s

def fromCoord (s : Sense) : V 4 → ESU := flip s ∘ ESU.stereo.symm

/-- Annulus and a panel with a fixed margin; used for uniform bounds. -/
structure Here (s : Sense) (x : ℝ × V 4) : Prop where
  ann : rad x.2 ∈ Icc (1/2) 2
  margin : -0.6 ≤ ESU.z (flip s (project x))

/-- Operation in stereo coordinates. -/
structure Smooth {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (K : V 4 × E → F) : Prop where
  cd : ContDiff ℝ ∞ K
  shift x r y : K (x + tx r 0,y) = K (x,y)

variable {s : Sense} {x : ℝ × V 4} {k : ℕ∞ω}

lemma flip_flip (s : Sense) (p : ESU) : flip s (flip s p) = p := by
  cases s
  · rfl
  · exact ESU.mirror_mirror p

lemma cd_flip (s : Sense) : Cd ESU ESU k (flip s) := by
  cases s
  · exact ESU.reg.id
  · exact ESU.cd_mirror

lemma coord_shift (s : Sense) (r : ℝ) (p : ESU) :
    coord s (ESU.shift r p) = coord s p + tx r 0 := by
  cases s
  · exact stereo_shift r p
  · exact stereo_shift r (ESU.mirror p)

lemma cd_from (s : Sense) : Cd (flat 4) ESU k (fromCoord s) :=
  (cd_flip s).comp ESU.cd_stereo_symm

lemma from_coord {p : ESU} (hp : flip s p ∈ ESU.stereo.source) :
    fromCoord s (coord s p) = p := by
  rw [fromCoord, coord, Function.comp_apply, Function.comp_apply,
    ESU.stereo.left_inv hp, flip_flip]

lemma z_flip (s : Sense) (p : ESU) : ESU.z (flip s p) = s.val * ESU.z p := by
  cases s
  · rw [Sense.val, one_mul]; rfl
  · rw [Sense.val, neg_one_mul]; exact ESU.z_mirror _

lemma coord_eq_fold {p : ESU} (hp : 0 ≤ ESU.z (flip s p)) :
    coord s p = foldDisk p := by
  have h : foldDisk (flip s p) = foldDisk p := by
    cases s
    · rfl
    · exact foldDisk_mirror p
  rw [foldDisk, ite_eq_left hp] at h; exact h

lemma ann_ne (hx : rad x.2 ∈ Icc (1/2) 2) : x.2 ≠ 0 :=
  rad_pos_iff.mp (lt_of_lt_of_le (by norm_num) hx.1)

lemma face_mem (hx : x.2 ≠ 0) : x ∈ faceSide s ↔ 0 ≤ ESU.z (flip s (project x)) := by
  rw [faceSide_mem hx, z_flip]

lemma some_side (p : ESU) : ∃ s, 0 ≤ ESU.z (flip s p) := by
  rcases le_total 0 (ESU.z p) with h|h
  · exact ⟨.pos, h⟩
  · exact ⟨.neg, by rw [flip, ESU.z_mirror]; exact neg_nonneg.mpr h⟩

lemma here (hx : rad x.2 ∈ Icc (1/2) 2) (hz : 0 ≤ ESU.z (flip s (project x))) : Here s x :=
  ⟨hx, le_trans (by norm_num) hz⟩

lemma Here.source (h : Here s x) : flip s (project x) ∈ ESU.stereo.source := by
  rw [ESU.mem_stereo]; linarith only [h.margin]

lemma Here.cd (h : Here s x) : ContDiffAt ℝ k (Ray.lift (coord s)) x :=
  cd_lift (((ESU.isChart_stereo.cdAt h.source).comp _ (cd_flip s _)).cmAt) (ann_ne h.ann)

lemma Here.center (h : Here s x) : Here s (0,x.2) := by
  refine ⟨h.ann, ?_⟩
  have hm := h.margin
  rw [z_flip] at hm ⊢
  exact hm

lemma compact_here (s : Sense) : IsCompact {x | Here s x ∧ x.1 = 0} := by
  let d := ({0} : Set ℝ) ×ˢ {v : V 4 | rad v ∈ Icc (1/2) 2}
  have hd : IsCompact d := isCompact_singleton.prod (compact_shell ..)
  have hc : ContinuousOn (ESU.z ∘ (flip s) ∘ project) d :=
    fun z hz => ((ESU.cm_z (k := 1)).continuous.continuousAt.comp
      ((cd_flip (k := 1) s _).continuousAt.comp
        (cd_project (k := 1) (ann_ne hz.2)).continuousAt)).continuousWithinAt
  have he : {x | Here s x ∧ x.1 = 0} =
      d ∩ (ESU.z ∘ flip s ∘ project) ⁻¹' Ici (-0.6) :=
    Set.ext fun _ => ⟨fun h => ⟨⟨h.2,h.1.ann⟩,h.1.margin⟩, fun h => ⟨⟨h.1.2,h.2⟩,h.1.1⟩⟩
  rw [he]
  exact hd.of_isClosed_subset (hc.preimage_isClosed_of_isClosed hd.isClosed isClosed_Ici)
    inter_subset_left

variable {n : ℕ}

lemma coord_jet (s : Sense) :
    ∃ C, 0 < C ∧ ∀ {x}, Here s x →
      JetOK n (fun z => coord s (project z) - tx x.1 0) x C := by
  obtain ⟨C,hC,h⟩ := JetOK.compact (n := n) (compact_here s) fun _ hz => hz.1.cd
  refine ⟨C,hC, fun {x} hx => ?_⟩
  have e : x + (-x.1,(0 : V 4)) = (0,x.2) := Prod.ext (add_neg_cancel _) (add_zero _)
  have h₁ := h _ ⟨hx.center,rfl⟩
  rw [← e] at h₁
  refine h₁.shift.congr (Eventually.of_forall fun z => ?_)
  have he : project (z + (-x.1,(0 : V 4))) = ESU.shift (-x.1) (project z) :=
    Prod.ext rfl (congrArg unit (add_zero _))
  dsimp only
  change _ = coord s (project _)
  rw [he, coord_shift, sub_eq_add_neg, ← tx_neg, neg_zero]

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {K : V 4 × E → F}

lemma coord_pull_jet (s : Sense) :
    ∃ C, 0 < C ∧ ∀ {x}, Here s x → ∀ {u : V 4 → E} {R},
      JetOK n u (coord s (project x)) R →
        JetOK n (Ray.lift (u ∘ coord s)) x (C * R) := by
  obtain ⟨C,-,h⟩ := coord_jet (n := n) s
  refine ⟨jetFee n C, jetFee_pos .., ?_⟩
  intro x hx u R hu
  rw [← sub_add_cancel (coord s (project x)) (tx x.1 0)] at hu
  exact ((h hx).comp hu.shift).congr
    (Eventually.of_forall fun z => (congrArg u (sub_add_cancel ..)).symm)

/-- The panel formula for an input field on the disk. -/
def patch (K : V 4 × E → F) (s : Sense) (u : V 4 → E) (p : ESU) : F :=
  K (coord s p, u (coord s p))

lemma patch_shift (hk : Smooth K) (u : V 4 → E) (r : ℝ) (p : ESU) :
    patch K s u (ESU.shift r p) = patch K s (fun z => u (z + tx r 0)) p := by
  rw [patch, coord_shift, hk.shift]
  rfl

private lemma order_le (m : ℕ) : (m : ℕ∞ω) ≤ ∞ :=
  WithTop.coe_le_coe.mpr le_top

lemma patch_cd (hk : Smooth K) (hx : Here s x) {u : V 4 → E}
    (hu : ContDiffAt ℝ n u (coord s (project x))) :
    ContDiffAt ℝ n (Ray.lift (patch K s u)) x :=
  ((hk.cd.of_le (order_le n)).contDiffAt.comp (f := fun z => (z,u z)) _
    (contDiffAt_id.prodMk hu)).comp (f := Ray.lift (coord s)) _ hx.cd

variable [ProperSpace E] [CompleteSpace F]

/-- Two fields processed by the panel formula. Result in lifted norm, in
terms of jets **at just the point used in the formula**. -/
lemma patch_lip (hk : Smooth K) (n : ℕ) (s : Sense) (R : ℝ) :
    ∃ C, 0 < C ∧ ∀ {x}, Here s x → ∀ {u v : V 4 → E},
      JetOK n u (coord s (project x)) R → JetOK n v (coord s (project x)) R →
      JetOK n (Ray.lift (patch K s u) - Ray.lift (patch K s v)) x
        (C * jnorm n (u-v) (coord s (project x))) := by
  obtain ⟨A,-,ha⟩ := coord_jet (n := n) s
  obtain ⟨B,hB,hb⟩ := coord_pull_jet (E := E) (n := n) s
  let D := max A (B*R)
  have hc : ContDiff ℝ ((n:ℕ∞ω)+1) K :=
    hk.cd.of_le (by exact_mod_cast order_le (n+1))
  obtain ⟨L,hL,hl⟩ := jet_lip (E := ℝ × V 4) (isCompact_closedBall 0 D)
    (fun _ _ => hc.contDiffAt) D
  refine ⟨L*B,mul_pos hL hB, ?_⟩
  intro x hx u v hu hv
  refine ⟨(patch_cd hk hx hu.cd).sub (patch_cd hk hx hv.cd), ?_⟩
  have hu' := (ha hx).pair (hb hx hu)
  have hv' := (ha hx).pair (hb hx hv)
  let P (w : V 4 → E) (z : ℝ × V 4) :=
    (coord s (project z) - tx x.1 0, Ray.lift (w ∘ coord s) z)
  have he w : Ray.lift (patch K s w) = K ∘ P w := by
    funext z
    change K (coord s (project z), _) = K (_ - _, _)
    rw [← hk.shift (_ - _) x.1, sub_add_cancel]
    rfl
  rw [he, he, mul_assoc]
  refine (hl hu' hv' (mem_closedBall_zero_iff.mpr hu'.norm)
    (mem_closedBall_zero_iff.mpr hv'.norm)).trans
    (mul_le_mul_of_nonneg_left ?_ hL.le)
  have hd := hb hx (JetOK.self (hu.sub hv).cd)
  have hd' := (JetOK.const (show ‖(0 : V 4)‖ ≤ 0 by simp)).pair hd
  rw [max_eq_right hd.nonneg] at hd'
  exact (hd'.congr (g := P u - P v) (Eventually.of_forall fun _ => Prod.ext (sub_self _) rfl)).le

lemma patch_linear (hk : Smooth K) (hm : ∀ x (r : ℝ) y, K (x,r • y) = r • K (x,y))
    (n : ℕ) (s : Sense) :
    ∃ C, 0 < C ∧ ∀ {x}, Here s x → ∀ {u : V 4 → E} {R},
      JetOK n u (coord s (project x)) R →
      JetOK n (Ray.lift (patch K s u)) x (C * R) := by
  obtain ⟨C,hC,h⟩ := patch_lip hk n s 1
  refine ⟨C,hC,?_⟩
  intro x hx u R hu
  let r := R+1
  have hr : 0 < r := add_pos_of_nonneg_of_pos hu.nonneg zero_lt_one
  have hb := h hx (hu.scale_down hr (le_add_of_nonneg_right zero_le_one))
    (v := 0) (.const (show ‖(0:E)‖ ≤ 1 by simp))
  have hz : Ray.lift (patch K s 0) = 0 := by
    funext z
    change K (_,0) = 0
    rw [← smul_zero (0:ℝ), hm, zero_smul]
  rw [hz, sub_zero, sub_zero, jnorm_const_smul _ hu.cd, Real.norm_of_nonneg
    (inv_nonneg.mpr hr.le)] at hb
  have hc := hb.smul r
  rw [abs_of_pos hr, mul_left_comm, mul_inv_cancel_left₀ hr.ne'] at hc
  refine JetOK.mono (hc.congr (Eventually.of_forall fun _ => ?_))
    (mul_le_mul_of_nonneg_left hu.le hC.le)
  change K (_,_) = r • K (_,r⁻¹ • _)
  rw [hm, smul_inv_smul₀ hr.ne']

end

end Panel

namespace Panel

open Ray DiskChart

@[expose] public def cols {m n : ℕ} : (V n →L[ℝ] V m) →L[ℝ] Mat m n :=
  LinearMap.toContinuousLinearMap {
    toFun := fun L => Matrix.of fun i j => L (Pi.single j 1) i
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }

public lemma jacmat_eq {m n : ℕ} (φ : V n → V m) (x : V n) :
    jacmat φ x = cols (fderiv ℝ φ x) := rfl

public lemma norm_cols {m n : ℕ} : ‖@cols m n‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro L
  rw [one_mul, Matrix.norm_le_iff (norm_nonneg _)]
  intro i j
  exact (norm_le_pi_norm (L (Pi.single j 1)) i).trans
    ((L.le_opNorm _).trans (by rw [Pi.norm_single,norm_one,mul_one]))

public lemma jac_jet {m n k : ℕ} {φ : V n → V m} {x : V n} {R : ℝ}
    (h : JetOK (k+1) φ x R) : JetOK k (jacmat φ) x R :=
  h.derivJet.clm cols norm_cols

public lemma jac_sub {m n : ℕ} {φ χ : V n → V m} {x : V n}
    (h : DifferentiableAt ℝ φ x) (h' : DifferentiableAt ℝ χ x) :
    jacmat (φ - χ) x = jacmat φ x - jacmat χ x := by
  rw [jacmat_eq, fderiv_sub h h', map_sub]; rfl

/-! ### Gauge formula -/

abbrev Input := V 4 × Mat 4 4
abbrev Output := (ℝ × V 4) × Mat 4 4

def input (d : V 4 → V 4) (x : V 4) : Input := (d x,jacmat d x)

def north (x y : V 4) (D : Mat 4 4) :=
  diskCo y * (1 + D) * diskFrame x

def panelJac (s : Sense) (x y : V 4) (D : Mat 4 4) :=
  match s with
  | .pos => north x y D
  | .neg => ESU.mirrorRot (ESU.stereo.symm y) * north x y D *
      (ESU.mirrorRot (ESU.stereo.symm x))ᵀ

def encode (s : Sense) (p : V 4 × Input) : Output :=
  let y := p.1 + p.2.1
  (incl (fromCoord s y) - incl (fromCoord s p.1), panelJac s p.1 y p.2.2 - 1)

public lemma from_shift (s : Sense) (x : V 4) (r : ℝ) :
    fromCoord s (x + tx r 0) = ESU.shift r (fromCoord s x) := by
  simp only [fromCoord, Function.comp_apply]
  rw [unstereo_shift]
  cases s <;> rfl

lemma smooth (s : Sense) : Smooth (encode s) where
  cd := by
    have hx : ContDiff ℝ ∞ (fun p : V 4 × Input => p.1) := contDiff_fst
    have hy := hx.add (contDiff_snd.fst)
    have hb : ContDiff ℝ ∞ (incl ∘ fromCoord s) :=
      cm_flat_iff.mp (ESU.cm_incl.comp (cd_from s))
    have hm : ContDiff ℝ ∞ (ESU.mirrorRot ∘ ESU.stereo.symm) :=
      cm_flat_iff.mp (ESU.cm_mirrorRot.comp ESU.cd_stereo_symm)
    have hn : ContDiff ℝ ∞ (fun p : V 4 × Input => north p.1 (p.1+p.2.1) p.2.2) :=
      ((cd_diskCo.comp hy).matrix_mul (contDiff_const.add contDiff_snd.snd)
        ).matrix_mul (cd_diskFrame.comp hx)
    have hj : ContDiff ℝ ∞ (fun p : V 4 × Input => panelJac s p.1 (p.1+p.2.1) p.2.2) := by
      cases s
      · exact hn
      · exact ((hm.comp hy).matrix_mul hn).matrix_mul (hm.comp hx).matrix_transpose
    have hj' := hj.sub (contDiff_const (c := 1))
    exact ((hb.comp hy).sub (hb.comp hx)).prodMk hj'
  shift := by
    intro x r z
    simp only [encode]
    have hj y : panelJac s (x + tx r 0) (y + tx r 0) z.2 = panelJac s x y z.2 := by
      have h : north (x+tx r 0) (y+tx r 0) z.2 = north x y z.2 := by
        rw [north, diskCo_shift, diskFrame_shift]; rfl
      cases s
      · exact h
      · rw [panelJac, h, unstereo_shift, unstereo_shift]; rfl
    rw [add_right_comm x, from_shift, from_shift, hj]
    exact Prod.ext (Prod.ext (add_sub_add_right_eq_sub ..) rfl) rfl
variable [GaugeTheory] {ψ : V 4 → V 4} (hp : EvenMap ψ)
include hp

lemma north_eq {x : V 4} (hx : x ∈ tube) :
    frameJac (castDiffeo ψ) (ESU.stereo.symm x) =
      north x (ψ x) (jacmat (ψ-id) x) := by
  rw [north, jac_sub (hp.smooth.differentiable (by decide) x) differentiableAt_id,
    jacmat_id, add_sub_cancel, ← hp.frame_cast_aux hx, Matrix.mul_assoc,
    diskCo_diskFrame, Matrix.mul_one]

lemma jac_eq (s : Sense) {x : V 4} (hx : x ∈ tube) :
    frameJac (castDiffeo ψ) (fromCoord s x) =
      panelJac s x (ψ x) (jacmat (ψ-id) x) := by
  cases s
  · exact north_eq hp hx
  · have h := hp.frame_mirror (ESU.stereo.symm x)
    rw [cast_unstereo hx] at h
    rw [panelJac, ← north_eq hp hx, h, Matrix.mul_assoc,
      mul_eq_one_comm.mpr (ESU.mirrorRot_transpose_mul _), Matrix.mul_one]
    rfl

@[expose] public def jump (ψ : V 4 → V 4) (p : ESU) : (ℝ × V 4) × Mat 4 4 :=
  (incl (castDiffeo ψ p) - incl p, frameJac (castDiffeo ψ) p - 1)

lemma formula (s : Sense) {p : ESU} (hz : 0 ≤ ESU.z (flip s p)) :
    jump ψ p = patch (encode s) s (input (ψ-id)) p := by
  let x := coord s p
  have hx : x ∈ tube := stereo_mem hz
  have he : castDiffeo ψ (fromCoord s x) = fromCoord s (ψ x) := by
    cases s
    · exact cast_unstereo hx
    · exact (hp.toSideMap.cast_mirror _).trans (congrArg _ (cast_unstereo hx))
  simp only [patch, encode, input, Pi.sub_apply, id_eq]
  rw [add_sub_cancel]
  have e : fromCoord s x = p := from_coord (source hz)
  conv_lhs => rw [← e]
  rw [jump, he, jac_eq hp s hx]

lemma cm_jump {n : ℕ} (hn : n ≤ 2) : Cm ESU n (jump ψ) := by
  have h₁ := (cm_frameJac (k := 2) hp.cd).sub (cm_const (y := 1))
  have h₂ := ((ESU.cm_incl.comp hp.cd).sub ESU.cm_incl).of_le (by decide : (2:ℕ∞ω) ≤ 3)
  exact (h₂.prodMk h₁).of_le (by exact_mod_cast hn)

omit hp in
lemma jump_id : jump id = 0 := by
  funext p
  rw [jump, cast_id, frameJac_eq (ESU.reg.id _), jac_id, mul_one, id_eq,
    ESU.coframe_mul_frame, sub_self, sub_self]
  rfl

end Panel

namespace Panel

open Ray DiskChart

variable {n : ℕ} {d : V 4 → V 4}

lemma input_shift (r : ℝ) :
    input (fun z => d (z+tx r 0)) = fun z => input d (z+tx r 0) := by
  funext z
  rw [input, input, jacmat_eq, fderiv_comp_add_right]; rfl

lemma input_jet {z : V 4} {R : ℝ} (hd : JetOK (n+1) d z R) :
    JetOK n (input d) z R := by
  have h := (hd.order (Nat.le_succ _)).pair (jac_jet hd)
  rw [max_self] at h
  exact h

lemma input_sub {d' : V 4 → V 4} (hd : ContDiff ℝ ∞ d) (hd' : ContDiff ℝ ∞ d') :
    input d - input d' = input (d-d') := by
  funext z
  rw [Pi.sub_apply, input, input, input, jac_sub (hd.differentiable (by decide) z)
    (hd'.differentiable (by decide) z)]
  rfl

variable [GaugeTheory] {ψ φ : V 4 → V 4}

@[expose] public def diffJump (ψ φ : V 4 → V 4) (r : ℝ) : ESU → (ℝ × V 4) × Mat 4 4 :=
  (jump ψ ∘ ESU.shift r) - jump φ

@[expose] public def disp (ψ : V 4 → V 4) (r : ℝ) (z : V 4) := (ψ-id : V 4 → V 4) (z+tx r 0)

omit [GaugeTheory] in
lemma smooth_disp (hp : EvenMap ψ) (r : ℝ) : ContDiff ℝ ∞ (disp ψ r) :=
  (hp.smooth.sub contDiff_id).comp (contDiff_id.add contDiff_const)

lemma diff_formula (hp : EvenMap ψ) (hq : EvenMap φ) (s : Sense) (r : ℝ) {p : ESU}
    (hz : 0 ≤ ESU.z (flip s p)) :
    diffJump ψ φ r p =
      patch (encode s) s (input (disp ψ r)) p -
      patch (encode s) s (input (φ-id)) p := by
  have hr : 0 ≤ ESU.z (flip s (ESU.shift r p)) := by cases s <;> exact hz
  rw [diffJump, Pi.sub_apply, Function.comp_apply, formula hp _ hr, formula hq _ hz,
    patch_shift (smooth s), ← input_shift]
  rfl

/-- A comparison estimate between gauges. As a special case (`ψ = φ`)
this is useful for estimating failures of periodicity. -/
public lemma jump_lip (hn : n ≤ 2) (R : ℝ) :
    ∃ C, 0 < C ∧ ∀ {ψ φ}, EvenMap ψ → EvenMap φ →
    ∀ (r : ℝ) {x : ℝ × V 4}, rad x.2 ∈ Icc (1/2) 2 →
    let z := foldDisk (project x)
    jnorm (n+1) (ψ-id) (z+tx r 0) ≤ R → jnorm (n+1) (φ-id) z ≤ R →
    JetOK n (Ray.lift (diffJump ψ φ r)) x
      (C * jnorm (n+1) (disp ψ r - (φ-id)) z) := by
  choose B hB hb using fun s => patch_lip (smooth s) n s R
  refine ⟨max (B .pos) (B .neg), lt_of_lt_of_le (hB _) (le_max_left ..), ?_⟩
  intro ψ φ hp hq r x hx
  obtain ⟨s, hs⟩ := some_side (project x)
  rw [← coord_eq_fold hs]
  intro z hj hj'
  have hd : JetOK (n+1) (disp ψ r) z R :=
    (show JetOK (n+1) (ψ-id) (z+tx r 0) R from
      ⟨((hp.smooth.sub contDiff_id).of_le (order_le _)).contDiffAt, hj⟩).shift
  have hd' : JetOK (n+1) (φ-id) z R :=
    ⟨((hq.smooth.sub contDiff_id).of_le (order_le _)).contDiffAt, hj'⟩
  have h₁ := hb s (here hx hs) (input_jet hd) (input_jet hd')
  have hc : Cm ESU n (diffJump ψ φ r) :=
    ((cm_jump hp hn).comp (ESU.cd_shift r)).sub (cm_jump hq hn)
  refine (h₁.on (uniqueDiff_faceSide s) ((face_mem (ann_ne hx)).mpr hs)
    (cd_lift (hc _) (ann_ne hx))
    (fun y hy => diff_formula hp hq s r ((face_mem hy.2).mp hy))).mono ?_
  rw [input_sub (d' := φ-id) (smooth_disp hp r) (hq.smooth.sub contDiff_id)]
  have hle : B s ≤ max (B .pos) (B .neg) := by
    cases s
    · exact le_max_left ..
    · exact le_max_right ..
  exact mul_le_mul hle (input_jet (JetOK.self (hd.sub hd').cd)).le (jnorm_nonneg ..)
    ((hB s).le.trans hle)

/-- Smallness estimate for a doubled gauge in terms of disk smallness,
pointwise at the fold mate. -/
public lemma jump_bound (hn : n ≤ 2) :
    ∃ C, 0 < C ∧ ∀ {ψ}, EvenMap ψ →
    ∀ {x : ℝ × V 4}, rad x.2 ∈ Icc (1/2) 2 → ∀ {ε : ℝ}, ε ≤ 1 →
      jnorm (n+1) (ψ-id) (foldDisk (project x)) ≤ ε →
      JetOK n (Ray.lift (jump ψ)) x (C * ε) := by
  have h₁ : ESU.shift 0 = id := funext fun _ => Prod.ext (add_zero _) rfl
  have h₂ : tx 0 0 = (0 : V 4) := by ext i; fin_cases i <;> rfl
  obtain ⟨C,hC,h⟩ := jump_lip hn 1
  refine ⟨C,hC,?_⟩
  intro ψ hp x hx ε hε hb
  have hj := h hp EvenMap.id_map 0 hx
  dsimp only at hj
  have h₃ : disp ψ 0 = ψ-id := by funext; rw [disp,h₂,add_zero]
  rw [h₂, add_zero, sub_self, jnorm_zero_fun, h₃, sub_zero, diffJump, h₁,
    Function.comp_id, jump_id, sub_zero] at hj
  exact (hj (hb.trans hε) zero_le_one).mono (mul_le_mul_of_nonneg_left hb hC.le)

end Panel

namespace Ray

lemma near_rate : ∃ δ : ℝ, 0 < δ ∧ ∀ {G A : Mat 4 4},
    ‖G - ESU.eta‖ < δ → ‖A - 1‖ < δ → ∀ {ξ : V 3}, ξ ≠ 0 →
    |rate G A .pos ξ - 1| ≤ 0.01 := by
  let b : Mat 4 4 × Mat 4 4 := (ESU.eta,1)
  have h : ∀ᶠ z in 𝓝 b, ∀ ξ ∈ {ξ | rad ξ = 1}, |rate z.1 z.2 .pos ξ - 1| ≤ 0.01 := by
    apply (isCompact_rad_eq _).eventually_all
    intro ξ (hξ : rad ξ = 1)
    rw [← nhds_prod_eq]
    have hn : ξ ≠ 0 := rad_pos_iff.mp (by rw [hξ]; exact zero_lt_one)
    have hc : ContDiffAt ℝ 1 (fun z : (Mat 4 4 × Mat 4 4) × V 3 =>
        rate z.1.1 z.1.2 .pos z.2) (b,ξ) :=
      Extended.cd_rate .pos contDiffAt_fst.fst contDiffAt_fst.snd contDiffAt_snd eta_reg.base hn
    have hl : |rate b.1 b.2 .pos ξ - 1| < 0.01 := by
      dsimp only [b]
      rw [rate, one_mulVec, eta_reg.base.time_rootRay .pos hn]
      norm_num
    exact (hc.continuousAt.sub continuousAt_const).abs.eventually (ge_mem_nhds hl)
  obtain ⟨δ,hδ,h⟩ := _root_.Metric.eventually_nhds_iff.mp h
  refine ⟨δ,hδ,?_⟩
  intro G A hg ha ξ hn
  have hz : dist (G,A) b < δ := by rw [dist_eq_norm]; exact max_lt hg ha
  have he := h hz (dir ξ) (rad_dir hn)
  rw [rate, dir, rootRay_smul _ _ (inv_pos.mpr (rad_pos_iff.mpr hn))] at he
  exact he

public lemma ann_incl (x : ESU) : rad (incl x).2 ∈ Icc (1/2) 2 := by
  rw [show rad (incl x).2 = 1 from rad_eq_one.mpr x.2.2]
  constructor <;> norm_num

end Ray

open Ray

public theorem makeGaugeBridge [FlowTheory] [GaugeTheory] : GaugeBridge where
  infinitesimal := Surface.infinitesimal
  rate_bound := by
    obtain ⟨δ,hδ,h⟩ := near_rate
    obtain ⟨C,hC,hb⟩ := Panel.jump_bound (Nat.zero_le 2)
    obtain ⟨r,hr,h₀⟩ := exists_between (show 0 < min 1 (min δ (δ/C)) by positivity)
    obtain ⟨h1,hd,hc⟩ := (show r < 1 ∧ r < δ ∧ r < δ/C by simpa only [lt_min_iff] using h₀)
    refine ⟨r,hr,?_⟩
    intro ψ hp hj g hg t p hn
    apply h _ _ hn
    · exact ((Thin.of_small hg.good.regular hg.small).norm _).trans_lt hd
    · have hj' := (hb hp (ann_incl (t,p.1)) h1.le (hj _ (foldDisk_mem _))).norm
      rw [lift_incl] at hj'
      exact ((norm_snd_le _).trans hj').trans_lt ((lt_div_iff₀' hC).mp hc)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.WGeo.makeGaugeBridge

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo
