module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.Map.Normal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSpaceIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsMetricBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNearJet
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Centering via the exponential map

Proof of the normal-coordinate contract. Apart from local geometry
identities, the strategy is:

* Qualitative smooth convergence for the exponential map (in a
  perturbation of the empty geometry), including when metrics depend
  on one extra parameter. Via stability of the coordinate ODE for
  the spray.
* Quantitative estimates follow from this! Compare two metrics by
  suspending them in a nearly constant family, at a suitably chosen
  parameter spacing. See `diff`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.Map.Normals

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
section
open SmoothBranching.Extensions

open Canvas Ultra _root_.Set _root_.Filter _root_.Matrix
open scoped _root_.ContDiff Real _root_.Matrix Matrix.Norms.Elementwise Topology
open scoped FastInstances FastInstances.Elementwise

local notation "η" => eta 4
local notation "J" => (-eta 4)
local notation "X" => V 4
local notation "MatX" => Mat 4 4

/-! ## Some identities used in centering -/

section

/-! ### A smooth orthonormal frame

Given a symmetric matrix `g` near Minkowski, solve
`y + pull η y = (g-η)/4` by the inverse function theorem.
Then `y` is symmetric, so `1 + 2 η y` is the desired coframe.
Local uniqueness (for all nearby matrices) gives parity.
-/

namespace Root

def H (y : MatX) := y + pull η y

lemma smooth : ContDiffAt ℝ ω H 0 :=
  contDiffAt_id.add ((contDiffAt_id.matrix_transpose.matrix_mul
    contDiffAt_const).matrix_mul contDiffAt_id)

lemma zero : H 0 = 0 := by rw [H, pull, mul_zero, add_zero]

lemma deriv : HasFDerivAt H (ContinuousLinearEquiv.refl ℝ MatX : MatX →L[ℝ] MatX) 0 := by
  apply (smooth.differentiableAt (by decide)).hasFDerivAt.congr_fderiv
  have a : DifferentiableAt ℝ (fun y : MatX => yᵀ * η) 0 :=
    (contDiffAt_id.matrix_transpose.matrix_mul contDiffAt_const).differentiableAt
      (show (1 : ℕ∞ω) ≠ 0 by decide)
  apply ContinuousLinearMap.ext
  intro v
  unfold H pull
  have b : DifferentiableAt ℝ (fun y : MatX => y) 0 := differentiableAt_fun_id
  rw [fderiv_fun_add b (a.matrix_mul b), _root_.add_apply,
    isBoundedBilinearMap_matrix_mul.fderiv_comp_apply a b, mul_zero, transpose_zero,
    zero_mul, zero_mul, add_zero, add_zero, fderiv_fun_id]
  rfl

def phi := smooth.toOpenPartialHomeomorph H deriv (by decide)

def z (g : MatX) := (4⁻¹ : ℝ) • (g - η)
def y (g : MatX) := phi.symm (z g)
def co (g : MatX) := 1 + (2 : ℝ) • (η * y g)

lemma cz : ContDiffAt ℝ ω z η :=
  contDiffAt_const.fun_smul (contDiffAt_id.sub contDiffAt_const)

lemma ze : z η = phi 0 := by
  rw [z, sub_self, smul_zero]
  exact zero.symm

lemma mem : 0 ∈ phi.source := smooth.mem_toOpenPartialHomeomorph_source deriv _

lemma ye : y η = 0 := by rw [y, ze, phi.left_inv mem]

lemma ce : co η = 1 := by rw [co, ye, mul_zero, smul_zero, add_zero]

lemma cy : ContDiffAt ℝ ω y η :=
  ContDiffAt.comp η (by rw [ze]; exact smooth.to_localInverse deriv (by decide)) cz

lemma cc : ContDiffAt ℝ ω co η :=
  contDiffAt_const.add (contDiffAt_const.fun_smul (contDiffAt_const.matrix_mul cy))

lemma det : (co η).det ≠ 0 := by rw [ce, det_one]; exact one_ne_zero

lemma eqn : ∀ᶠ g in 𝓝 η, H (y g) = z g := by
  filter_upwards [cz.continuousAt.eventually (phi.open_target.eventually_mem
    (show z η ∈ phi.target from ze ▸ phi.map_source mem))] with g hg
  exact phi.right_inv hg

lemma drop (w : MatX) : η * (η * w) = w := by
  rw [← mul_assoc, eta_mul_eta, one_mul]

lemma ortho {g : MatX} (hg : g.IsSymm) (he : H (y g) = z g) :
    pull η (co g) = g := by
  have ys : (y g).IsSymm := by
    have h : (pull η (y g)).IsSymm := by
      rw [Matrix.IsSymm, pull, transpose_mul, transpose_mul, transpose_transpose,
        (isSymm_eta 4).eq, mul_assoc]
    rw [H, ← eq_sub_iff_add_eq] at he
    rw [he]
    exact ((hg.sub (isSymm_eta 4)).smul _).sub h
  calc
    _ = η + (4 : ℝ) • H (y g) := by
      simp only [co, H, pull, transpose_add, transpose_one, transpose_smul, transpose_mul,
        ys.eq, (isSymm_eta 4).eq, add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul,
        Matrix.mul_smul, mul_assoc, drop, eta_mul_eta]
      module
    _ = g := by rw [he, z, smul_smul, mul_inv_cancel₀ (by norm_num), one_smul]; abel

lemma parity : ∀ᶠ g in 𝓝 η, co (η * g * η) = η * co g * η := by
  have c : ContDiffAt ℝ ω (fun g => η * y g * η) η :=
    (contDiffAt_const.matrix_mul cy).matrix_mul contDiffAt_const
  have m : η * y η * η ∈ phi.source := by rw [ye, mul_zero, zero_mul]; exact mem
  filter_upwards [eqn, c.continuousAt.eventually (phi.open_source.eventually_mem m)] with g he hm
  have e : H (η * y g * η) = z (η * g * η) := calc
    _ = η * H (y g) * η := by
      simp only [H, pull, transpose_mul, (isSymm_eta 4).eq,
        mul_assoc, drop, mul_add, add_mul]
    _ = _ := by rw [he, z, z, Matrix.mul_smul, Matrix.smul_mul,
      mul_sub, sub_mul, eta_mul_eta, one_mul]
  have h : y (η * g * η) = η * y g * η := by
    rw [y, ← e]
    exact phi.left_inv hm
  rw [co, h, co, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, eta_mul_eta,
    mul_assoc (η) (η * y g)]

end Root

open Root in
lemma Fspec : FrameSpec frame := by
  refine frame_spec ⟨fun g => (co g)⁻¹, ?_, ?_, ?_, ?_⟩
  · rw [ce, inv_one]
  · filter_upwards [(cc.matrix_inv Root.det).eventually (by decide)] with g cg
    exact cg.of_le le_top
  · filter_upwards [eqn, cc.matrix_det.continuousAt.eventually_ne Root.det] with g he hd hs
    nth_rw 1 [← ortho hs he]
    rw [← pull_mul, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd), pull_one]
  · filter_upwards [parity] with g hg
    simp only [pull, transpose_neg, (isSymm_eta 4).eq, neg_mul, mul_neg, neg_neg,
      hg, Matrix.mul_inv_rev, inv_eta]
    rw [mul_assoc]

/-! ### Two consequences of the Gauss identity -/

variable {g : X → MatX} {p : X}

lemma dg (hd : DifferentiableAt ℝ g p)
    (he : ∀ᶠ q in 𝓝 p, g q *ᵥ q = η *ᵥ q) (u : X) :
    fderiv ℝ g p u *ᵥ p = (η - g p) *ᵥ u := by
  have he' : (fun q => g q *ᵥ q) =ᶠ[𝓝 p] (fun q => η *ᵥ q) := he
  have e := DFunLike.congr_fun (he'.fderiv_eq (𝕜 := ℝ)) u
  rw [isBoundedBilinearMap_matrix_mulVec.fderiv_comp_apply hd differentiableAt_fun_id,
    isBoundedBilinearMap_matrix_mulVec.fderiv_comp_apply (differentiableAt_const η)
      differentiableAt_fun_id, fderiv_fun_id, fderiv_fun_const] at e
  simpa [sub_mulVec, eq_sub_iff_add_eq] using! e

lemma radial (hd : DifferentiableAt ℝ g p)
    (hs : ∀ᶠ q in 𝓝 p, (g q).IsSymm)
    (he : ∀ᶠ q in 𝓝 p, g q *ᵥ q = η *ᵥ q) :
    Coord.christApply g p p p = 0 := by
  let a := η - g p
  let d j := pd j g p
  -- Each differentiated metric term vanishes on radial contraction.
  have e (j l) : ∑ k, d j l k * p k = a l j := by
    change (_ *ᵥ p) l = _
    rw [show d j *ᵥ p = a *ᵥ Pi.single j 1 from dg hd he _, mulVec_single_one]; rfl
  have z (l) : ∑ j, a l j * p j = 0 := by
    change (a *ᵥ p) l = 0
    unfold a
    rw [sub_mulVec, he.self_of_nhds, sub_self]; rfl
  have h (l) : ∑ j, ∑ k,
      (d j k l + d k j l - d l j k) * (p k * p j) = 0 := by
    have e1 : ∑ j, ∑ k, d j k l * (p k * p j) = 0 := by
      rw [← z l]
      apply Finset.sum_congr rfl
      intro j _
      rw [← e, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      have s : (d j).IsSymm := pd_symm hs j
      rw [s.apply l k, mul_assoc]
    have e2 : ∑ j, ∑ k, d k j l * (p k * p j) = 0 := by
      rw [Finset.sum_comm]
      simpa only [mul_comm] using e1
    have s : a.IsSymm := (isSymm_eta 4).sub hs.self_of_nhds
    have e3 : ∑ j, ∑ k, d l j k * (p k * p j) = 0 := by
      rw [← z l]
      apply Finset.sum_congr rfl
      intro j _
      simp only [← mul_assoc, ← Finset.sum_mul, e]
      rw [s.apply l j]
    simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      e1, e2, e3, add_zero, sub_zero]
  funext i
  unfold Coord.christApply Coord.christ
  simp only [Finset.mul_sum, Finset.sum_mul]
  conv_lhs => arg 2; ext; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro l _
  calc
    _ = 2⁻¹ * (g p)⁻¹ i l * ∑ j, ∑ k,
          (d j k l + d k j l - d l j k) * (p k * p j) := by
      simp only [Finset.mul_sum, d, mul_assoc, mul_comm, mul_left_comm]
    _ = 0 := by rw [h, mul_zero]

lemma center (hd : DifferentiableAt ℝ g 0)
    (hs : ∀ᶠ q in 𝓝 0, (g q).IsSymm)
    (he : ∀ᶠ q in 𝓝 0, g q *ᵥ q = η *ᵥ q) :
    g 0 = η ∧ fderiv ℝ g 0 = 0 := by
  have e : g 0 = η := by
    apply Matrix.ext_of_mulVec_single
    intro i
    have h := dg hd he (Pi.single i 1)
    rw [mulVec_zero, sub_mulVec] at h
    exact (sub_eq_zero.mp h.symm).symm
  refine ⟨e, ?_⟩
  let D := fderiv ℝ g 0
  have h (u : X) : D u *ᵥ u = 0 := by
    have a : HasDerivAt (fun t : ℝ => t • u) u 0 := by
      simpa only [one_smul] using! (hasDerivAt_id' (0:ℝ)).smul_const u
    have et : (fun t : ℝ => g (t • u) *ᵥ u) =ᶠ[𝓝 0] (fun _ => η *ᵥ u) := by
      filter_upwards [a.continuousAt.eventually (by dsimp only; rw [zero_smul]; exact he)] with t ht
      by_cases ht' : t = 0
      · rw [ht', zero_smul, e]
      · rw [mulVec_smul, mulVec_smul] at ht
        exact smul_right_injective _ ht' ht
    have b : HasDerivAt (fun t : ℝ => g (t • u)) (D u) 0 :=
      HasFDerivAt.comp_hasDerivAt (l := g) 0 (by rw [zero_smul]; exact hd.hasFDerivAt) a
    let L : MatX →L[ℝ] X :=
      isBoundedBilinearMap_matrix_mulVec.toContinuousLinearMap.flip u
    have c : HasDerivAt (fun t : ℝ => g (t • u) *ᵥ u) (D u *ᵥ u) 0 :=
      L.hasFDerivAt.comp_hasDerivAt 0 b
    exact c.unique ((hasDerivAt_const ..).congr_of_eventuallyEq et)
  apply ContinuousLinearMap.ext
  intro u
  refine bil_ext_self (fderiv_symm hs u) Matrix.isSymm_zero fun v => ?_
  have k (w) : bil (D w) v w = 0 := by rw [bil, h, dotProduct_zero]
  have z : bil (D v) v u = 0 := by
    rw [bil_comm (fderiv_symm hs v), bil, h, dotProduct_zero]
  have l := k (u + v)
  rw [map_add, add_bil, bil_add_right, bil_add_right, k, k, z, zero_add, add_zero, add_zero] at l
  exact l.trans (zero_bil v v).symm

end

/-! ## Exact centering properties -/

section

/-! ### Boxes -/

def U (R : ℝ) : Set X := {p | rad (sp p) < R ∧ |p 0| < R}

variable {R r : ℝ} {p : X}

lemma openU : IsOpen (U R) :=
  (isOpen_lt (continuous_rad.comp continuous_sp) continuous_const).inter
    (isOpen_lt (continuous_apply _).abs continuous_const)

lemma inBox : U R ⊆ box R := fun _ h => ⟨h.1.le, h.2.le⟩

lemma fromBox (hr : r < R) : box r ⊆ U R :=
  fun _ h => ⟨h.1.trans_lt hr, h.2.trans_lt hr⟩

lemma zeroU (h : 0 < R) : (0 : X) ∈ U R :=
  ⟨by change rad 0 < _; rwa [rad_zero], by simpa using h⟩

lemma smulU (hp : p ∈ U R) {t : ℝ} (ht : t ∈ uIcc 0 1) : t • p ∈ U R := by
  rw [uIcc_of_le zero_le_one] at ht
  constructor
  · rw [sp_smul, rad_smul, abs_of_nonneg ht.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (rad_nonneg _) ht.2) hp.1
  · rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ht.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) ht.2) hp.2

lemma Jtime (v : X) : (J *ᵥ v) 0 = v 0 := by
  simp [neg_mulVec, eta_mulVec_apply]

lemma Jspace (v : X) : sp (J *ᵥ v) = -sp v := by
  funext i
  simp [sp, neg_mulVec, eta_mulVec_apply]

lemma Jbox (hp : p ∈ box R) : J *ᵥ p ∈ box R :=
  ⟨by rw [Jspace, rad_neg]; exact hp.1, by rw [Jtime]; exact hp.2⟩

lemma compactBox : IsCompact (box R) := by
  refine (isCompact_closedBall (0 : X) R).of_isClosed_subset ?_ ?_
  · exact (isClosed_le (continuous_rad.comp continuous_sp) continuous_const).inter
      (isClosed_le (continuous_apply _).abs continuous_const)
  · intro p hp
    rw [Metric.mem_closedBall, dist_zero_right, ← tx_sp p, norm_tx, Real.norm_eq_abs]
    exact max_le hp.2 ((norm_le_rad _).trans hp.1)

/-! ### The slice exponential

We show `normal` is the exponential wherever the latter lives
in a regular open box. Compute its derivative from the manifold
jacobian. This gives the Gauss identity.
-/

def vert (g : X → MatX) (p : X) : Tangent (flat 4) :=
  ⟨(0 : X), frame (g 0) *ᵥ p⟩

def vertical (g : X → MatX) : X →L[ℝ] V (4 + 4) :=
  (vprod 4 4).toContinuousLinearMap.comp
    ((0 : X →L[ℝ] X).prod (matCL 4 4 (frame (g 0))))

/-- Exponential living relative to the open box. -/
def Live (R : ℝ) (g : X → MatX) (p : X) : Prop :=
  (Lor.ofSlice g).Lives (U R) (vert g p) 1

lemma vertical_apply (g : X → MatX) (u : X) :
    vertical g u = vprod 4 4 (0, frame (g 0) *ᵥ u) := rfl

variable {g : X → MatX}

lemma vchart (g : X → MatX) (u : X) :
    Tangent.chart (flat 4) (0 : X) (vert g u) = vertical g u := by
  change vprod 4 4 ((0 : X), jac (flat 4) (flat 4) id (0 : X) *ᵥ (frame (g 0) *ᵥ u)) = _
  rw [vertical_apply, jac_flat_mulVec, fderiv_id]
  rfl

lemma vsymm (g : X → MatX) (u : X) :
    (Tangent.chart (flat 4) (0 : X)).symm (vertical g u) = vert g u := by
  rw [← vchart]
  exact (Tangent.chart ..).left_inv (Tangent.mem_chart _)

lemma continuous_vert : Continuous (vert g) := by
  rw [continuous_iff_continuousAt]
  intro p
  have h := Tangent.mem_chart (vert g p)
  have hc : ContinuousAt (Tangent.chart (flat 4) (0 : X)).symm (vertical g p) := by
    rw [← vchart]
    exact (Tangent.chart ..).continuousAt_symm ((Tangent.chart ..).map_source h)
  exact (hc.comp (vertical g).continuous.continuousAt).congr (.of_forall (vsymm g))

structure Slice (R : ℝ) (g : X → MatX) : Prop where
  pos : 0 < R
  smooth : ∀ x ∈ U R, ContDiffAt ℝ ∞ g x
  sliced : ∀ x ∈ U R, Sliced (g x)
  ortho : pull (g 0) (frame (g 0)) = η
  parity : frame (pull (g 0) J) = J * frame (g 0) * J

namespace Slice

variable (s : Slice R g)
include s

lemma regular : (Lor.ofSlice g).Regular ∞ (U R) := by
  have c : ContDiffOn ℝ ∞ g (U R) :=
    fun x hx => (s.smooth x hx).contDiffWithinAt
  exact Lor.regular_flat.mpr
    ⟨Lor.goodOn_flat.mpr ⟨fun x hx => (s.sliced x hx).good,
      c.continuousOn.cone_ofSlice s.sliced⟩,
      openU, c⟩

lemma reg : (Lor.ofSlice g).Regular 2 (U R) := s.regular.of_le (by decide)

lemma sprayCd (t : ℝ) {x : X} (hx : x ∈ U R) (v : X) :
    ContDiffAt ℝ 1 (spray g) (t, x, v) := by
  have h : TendsCAt ∞ (⊤ : Filter Unit) (fun _ => g) g x := (s.smooth x hx).tendsCAt
  have hc := (h.christApply (k := 1) (by decide) (s.sliced x hx).det_ne v v).contDiffAt
  let f : ℝ × X × X → X × X × X := fun z => (z.2.1, z.2.2, z.2.2)
  have hf : ContDiffAt ℝ 1 f (t, x, v) :=
    contDiffAt_id.snd.fst.prodMk (contDiffAt_id.snd.snd.prodMk contDiffAt_id.snd.snd)
  exact contDiffAt_id.snd.snd.prodMk (ContDiffAt.comp (t, x, v) (f := f) hc hf).neg

variable [Lor.GeoAPI]

/-- The manifold exponential gives a solution for the coordinate spray. -/
lemma normal_exp (h : Live R g p) :
    normal g p = (Lor.ofSlice g).exp (U R) (vert g p) := by
  obtain ⟨γ, hγ, hm, h0, h1⟩ := h.exists_geo
  let f (t) : X × X := ((γ t).base, (γ t).vec)
  have sol : (odeC (spray g)).Sol f (uIcc 0 1) := by
    intro t ht
    obtain ⟨hx, hv⟩ := (Lor.geoOn_flat_iff _).mp hγ t ht
    exact ⟨s.sprayCd t (hm ht) _, hx.prodMk hv⟩
  have e := (odeC_good _).eq_of_sol isPreconnected_uIcc sol left_mem_uIcc right_mem_uIcc
  dsimp only [f] at e
  rw [h0, h1] at e
  rw [normal_apply]
  exact congrArg Prod.fst e

lemma jac_rule (h : Live R g p) :
    ContDiffAt ℝ ∞ (normal g) p ∧ ∀ u,
      jacmat (normal g) p *ᵥ u =
      jac ((flat 4).TM s.reg.reg₂) (flat 4) ((Lor.ofSlice g).exp (U R))
        (vert g p) *ᵥ (vertical g u) := by
  let M := (flat 4).TM s.reg.reg₂
  let q := vert g p
  let e := (Lor.ofSlice g).exp (U R)
  let F := inCharts M (flat 4) e q (e q)
  have v : M.chart q q = vertical g p := vchart g p
  have cf : ContDiffAt ℝ ∞ F (vertical g p) := by
    rw [← v]
    exact (h.cdAt_exp_infty s.regular).2 q (e q) (M.mem q) trivial
  have ee : normal g =ᶠ[𝓝 p] F ∘ vertical g := by
    filter_upwards [continuous_vert.continuousAt.eventually (h.eventually_phase s.reg)] with u hu
    change normal g u = e ((Tangent.chart (flat 4) (0 : X)).symm (vertical g u))
    rw [vsymm]
    exact s.normal_exp hu
  refine ⟨(cf.comp p (vertical g).contDiff.contDiffAt).congr_of_eventuallyEq ee, fun u => ?_⟩
  have d := ((cf.differentiableAt (by decide)).hasFDerivAt.comp p
    (vertical g).hasFDerivAt).congr_of_eventuallyEq ee
  rw [jacmat_mulVec, d.fderiv, jac, matCL_symm_mulVec, v]
  rfl

/-- Scaling the initial vector gives motion along the geodesic. -/
lemma radial_deriv (h : Live R g p) :
    jacmat (normal g) p *ᵥ p = ((Lor.ofSlice g).flow (U R) (vert g p) 1).vec := by
  let q := vert g p
  have e : (Lor.ofSlice g).pos (U R) q =ᶠ[𝓝 1] (fun t : ℝ => normal g (t • p)) := by
    filter_upwards [h.eventually_time s.reg] with t ht
    have v : vert g (t • p) = t • vert g p :=
      Tangent.ext rfl (mulVec_smul (frame (g 0)) t p)
    rw [s.normal_exp (p := t • p) (by unfold Live; rw [v]; exact ht.smul_one), v]
    exact (ht.exp_smul s.reg).symm
  have d : HasDerivAt (fun t : ℝ => normal g (t • p)) (jacmat (normal g) p *ᵥ p) 1 := by
    have b : HasDerivAt (fun t : ℝ => t • p) p 1 := by
      simpa using! (hasDerivAt_id' (1:ℝ)).smul_const p
    rw [jacmat_mulVec]
    exact HasFDerivAt.comp_hasDerivAt (l := normal g) 1
      (by rw [one_smul]; exact ((s.jac_rule h).1.differentiableAt
        (by decide)).hasFDerivAt) b
  have v := (Lor.geoOn_flat_iff _).mp (s.reg.geoOn_flow q) 1 h
  exact (d.congr_of_eventuallyEq e).unique (v.1.hasDerivAt (h.eventually_time s.reg))

lemma gauss [GaussAPI] (h : Live R g p) :
    Coord.pullback (normal g) g p *ᵥ p = η *ᵥ p := by
  suffices e : ∀ u, bil (Coord.pullback (normal g) g p) u p = bil η u p by
    funext i
    simpa only [bil_single_left] using! e (Pi.single i 1)
  intro u
  rw [Coord.pullback, bil_pull, s.radial_deriv h, s.normal_exp h, Lor.exp,
    bil_comm (s.sliced _ h.pos_mem).isSymm, (s.jac_rule h).2 u, bil_comm (isSymm_eta 4),
    ← s.ortho, bil_pull]
  have a := s.reg.gauss h (vertical g u)
  rw [Mfd.connect, vertical_apply, ContinuousLinearEquiv.symm_apply_apply] at a
  have zero : (flat 4).pchrist (Lor.ofSlice g).mat (vert g p).base 0 (vert g p).vec = 0 := by
    funext i
    simp [Mfd.pchrist, Coord.christApply]
  dsimp only at a
  rw [zero, add_zero, zero_add] at a
  exact a

lemma even (hg : ∀ p ∈ box R, pull (g (J *ᵥ p)) J = g p)
    (h : Live R g p) (h' : Live R g (J *ᵥ p)) :
    normal g (J *ᵥ p) = J *ᵥ normal g p := by
  let f := matCL 4 4 J
  have jf (x : X) : jac (flat 4) (flat 4) f x = J := by
    rw [jac_flat, f.hasFDerivAt.fderiv]
    exact ContinuousLinearEquiv.symm_apply_apply ..
  have jj : J * J = 1 := by rw [neg_mul_neg, eta_mul_eta]
  have hi : (Lor.ofSlice g).LocalIso (Lor.ofSlice g) 1 (U R) (U R) f := by
    refine ⟨openU, ?_, ?_, ?_, ?_⟩
    · intro x hx
      show J *ᵥ x ∈ U R
      exact ⟨by rw [Jspace, rad_neg]; exact hx.1, by rw [Jtime]; exact hx.2⟩
    · intro x _
      exact ⟨f.continuous.continuousAt.continuousWithinAt,
        fun _ _ _ _ => f.contDiff.contDiffWithinAt⟩
    · intro x hx
      rw [jf]
      change (Cone.ofSlice (g (J *ᵥ x))).pull J = Cone.ofSlice (g x)
      rw [← Cone.ofSlice_pull _ (by intro v; rw [Jtime]), hg x (inBox hx)]
    · intro x _
      rw [jf]
      have m := congrArg Matrix.det jj
      rw [det_mul, det_one] at m
      exact left_ne_zero_of_mul_eq_one m
  have v : vert g (J *ᵥ p) = tangentMap (flat 4) (flat 4) f (vert g p) := by
    rw [tangentMap, jf]
    refine Tangent.ext (map_zero f).symm ?_
    have q := hg 0 (inBox (zeroU s.pos))
    rw [mulVec_zero] at q
    have e := s.parity
    rw [q] at e
    change frame (g 0) *ᵥ (J *ᵥ p) = J *ᵥ (frame (g 0) *ᵥ p)
    rw [mulVec_mulVec, mulVec_mulVec]
    nth_rw 1 [e]
    rw [Matrix.mul_assoc (J * _), jj, mul_one]
  rw [s.normal_exp h', s.normal_exp h, v]
  exact (hi.map_exp s.reg s.reg h).symm

omit [Lor.GeoAPI] in
lemma change_metric {g' : X → MatX} (he : EqOn g' g (U R)) : Slice R g' := by
  have e := he (zeroU s.pos)
  exact ⟨s.pos, fun x hx => (s.smooth x hx).congr_of_eventuallyEq
    ((openU.eventually_mem hx).mono fun _ hy => he hy),
    fun x hx => (he hx) ▸ s.sliced x hx, by rw [e]; exact s.ortho, by rw [e]; exact s.parity⟩

lemma congr {g' : X → MatX} (he : EqOn g' g (U R)) (h : Live R g p) :
    normal g' p = normal g p := by
  have v : vert g' p = vert g p := by unfold vert; rw [he (zeroU s.pos)]
  have e : EqOn (Lor.ofSlice g').mat (Lor.ofSlice g).mat (U R) := he
  have l : Live R g' p := by
    unfold Live
    rw [v]
    exact (Lor.lives_congr openU e).mpr h
  rw [(s.change_metric he).normal_exp l, v, s.normal_exp h]
  unfold Lor.exp Lor.pos
  rw [Lor.flow_congr openU e]

lemma spec [GaussAPI] (hl : ∀ x ∈ box r, Live R g x) : NormalSpec R r g := by
  have v : vert g 0 = ⟨(0 : X), 0⟩ := by rw [vert, mulVec_zero]
  have l : Live R g 0 := by
    unfold Live
    rw [v]
    exact Lor.lives_zero_vec _ (zeroU s.pos) _
  have cen : normal g 0 = 0 := by
    rw [s.normal_exp l, v]
    exact s.reg.exp_zero (zeroU s.pos)
  have j : jacmat (normal g) 0 = frame (g 0) := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [(s.jac_rule l).2, v, vertical_apply, s.reg.jac_exp_zero (zeroU s.pos), zero_add]
  exact {
    smooth := fun x hx => (s.jac_rule (hl x hx)).1
    maps := fun x hx => by
      rw [s.normal_exp (hl x hx)]
      exact interior_maximal inBox openU (hl x hx).pos_mem
    center := cen
    jac_center := j
    ortho := by rw [Coord.pullback, j, cen]; exact s.ortho
    gauss := fun x hx => s.gauss (hl x hx)
    parity := fun hg x hx => s.even hg (hl x hx) (hl _ (Jbox hx))
    congr := fun he x hx => s.congr (he.mono inBox) (hl x hx)
  }

end Slice
end

/-! ## Qualitative flight theorem -/

section

/-! ### Exponential with an auxiliary parameter

Use a family of metrics indexed by an extra real variable.
When such a family converges to empty on a fixed box (jointly
in all variables), we want convergence, existence, and smoothness
for the exponential on a smaller box. We use the coordinate ODE
with the parameter as a passive state variable.
-/

abbrev Family := X × ℝ → MatX
abbrev Phase := X × X × ℝ
abbrev strip := Ioo (-2:ℝ) 2

def page (g : Family) (a : ℝ) (x : X) := g (x, a)
def centerMap (g : Family) (z : X × ℝ) := normal (page g z.2) z.1
def blank : Family := fun p => emptyMetric p.1

def field (g : Family) (q : ℝ × Phase) : Phase :=
  (q.2.2.1, -Coord.christApply (page g q.2.2.2) q.2.1 q.2.2.1 q.2.2.1, 0)

def D (R : ℝ) : Set (ℝ × Phase) := {q | q.2.1 ∈ U R ∧ q.2.2.2 ∈ strip}

def initial (g : Family) (z : X × ℝ) : Phase :=
  (0, frame (g (0, z.2)) *ᵥ z.1, z.2)

def query (g : Family) (z : X × ℝ) : ℝ × Phase × ℝ :=
  (0, initial g z, 1)

abbrev odeF (R : ℝ) (g : Family) := ode (D R) (field g)

def Flying (R : ℝ) (g : Family) (z : X × ℝ) :=
  (odeF R g).Lives 0 (initial g z) 1

/-- Pointwise (ordinary, not sequential) regularity hypotheses. -/
structure Nice (R : ℝ) (g : Family) : Prop where
  pos : 0 < R
  smooth : ∀ z ∈ U R ×ˢ strip, ContDiffAt ℝ ∞ g z
  sliced : ∀ z ∈ U R ×ˢ strip, Sliced (g z)
  framewise : ∀ a ∈ strip,
    let m := g (0, a)
    ContDiffAt ℝ ∞ frame m ∧ pull m (frame m) = η ∧
      frame (pull m J) = J * frame m * J

variable {R : ℝ} {g : Family} {z : X × ℝ} {ι : Type*} {l : Filter ι} {f : ι → Family}

lemma field_conv (q : ℝ × Phase)
    (h : TendsCAt ∞ l f g (q.2.1, q.2.2.2)) (hd : (g (q.2.1, q.2.2.2)).det ≠ 0) :
    TendsCAt ∞ l (fun i => field (f i)) (field g) q := by
  have hz := tendsCAt_id (n := ∞) (l := l) (x := q)
  have hv := hz.snd.snd.fst
  have hc := (hz.snd.fst.prodMk hz.snd.snd.snd).andThen (h.christ_slice le_rfl hd)
  have ha := (hc.prodMk (hv.prodMk hv)).post Coord.contDiff_applyAlg.contDiffAt
  exact hv.prodMk (ha.neg.prodMk tendsCAt_fixed)

lemma query_conv
    (h : TendsCAt ∞ l f g (0, z.2)) (hd : ContDiffAt ℝ ∞ frame (g (0, z.2))) :
    TendsCAt ∞ l (fun i => query (f i)) (query g) z := by
  have hz := tendsCAt_id (n := ∞) (l := l) (x := z)
  have hb := ((tendsCAt_fixed.prodMk hz.snd).andThen h).post hd
  have hv := (hb.prodMk hz.fst).post (contDiffAt_id.fst.matrix_mulVec contDiffAt_id.snd)
  exact tendsCAt_fixed.prodMk
    ((tendsCAt_fixed.prodMk (hv.prodMk hz.snd)).prodMk tendsCAt_fixed)

lemma openD : IsOpen (D R) :=
  (openU.preimage continuous_snd.fst).inter (isOpen_Ioo.preimage continuous_snd.snd.snd)

namespace Nice

variable (s : Nice R g)
include s

lemma slice {a} (ha : a ∈ strip) : Slice R (page g a) :=
  ⟨s.pos, fun x hx => (s.smooth _ ⟨hx, ha⟩).comp x (contDiffAt_id.prodMk contDiffAt_const),
    fun _ hx => s.sliced _ ⟨hx, ha⟩, (s.framewise a ha).2.1, (s.framewise a ha).2.2⟩

lemma field_cd {q} (hq : q ∈ D R) : ContDiffAt ℝ ∞ (field g) q :=
  (field_conv (l := (⊤ : Filter Unit)) q (s.smooth _ hq).tendsCAt
    (s.sliced _ hq).det_ne).contDiffAt

lemma good : (odeF R g).Good :=
  ode_good_of_contDiffOn openD
    (fun _ hq => ((s.field_cd hq).of_le (by decide)).contDiffWithinAt)

lemma query_cd (ha : z.2 ∈ strip) : ContDiffAt ℝ ∞ (query g) z :=
  (query_conv (l := (⊤ : Filter Unit))
    (s.smooth (0, z.2) ⟨zeroU s.pos, ha⟩).tendsCAt (s.framewise _ ha).1).contDiffAt

variable [Lor.GeoAPI]

/-- Projection to the exponential in the corresponding slice. -/
lemma projection (h : Flying R g z) :
    Live R (page g z.2) z.1 ∧ centerMap g z = ((odeF R g).flowMap (query g z)).1 := by
  obtain ⟨p, hp, h0, h1⟩ := h.exists_sol
  let T := uIcc (0:ℝ) 1
  let γ (t) : Tangent (flat 4) := ⟨(p t).1, (p t).2.1⟩
  have hd (t) (ht : t ∈ T) := (hp t ht).2
  have hv (t) (ht : t ∈ T) :=
    (ContinuousLinearMap.snd ℝ _ _).hasFDerivAt.comp_hasDerivWithinAt t (hd t ht)
  have ha (t) (ht : t ∈ T) : HasDerivWithinAt (fun t => (p t).2.2) 0 T t := by
    exact (ContinuousLinearMap.snd ℝ X ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hv t ht)
  have pa (t) (ht : t ∈ T) : (p t).2.2 = z.2 := by
    have e (t) (ht : t ∈ T) : fderivWithin ℝ (fun t => (p t).2.2) T t = 0 := by
      rw [(ha t ht).hasFDerivWithinAt.fderivWithin
        (uniqueDiffOn_uIcc zero_ne_one t ht)]
      ext; simp

    exact ((convex_uIcc ..).is_const_of_fderivWithin_eq_zero
      (fun t ht => (ha t ht).differentiableWithinAt) e ht left_mem_uIcc).trans
        (by rw [h0]; rfl)
  have geo : (Lor.ofSlice (page g z.2)).GeoOn γ T := by
    refine (Lor.geoOn_flat_iff _).mpr (fun t ht => ⟨?_, ?_⟩)
    · exact (ContinuousLinearMap.fst ℝ X (X × ℝ)).hasFDerivAt.comp_hasDerivWithinAt t
        (hd t ht)
    · rw [← pa t ht]
      exact (ContinuousLinearMap.fst ℝ X ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hv t ht)
  have c : γ 0 = vert (page g z.2) z.1 := by dsimp only [γ]; rw [h0]; rfl
  have m : MapsTo (fun t => (γ t).base) T (U R) := fun t ht => (hp t ht).1.1
  have u : z.2 ∈ strip := by rw [← pa _ left_mem_uIcc]; exact (hp _ left_mem_uIcc).1.2
  have l : Live R (page g z.2) z.1 := Lor.lives_iff.mpr ⟨γ, geo, m, c⟩
  refine ⟨l, ?_⟩
  rw [centerMap, (s.slice u).normal_exp l, Lor.exp, Lor.pos,
    geo.flow_eq (s.slice u).reg m Subset.rfl c]
  exact congrArg Prod.fst h1

omit [Lor.GeoAPI] in
lemma nearby (ha : z.2 ∈ strip) (h : Flying R g z) :
    ∀ᶠ z' in 𝓝 z, Flying R g z' :=
  (s.query_cd ha).continuousAt.eventually
    (s.good.isOpen_flowSet.eventually_mem (show query g z ∈ _ from h))

end Nice

lemma one_pi : 1 < π := (show (1:ℝ) < 2 by norm_num).trans_le Real.two_le_pi

variable [EmptyAPI]

lemma blank_nice (hR : 0 < R) (hle : R ≤ 1) : Nice R blank where
  pos := hR
  smooth _ _ := EmptyAPI.smooth.contDiffAt.comp _ contDiffAt_id.fst
  sliced _ hz := EmptyAPI.sliced (hz.1.1.trans (hle.trans_lt
    one_pi))
  framewise a _ := by
    have e : blank (0, a) = η := emptyMetric_zero
    rw [e]
    exact ⟨Fspec.smooth.self_of_nhds, Fspec.ortho.self_of_nhds (isSymm_eta 4),
      Fspec.parity.self_of_nhds⟩

variable [Lor.GeoAPI]

lemma flat_flight (hR : 0 < R) (hle : R ≤ 1) (hz : z ∈ U R ×ˢ strip) :
    Flying R blank z ∧ centerMap blank z = z.1 := by
  let p (t : ℝ) : Phase := (t • z.1, z.1, z.2)
  have c : p 0 = initial blank z := by
    rw [initial, show blank (0, z.2) = η from emptyMetric_zero, Fspec.center, one_mulVec]
    unfold p
    rw [zero_smul]
  have sol : (odeF R blank).Sol p (uIcc 0 1) := by
    intro t ht
    have m := smulU hz.1 ht
    refine ⟨⟨m, hz.2⟩, ?_⟩
    have e := EmptyAPI.radial_geodesic z.1 t (m.1.trans (hle.trans_lt one_pi))
    have d : HasDerivAt (fun t : ℝ => t • z.1) z.1 t := by
      simpa using! (hasDerivAt_id' t).smul_const z.1
    change HasDerivWithinAt p (z.1, -Coord.christApply emptyMetric _ _ _, 0) _ t
    rw [e, neg_zero]
    exact (d.prodMk (hasDerivAt_const ..)).hasDerivWithinAt
  have l : Flying R blank z := ⟨p, sol, c⟩
  have s := blank_nice hR hle
  refine ⟨l, ((s.projection l).2).trans ?_⟩
  change ((odeF R blank).flow 0 (initial blank z) 1).1 = z.1
  rw [← c, s.good.eq_of_sol isPreconnected_uIcc sol left_mem_uIcc right_mem_uIcc]
  exact one_smul ℝ _

/-- Qualitative stability of the framed exponential, with an extra
parameter. -/
lemma flight (hR : 0 < R) (hle : R ≤ 1) (hz : z ∈ U R ×ˢ strip)
    (hn : ∀ᶠ i in l, Nice R (f i))
    (hc : ∀ z ∈ U R ×ˢ strip, TendsCAt ∞ l f blank z) :
    (∀ᶠ y in l ×ˢ 𝓝 z, Flying R (f y.1) y.2) ∧
      TendsCAt ∞ l (fun i => centerMap (f i)) (centerMap blank) z := by
  have s := blank_nice hR hle
  have h := (flat_flight hR hle hz).1
  have q := query_conv (z := z) (hc (0, z.2) ⟨zeroU hR, hz.2⟩) (s.framewise _ hz.2).1
  have m (u) (hu : u ∈ uIcc 0 1) := s.good.finish (s.good.uIcc_life h hu)
  obtain ⟨b, e⟩ := s.good.tendsCAt_flowMap h (hn.mono fun _ n => n.good)
    (k := ∞) (by decide) (by decide)
    (fun u hu => tendsto_snd.eventually (openD.eventually_mem (m u hu)))
    (fun u hu => field_conv _ (hc _ (m u hu)) (s.sliced _ (m u hu)).det_ne)
  have k : ∀ᶠ y in l ×ˢ 𝓝 z, Flying R (f y.1) y.2 :=
    (tendsto_fst.prodMk q.tendsto).eventually e
  refine ⟨k, (q.andThen b).fst.congr ?_ ?_⟩
  · filter_upwards [k, tendsto_fst.eventually hn] with _ l n using (n.projection l).2.symm
  · filter_upwards [s.nearby hz.2 h] with _ l using (s.projection l).2.symm

end

/-! ## Rates for the exponential

For jointly small input, we have existence and bounded jets
(`Joint.result`), hence a rate for differences between pages in
terms of parameter separation (`Joint.gain`). Given two individual
inputs we build just such a family, in `family_joint` below.
-/

section
open Ultra.Extensions
open scoped Ultra.Grow

lemma natLE (k : ℕ) : (k : ℕ∞ω) ≤ ∞ :=
  WithTop.coe_le_coe.mpr le_top

lemma zeroStrip : 0 ∈ strip := ⟨by norm_num, by norm_num⟩

structure Joint (R : ℝ) (f : Hy Family) : Prop where
  pos : 0 < R
  le : R ≤ 1
  near (z : Hy (X × ℝ)) (hz : Ev (z ∈ box R ×ˢ strip)) {q : X × ℝ} (hn : Near (𝓝 q) z) :
    Ev (ContDiffAt ℝ ∞ f z ∧ (f z).IsSymm) ∧ ∀ k, NearJet k f blank z q

variable {R r : ℝ}
namespace Joint
variable {f : Hy Family} (s : Joint R f)
include s

lemma conv (q : X × ℝ) (hq : q ∈ U R ×ˢ strip) :
    TendsCAt ∞ uf @f blank q := by
  refine TendsCAt.infty fun k => TendsCAt.of_nearJet fun z hz => ?_
  exact (s.near _ ((hz.mem ((openU.prod isOpen_Ioo).mem_nhds hq)).mono
    fun h => ⟨inBox h.1, h.2⟩) hz).2 k

variable [EmptyAPI]

lemma reg (z : Hy (X × ℝ)) (hz : Ev (z ∈ U R ×ˢ strip)) :
    Ev (ContDiffAt ℝ ∞ f z ∧ Sliced (f z)) := by
  have m : Ev (z ∈ box R ×ˢ Icc (-2) 2) :=
    hz.mono fun h => ⟨inBox h.1, Ioo_subset_Icc_self h.2⟩
  obtain ⟨q, hq, hn⟩ := (compactBox.prod isCompact_Icc).exists_near m
  obtain ⟨h, k⟩ := s.near z (hz.mono fun g => ⟨inBox g.1, g.2⟩) hn
  have sq : Sliced (blank q) := EmptyAPI.sliced (hq.1.1.trans_lt (s.le.trans_lt one_pi))
  exact (h.and ((k 0).near.ev sq.eventually_symm)).mono fun v => ⟨v.1.1, v.2 v.1.2⟩

lemma nice : Ev (Nice R f) := by
  have m : Ev (∀ z ∈ U R ×ˢ strip, ContDiffAt ℝ ∞ f z ∧ Sliced (f z)) :=
    ev_forall.mpr fun z => ev_imp.mpr (s.reg z)
  have e : Ev (∀ a ∈ strip, let m := f (0, a)
               ContDiffAt ℝ ∞ frame m ∧ pull m (frame m) = η ∧
               frame (pull m J) = J * frame m * J) := by
    refine ev_forall.mpr fun a => ev_imp.mpr fun ha => ?_
    obtain ⟨a', -, hn⟩ := isCompact_Icc.exists_near (ha.mono fun h => Ioo_subset_Icc_self h)
    obtain ⟨h, k⟩ := s.near (0, a) (ha.mono fun g => ⟨inBox (zeroU s.pos), g⟩)
      ((Near.const 0).prodMk hn)
    have d := (k 0).near
    rw [show blank (0, a') = η from emptyMetric_zero] at d
    exact (h.and (d.ev (Fspec.smooth.and (Fspec.ortho.and Fspec.parity)))).mono fun g =>
      ⟨g.2.1, g.2.2.1 g.1.2, g.2.2.2⟩
  exact (m.and e).mono fun u =>
    ⟨s.pos, fun z hz => (u.1 z hz).1, fun z hz => (u.1 z hz).2, u.2⟩

variable [Lor.GeoAPI]

lemma result (z : Hy (X × ℝ)) {q} (hq : q ∈ U R ×ˢ strip) (hn : Near (𝓝 q) z) :
    Ev (Flying R f z) ∧ AllJetAt .base 1 (centerMap f) z := by
  obtain ⟨e, c⟩ := flight (f := @f) s.pos s.le hq s.nice s.conv
  refine ⟨hn.index_pair.ev e, fun k => ?_⟩
  have j := (c.of_le (natLE k)).nearJet hn
  obtain ⟨A, a, h⟩ := j.jnorm.bounded
  simp only [Real.norm_eq_abs] at h
  exact ⟨j.cd, by ugrow [h, a]⟩

lemma gain {x : Hy X} {y} (hy : y ∈ U R) (hn : Near (𝓝 y) x)
    {d : Hy ℝ} (hd : d ≺ 1) :
    AllJetAt .base d (normal (page f d) - normal (page f 0)) x := by
  obtain ⟨A, a, h⟩ := hn.bounded
  have i : AllJetAt .base 1 (fun x => x) x := AllJetAt.id (by ugrow [h, a])
  suffices AllJetAt .base (1 * d) (normal (page f d) - normal (page f 0)) x from
    by simpa only [one_mul] using this
  refine AllJetAt.comp_sub (h := centerMap f) (f := fun x => (x, d))
    (g := fun x => (x, 0)) ?_ (i.prodMk (.const (by ugrow [hd])))
    (i.prodMk (.const (by ugrow []))) ?_
  · simp only [Prod.mk_sub_mk, sub_self, sub_zero]
    exact (AllJetAt.const (by simp only [norm_zero]; ugrow [])).prodMk (.const (by ugrow []))
  · exact fun z hz => (s.result z (q := (y, 0)) ⟨hy, zeroStrip⟩
      ((hn.prodMk (near_zero_iff.mpr hd)).of_segment (hn.prodMk (.const 0)) hz)).2

lemma limited {x : Hy X} {y} (hy : y ∈ U R) (hn : Near (𝓝 y) x) :
    AllJetAt .base 1 (normal (page f 0)) x := by
  obtain ⟨A, a, h⟩ := hn.bounded
  have i : AllJetAt .base 1 (fun x => (x, (0:ℝ))) x :=
    (AllJetAt.id (by ugrow [h, a])).prodMk (.const (by ugrow []))
  have j := s.result (x, 0) (q := (y, 0)) ⟨hy, zeroStrip⟩ (hn.prodMk (.const 0))
  exact i.comp_left j.2

end Joint

variable [EmptyAPI] {b : Budget} {A : Hy ℝ} {g : Hy (X → MatX)}

lemma single (h : NormalInput R b A g) : Joint R (fun z => g z.1) := by
  refine ⟨h.pos, h.le_one, fun z hz q hn => ?_⟩
  have a := (h.reg.and hz).mono (q := ContDiffAt ℝ ∞ g z.1 ∧ (g z.1).IsSymm)
    (fun t => t.1 _ t.2.1)
  refine ⟨a.mono (fun t => ⟨t.1.comp _ contDiffAt_id.fst, t.2⟩), fun k => ?_⟩
  have j := h.small z.1 (hz.mono fun t => t.1) k
  have u : NearJet k g emptyMetric z.1 q.1 :=
    NearJet.of_jnorm_sub hn.fst (a.mono fun t => t.1.of_le (natLE k))
      (EmptyAPI.smooth.contDiffAt.of_le (natLE k))
      (near_zero_iff.mpr (by ugrow [j.bound, h.tiny]))
  exact (NearJet.id hn).fst.andThen u

lemma exact_spec [Lor.GeoAPI] [GaussAPI] (h : NormalInput R b A g) (hr : r < R) :
    Ev (NormalSpec R r g) := by
  have s := single h
  have e : Ev (∀ x ∈ box r, Live R g x) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    obtain ⟨y, hy, hn⟩ := compactBox.exists_near hx
    have a := s.result (x, 0) (q := (y, 0)) ⟨fromBox hr hy, zeroStrip⟩ (hn.prodMk (.const 0))
    exact (s.nice.and a.1).mono fun u => (u.1.projection u.2).1
  exact (s.nice.and e).mono fun u => (u.1.slice zeroStrip).spec u.2

def slope (g₁ g₂ : X → MatX) (d : ℝ) (x : X) := d⁻¹ • (g₁ - g₂) x

def family (g₁ g₂ : X → MatX) (d : ℝ) : Family :=
  fun z => g₂ z.1 + z.2 • slope g₁ g₂ d z.1

section

variable {g₁ g₂ : Hy (X → MatX)} {b₁ b₂ : Budget} {A₁ A₂ : Hy ℝ}
  (h₁ : NormalInput R b₁ A₁ g₁) (h₂ : NormalInput R b₂ A₂ g₂)
  (hc : ∀ x : Hy X, Ev (x ∈ box R) → AllJetAt b A (g₁ - g₂) x)
include h₁ h₂ hc

/-- Suspend two inputs in a family. Parameter spacing d should be
much **larger** than the input difference A (including its budget losses),
so even the slope is infinitesimal in every derivative. -/
lemma family_joint {d : Hy ℝ} (hd : A ≺[b] d) :
    Joint R (family g₁ g₂ d) := by
  refine ⟨h₂.pos, h₂.le_one, fun z hz q hn => ⟨?_, fun k => ?_⟩⟩
  · refine ((h₁.reg.and h₂.reg).and hz).mono ?_
    intro _ u
    have a := u.1.1 _ u.2.1
    have c := u.1.2 _ u.2.1
    refine ⟨?_, c.2.add (((a.2.sub c.2).smul _).smul _)⟩
    exact (c.1.comp z contDiffAt_id.fst).add (contDiffAt_id.snd.fun_smul
      (contDiffAt_const.fun_smul ((a.1.sub c.1).comp z contDiffAt_id.fst)))
  · have cj : AllJetAt b (d⁻¹ * A) (slope g₁ g₂ d) z.1 :=
      (AllJetAt.const (c := d⁻¹) (by ugrow [])).smul (hc z.1 (hz.mono fun v => v.1))
    have j := NearJet.of_jnorm hn.fst (cj k).cd
      (near_zero_iff.mpr (by ugrow [(cj k).bound, hd]))
    have i := NearJet.id (n := k) hn
    have s := ((single h₂).near z hz hn).2 k
    refine (s.add (i.snd.smul (i.fst.andThen j))).congr (.of_forall (.refl ..)) ?_
    exact Eventually.of_forall fun _ => by dsimp; rw [smul_zero, add_zero]

lemma gain [Lor.GeoAPI] {x : Hy X} {y} (hy : y ∈ U R) (hn : Near (𝓝 y) x)
    {d : Hy ℝ} (hd : A ≺[b] d) (hs : d ≺ 1) :
    AllJetAt .base d (normal g₁ - normal g₂) x := by
  have ne : Ev (d ≠ 0) := by ugrow [hd]
  refine ((family_joint h₁ h₂ hc hd).gain hy hn hs).congr (ne.mono ?_)
  intro _ dn
  have l : page (family g₁ g₂ d) 0 = g₂ := funext fun t => by
    simp [page, family]
  have r : page (family g₁ g₂ d) d = g₁ := funext fun t => by
    simp [page, family, slope, smul_smul, dn]
  rw [r, l]

/-- If the normal-map difference fails our target bound, extend the pair
via the family above, over a parameter spacing intermediate between
the target and the offending jet size. It converges to empty with
full joint smoothness (through each fixed order). The chord estimate
for this family contradicts the choice of spacing. -/
lemma diff [Lor.GeoAPI] (hr : r < R) {x : Hy X} (hx : Ev (x ∈ box r)) :
    AllJetAt b A (normal g₁ - normal g₂) x := by
  obtain ⟨y, hy, hn⟩ := compactBox.exists_near hx
  have h := fromBox hr hy
  have u : AllJetAt .base 1 (normal g₁ - normal g₂) x :=
    ((single h₁).limited h hn).sub ((single h₂).limited h hn)
  intro k
  refine ⟨(u k).cd, ?_⟩
  let q : Hy ℝ := jnorm k (normal g₁ - normal g₂) x
  have l : q ≲ 1 := Budget.bound_base.mp (u k).bound
  change q ≲[b] A
  by_contra e
  obtain ⟨C, o, p, c⟩ := Budget.Little.out (show A ≺₀[b] q by ugrow [e])
  let d : Hy ℝ := √C * q
  have ds : d ≺ q := by unfold d; ugrow [o, e]
  have db : A ≺[b] d := by unfold d; ugrow [c, o, p, e]
  have t : q ≲ d := Budget.bound_base.mp (gain h₁ h₂ hc h hn db (by ugrow [ds, l]) k).bound
  exact ds t

end

lemma small [Lor.GeoAPI] (h : NormalInput R b A g) (hr : r < R)
    {x : Hy X} (hx : Ev (x ∈ box r)) :
    AllJetAt b A (normal g - id) x := by
  have e : NormalInput R b A emptyMetric := by
    refine ⟨h.pos, h.le_one, Ev.of_forall (fun p hp => ?_), h.tiny, fun p _ => ?_⟩
    · exact ⟨EmptyAPI.smooth.contDiffAt,
        (EmptyAPI.sliced (hp.1.trans_lt (h.le_one.trans_lt one_pi))).isSymm⟩
    · simp only [sub_self]
      exact AllJetAt.zero
  refine (diff h e h.small hr hx).congr (hx.mono ?_)
  intro _ m
  filter_upwards [openU.eventually_mem (fromBox hr m)] with p hp
  have ep : normal emptyMetric p = p :=
    (flat_flight h.pos h.le_one (z := (p, 0)) ⟨hp, zeroStrip⟩).2
  rw [Pi.sub_apply, Pi.sub_apply, ep]; rfl

public theorem normal_api [Lor.GeoAPI] [GaussAPI] : NormalAPI where
  frame_ok := Fspec
  exact_spec := exact_spec
  small h hr _ hx := small h hr hx
  diff h₁ h₂ hr hc _ hx := diff h₁ h₂ hc hr hx
  gauss_center := center
  gauss_radial := radial

end

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Align.Map.Normals.normal_api

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.Map.Normals
