module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Canvas.PastLaunchCanvasFree
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.Twist
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSpaceIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyPolar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal

/-!
# Geometry of the compact chart

Proves the `Canvas`, `Align.Twist` contracts. We begin with regularity of
the conformal factor and characterizations of interior, then the cylinder
boundary map and induced metric. `good_of_edge` also works with other
boundary gauges. We transfer solutions to walls, then check the elementary
operations and their compatibility with walls. Finally, we consider the
twisted boundary marking.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

section
namespace Canvas.Chart
open Cone.Extensions

open _root_.Set _root_.Filter
open scoped _root_.ContDiff Real _root_.Matrix Matrix.Norms.Elementwise Topology

sb_fix_matrix

variable {a b : ℝ} {p : V 4} {U : Set (V 4)} {g : V 4 → Mat 4 4} {k : ℕ∞ω}

/-! ## Radius and factor -/

lemma smooth_factor : ContDiff ℝ ∞ (fun x : ℝ × V 4 => factor x.1 x.2) := by
  simp_rw [factor, ← S3.cs_sq, mul_pow, rad_sq]
  exact (contDiff_iff_contDiffAt.mpr (fun _ => (S3.analytic_cs _).contDiffAt)).comp
    ((contDiff_fst.pow _).mul (contDiff_snd.sp.dotProduct contDiff_snd.sp))

lemma cd_factor (a : ℝ) : ContDiff ℝ ∞ (factor a) :=
  smooth_factor.comp (contDiff_const.prodMk contDiff_id)

lemma near_lt {c : ℝ} (hp : a * rad (sp p) < c) :
    ∀ᶠ q in 𝓝 p, a * rad (sp q) < c :=
  (continuous_const.mul (continuous_rad.comp continuous_sp)).continuousAt.eventually
    (gt_mem_nhds hp)

public lemma int_lt (hs : U ⊆ ball a) (hp : p ∈ interior U) :
    a * rad (sp p) < π / 2 := by
  have h : a * rad (sp p) ≤ π / 2 := hs (interior_subset hp)
  refine lt_of_le_of_ne h (fun heq => ?_)
  have ht : Tendsto (fun t : ℝ => t • p) (𝓝[>] 1) (𝓝 p) := by
    have hc : Continuous (fun t : ℝ => t • p) := continuous_id.smul continuous_const
    simpa only [one_smul] using (hc.continuousWithinAt (x := 1) (s := Ioi 1)).tendsto
  obtain ⟨t, hU, ht⟩ := ((ht.eventually (mem_interior_iff_mem_nhds.mp hp)).and
    self_mem_nhdsWithin).exists
  change 1 < t at ht
  have hz : a * rad (sp (t • p)) ≤ π / 2 := hs hU
  rw [sp_smul, rad_smul, abs_of_pos (one_pos.trans ht), mul_left_comm, heq] at hz
  exact hz.not_gt (lt_mul_of_one_lt_left Real.pi_div_two_pos ht)

lemma interior_eq (ho : Open a U) : interior U = {p ∈ U | a * rad (sp p) < π / 2} := by
  ext p
  refine ⟨fun h => ⟨interior_subset h, int_lt ho.subset h⟩, fun h => ?_⟩
  have hb : ball a ∈ 𝓝 p := (near_lt h.2).mono fun _ hq => hq.le
  apply mem_interior_iff_mem_nhds.mpr
  exact (nhdsWithin_eq_nhds.mpr hb) ▸ ho.mem p h.1

def omega (a : ℝ) : V 4 → ℝ := fun q => factor a q / a

lemma cd_omega (a : ℝ) : ContDiff ℝ ∞ (omega a) := (cd_factor a).div_const a

lemma omega_pos (ha : 0 < a) (hp : a * rad (sp p) < π / 2) :
    0 < omega a p :=
  div_pos (factor_pos ha hp) ha

lemma omega_zero (hp : a * rad (sp p) = π / 2) : omega a p = 0 := by
  rw [omega, factor_eq_zero hp, zero_div]

lemma omega_nonneg (ha : 0 < a) (hp : a * rad (sp p) ≤ π / 2) : 0 ≤ omega a p := by
  rcases hp.lt_or_eq with h | h
  · exact (omega_pos ha h).le
  · exact (omega_zero h).ge

lemma face_iff (ha : 0 < a) (hp : a * rad (sp p) ≤ π / 2) :
    omega a p = 0 ↔ a * rad (sp p) = π / 2 :=
  ⟨fun h => hp.eq_or_lt.resolve_right fun h' => (omega_pos ha h').ne' h, omega_zero⟩

lemma wall_face (g : V 4 → Mat 4 4) (ha : 0 < a) (hs : U ⊆ ball a) :
    (wall a g).face U = {p ∈ U | a * rad (sp p) = π / 2} := by
  ext q
  exact and_congr_right (fun hq => face_iff ha (hs hq))

lemma wall_open (g : V 4 → Mat 4 4) (ha : 0 < a) (ho : Open a U) :
    (wall a g).Open U := by
  change RelOpen U {p | 0 ≤ omega a p}
  refine ⟨fun p hp => omega_nonneg ha (ho.subset hp), fun p hp => ?_⟩
  have h : a * rad (sp p) < π + π / 2 :=
    lt_of_le_of_lt (ho.subset hp) (lt_add_of_pos_left _ Real.pi_pos)
  refine nhdsWithin_le_of_mem ?_ (ho.mem p hp)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (near_lt h), self_mem_nhdsWithin] with q hq hz
  exact le_of_not_gt fun hgt =>
    (div_neg_of_neg_of_pos (Real.cos_neg_of_pi_div_two_lt_of_lt hgt hq) ha).not_ge hz

lemma transverse (ha : 0 < a) (hp : a * rad (sp p) = π / 2) :
    jac (flat 4) line (omega a) p ≠ 0 := by
  rw [jac_eq_fderiv, Ne, map_eq_zero_iff _ (linCL (flat 4) line).symm.injective]
  intro hz
  have hd : HasFDerivAt (omega a) (0 : V 4 →L[ℝ] ℝ) p := by
    rw [← show fderiv ℝ (omega a) p = 0 from hz]
    exact ((cd_omega a).differentiable (by decide) p).hasFDerivAt
  have hc : HasDerivAt (omega a ∘ fun t : ℝ => t • p) 0 1 :=
    HasFDerivAt.comp_hasDerivAt (l' := 0) _ (by simpa only [one_smul]) ((hasDerivAt_id' 1).smul_const p)
  have heq : (omega a ∘ fun t : ℝ => t • p) =ᶠ[𝓝 1] (fun t => Real.cos (t * (π / 2)) / a) := by
    filter_upwards [lt_mem_nhds one_pos] with t ht
    rw [Function.comp_apply, omega, factor, sp_smul, rad_smul, abs_of_pos ht, mul_left_comm, hp]
  have he := (hc.congr_of_eventuallyEq heq.symm).unique
    ((((hasDerivAt_id' (1 : ℝ)).mul_const (π / 2)).cos).div_const a)
  rw [one_mul, Real.sin_pi_div_two, neg_mul, one_mul] at he
  exact (div_ne_zero (neg_ne_zero.mpr Real.pi_div_two_pos.ne') ha.ne') he.symm

/-! ## Marking the sphere -/

lemma size_pos (ha : 0 < a) : 0 < π / 2 / a := div_pos Real.pi_div_two_pos ha

lemma edge_radius (ha : 0 < a) (q : cyl) :
    a * rad (sp (edge a q)) = π / 2 := by
  rw [edge, sp_tx, rad_smul, abs_of_pos (size_pos ha),
    rad_eq_one.mpr q.2.prop, mul_one, mul_div_cancel₀ _ ha.ne']

lemma edge_injective (ha : 0 < a) : Function.Injective (edge a) := by
  intro q q' h
  dsimp only [edge] at h
  refine Prod.ext ?_ (Subtype.ext ((smul_right_injective _ (size_pos ha).ne') ?_))
  · apply div_left_inj' ha.ne' |>.mp
    exact congrFun h 0
  · simpa only [sp_tx] using congrArg sp h

lemma mark_edge (ha : 0 < a) (q : cyl) : mark a (edge a q) = q :=
  Function.leftInverse_invFun (edge_injective ha) _

lemma edge_mark (ha : 0 < a) (hp : a * rad (sp p) = π / 2) :
    edge a (mark a p) = p := by
  refine Function.invFun_eq ⟨(a * p 0, ⟨(π / 2 / a)⁻¹ • sp p, ?_⟩), ?_⟩
  · apply rad_eq_one.mp
    rw [rad_smul, abs_of_pos (inv_pos.mpr (size_pos ha)),
      (eq_div_iff ha.ne').mpr ((mul_comm (rad (sp p)) a).trans hp), inv_mul_cancel₀ (size_pos ha).ne']
  · dsimp only [edge]
    rw [mul_div_cancel_left₀ _ ha.ne', smul_inv_smul₀ (size_pos ha).ne', tx_sp]

/-! ## Tangent calculation for the boundary cylinder -/

def coneParam (a r : ℝ) (q : cyl) : V 4 := tx (q.1 / a) (r • q.2.1)

def tim (a : ℝ) : ℝ →L[ℝ] V 4 := LinearMap.toContinuousLinearMap
  { toFun := fun t => tx (t / a) 0
    map_add' := by intros; rw [← tx_add, add_zero, add_div]
    map_smul' := by intros; simp only [RingHom.id_apply, smul_eq_mul]; rw [← tx_smul,
      smul_zero, mul_div_assoc] }

def spa (r : ℝ) : V 3 →L[ℝ] V 4 := LinearMap.toContinuousLinearMap
  { toFun := fun v => tx 0 (r • v)
    map_add' := by intros; rw [← tx_add, add_zero, smul_add]
    map_smul' := by intros; simp only [RingHom.id_apply]; rw [← tx_smul, mul_zero, smul_comm r] }

lemma tim_spa (a r t : ℝ) (v : V 3) :
    tim a t + spa r v = tx (t / a) (r • v) := by
  change tx _ _ + tx _ _ = _
  rw [← tx_add, add_zero, zero_add]

lemma param_split (a r : ℝ) : coneParam a r =
    fun q => (tim a ∘ Prod.fst) q + (spa r ∘ sph.incl ∘ Prod.snd) q :=
  funext fun _ => (tim_spa ..).symm

lemma cd_tim (a : ℝ) : Cd line (flat 4) k (tim a) :=
  (cd_iff_contDiff line (flat 4)).mpr (tim a).contDiff

lemma cd_spa (r : ℝ) : Cd (flat 3) (flat 4) k (spa r) :=
  (cd_iff_contDiff (flat 3) (flat 4)).mpr (spa r).contDiff

lemma param_cd (a r : ℝ) : Cd cyl (flat 4) k (coneParam a r) := by
  rw [param_split]
  exact ((cd_tim a).comp (cd_fst reg_line)).add
    ((cd_spa r).comp ((sph.cd_incl k).comp (cd_snd (sph.reg 2 k))))

lemma jac_param (a r : ℝ) (q : cyl) (v : V 1 × V 2) :
    jac cyl (flat 4) (coneParam a r) q *ᵥ vprod 1 2 v =
      tx (v.1 0 / a) (r • (sph.frame q.2 *ᵥ v.2)) := by
  rw [param_split]
  have h1 := ((cd_tim a (k := 1) _).hasJacAt le_rfl).comp q hasJacAt_fst
  have h2 := ((cd_spa r (k := 1) _).hasJacAt le_rfl).comp q
    (((sph.cd_incl 1 _).hasJacAt le_rfl).comp q hasJacAt_snd)
  rw [(h1.add h2).jac, Matrix.add_mulVec]
  simp only [← Matrix.mulVec_mulVec]
  rw [fstMat_mulVec_vprod v, sndMat_mulVec_vprod v]
  rw [jac_mulVec, jac_mulVec (flat 3), linChart_flat, linChart_flat, linChart_symm_line,
    linChart_symm_flat, (tim a).fderiv, (spa r).fderiv, tim_spa]
  rfl

public lemma edge_cd (a : ℝ) : Cd cyl (flat 4) k (edge a) :=
  param_cd a (π / 2 / a)

lemma edge_jac (a : ℝ) (q : cyl) (v : V 1 × V 2) :
    jac cyl (flat 4) (edge a) q *ᵥ vprod 1 2 v =
      tx (v.1 0 / a) ((π / 2 / a) • (sph.frame q.2 *ᵥ v.2)) :=
  jac_param ..

lemma edge_jac_time (a : ℝ) (q : cyl) :
    jac cyl (flat 4) (edge a) q *ᵥ Pi.single 0 1 = tx (1 / a) 0 := by
  have ht : Pi.single 0 1 = vprod 1 2 (fun _ => 1, 0) := by
    funext i
    fin_cases i <;> rfl
  rw [ht, edge_jac, Matrix.mulVec_zero, smul_zero]

abbrev je (a : ℝ) (q : cyl) (v : V 3) := jac cyl (flat 4) (edge a) q *ᵥ v

lemma je_tangent (a : ℝ) (q : cyl) (v : V 3) :
    sp (edge a q) ⬝ᵥ sp (je a q v) = 0 := by
  obtain ⟨z, rfl⟩ := (vprod 1 2).surjective v
  rw [je, edge_jac, edge, sp_tx, sp_tx, smul_dotProduct, dotProduct_smul]
  rw [show q.2.1 ⬝ᵥ sph.frame q.2 *ᵥ z.2 = 0 from sph.dot_frame .., smul_zero, smul_zero]

lemma exists_je (ha : 0 < a) {q : cyl} {v : V 4}
    (hv : sp (edge a q) ⬝ᵥ sp v = 0) : ∃ u, je a q u = v := by
  rw [edge, sp_tx, smul_dotProduct, smul_eq_mul] at hv
  have hort : sph.incl q.2 ⬝ᵥ sp v = 0 :=
    (mul_eq_zero.mp hv).resolve_left (size_pos ha).ne'
  refine ⟨vprod 1 2 (fun _ => v 0 * a, (π / 2 / a)⁻¹ • (sph.coframe q.2 *ᵥ sp v)), ?_⟩
  rw [je, edge_jac, mul_div_cancel_right₀ _ ha.ne', Matrix.mulVec_smul,
    smul_inv_smul₀ (size_pos ha).ne', sph.frame_coframe_of_ortho _ hort, tx_sp]

public lemma tangent_agree (ha : 0 < a) (hp : a * rad (sp p) = π / 2)
    {f f' : V 4 → V 4} (hf : ContDiffAt ℝ 1 f p) (hf' : ContDiffAt ℝ 1 f' p)
    (he : ∀ᶠ q in 𝓝 p, a * rad (sp q) = π / 2 → f q = f' q)
    {v : V 4} (hv : sp p ⬝ᵥ sp v = 0) :
    jacmat f p *ᵥ v = jacmat f' p *ᵥ v := by
  obtain ⟨q, rfl⟩ : p ∈ range (edge a) := ⟨_, edge_mark ha hp⟩
  obtain ⟨w, rfl⟩ := exists_je ha hv
  have hd := edge_cd (k := 1) a q
  have he' : f ∘ edge a =ᶠ[𝓝 q] f' ∘ edge a :=
    (hd.continuousAt.eventually he).mono fun y hy => hy (edge_radius ha y)
  rw [jacmat_eq_jac, jacmat_eq_jac, je, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    ← jac_comp q ((cdAt_iff_contDiffAt (flat 4) (flat 4)).mpr hf) hd,
    ← jac_comp q ((cdAt_iff_contDiffAt (flat 4) (flat 4)).mpr hf') hd, jac_congr he']

lemma cyl_jac (q : cyl) (v : V 1 × V 2) :
    jac cyl (flat 4) cylMap q *ᵥ vprod 1 2 v =
      tx (v.1 0) (sph.frame q.2 *ᵥ v.2) := by
  have h : cylMap = coneParam 1 1 := by funext x; rw [cylMap, coneParam, div_one, one_smul]
  rw [h, jac_param, div_one, one_smul]

lemma bg_cyl (q : cyl) : bg (cylMap q) = eta 4 := by
  rw [bg, cylMap, sp_tx, sph.factor, show q.2.1 ⬝ᵥ q.2.1 = 1 from q.2.prop]
  simp only [show ((2 : ℝ) / (1 + 1)) ^ 2 = 1 by norm_num, eta, Fin.val_eq_zero_iff]

lemma bil_cyl (q : cyl) (v w : V 1 × V 2) :
    bil (cylMetric q) (vprod 1 2 v) (vprod 1 2 w) =
      -(v.1 0 * w.1 0) + (sph.frame q.2 *ᵥ v.2) ⬝ᵥ (sph.frame q.2 *ᵥ w.2) := by
  rw [cylMetric, Mfd.pullback, bil_pull, cyl_jac, cyl_jac, bg_cyl, bil_eta_tx]

lemma cyl_je (ha : 0 < a) (q : cyl) (c : ℝ) (v w : V 3) :
    bil ((c / a ^ 2) • cylMetric q) v w =
      c * (-(je a q v 0 * je a q w 0) + (2 / π)^2 * (sp (je a q v) ⬝ᵥ sp (je a q w))) := by
  obtain ⟨x, rfl⟩ := (vprod 1 2).surjective v
  obtain ⟨y, rfl⟩ := (vprod 1 2).surjective w
  rw [smul_bil, bil_cyl, je, je, edge_jac, edge_jac, tx_zero, tx_zero, sp_tx, sp_tx,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  field_simp

lemma edge_metric (ha : 0 < a) (g : V 4 → Mat 4 4) (q : cyl) (c : ℝ) :
    Induces (edge a q) (g (edge a q)) c ↔
      cyl.pullback (flat 4) (edge a) g q = (c / a ^ 2) • cylMetric q := by
  constructor
  · intro h
    apply bil_ext
    intro v w
    rw [Mfd.pullback, bil_pull, cyl_je ha]
    exact h _ _ (je_tangent ..) (je_tangent ..)
  · intro h v w hv hw
    obtain ⟨x, rfl⟩ := exists_je ha hv
    obtain ⟨y, rfl⟩ := exists_je ha hw
    rw [← cyl_je ha, ← h, Mfd.pullback, bil_pull]

/-! ## Passing to wall geometry

We isolate the checks for using different parametrizations of the edge,
and for non-sliced metrics.
-/

/-- Criterion for matching a mark and boundary data via a given global
boundary parametrization. -/
structure Edge (a : ℝ) (k : ℕ∞ω) (U : Set (V 4)) (G : Lor (flat 4))
    (m : V 4 → cyl) (e : cyl → V 4) : Prop where
  cd : Cd cyl (flat 4) k e
  radius (q : cyl) : a * rad (sp (e q)) = π / 2
  right (q : cyl) : m (e q) = q
  left (p : V 4) : a * rad (sp p) = π / 2 → e (m p) = p
  conformal (q : cyl) : e q ∈ U →
    ∃ c : ℝ, 0 < c ∧ G.first cyl e q = c • cylMetric q
  time (q : cyl) : e q ∈ U → G.time (e q) (jac cyl (flat 4) e q *ᵥ Pi.single 0 1)

variable {G : Lor (flat 4)} {m : V 4 → cyl} {e : cyl → V 4}

abbrev wallOf (a : ℝ) (G : Lor (flat 4)) (m : V 4 → cyl) : Wall (flat 4) :=
  ⟨G, omega a, m⟩

abbrev RegularNear (k : ℕ∞ω) (G : Lor (flat 4)) (U : Set (V 4)) :=
  ∃ O, U ⊆ O ∧ G.Regular k O

lemma dirichlet (ha : 0 < a) (hk : 2 ≤ k) (hk' : k ≤ ∞) (ho : Open a U)
    (hr : RegularNear k G U) (h : Edge a k U G m e) :
    (wallOf a G m).Dirichlet k U where
  low := hk
  high := hk'
  isOpen := wall_open G.mat ha ho
  regularNear := hr
  cdNear := ⟨univ, isOpen_univ, subset_univ _, ((cd_iff_contDiff (flat 4) line).mpr
    ((cd_omega a).of_le hk')).cdOn⟩
  transverse _ hp := transverse ha ((face_iff ha (ho.subset hp.1)).mp hp.2)
  param_exists p hp := by
    have hp' := h.left p ((face_iff ha (ho.subset hp.1)).mp hp.2)
    have hm : e (m p) ∈ U := hp'.symm ▸ hp.1
    refine ⟨e ⁻¹' U, e, ⟨?_, fun q hq => ⟨hq, omega_zero (h.radius q)⟩,
      fun q _ => h.right q, h.cd.cdOn, h.conformal, h.time⟩, m p, hm, hp'⟩
    refine isOpen_iff_mem_nhds.mpr fun q hq => ?_
    have ht : Tendsto e (𝓝 q) (𝓝[ball a] (e q)) := tendsto_nhdsWithin_iff.mpr
      ⟨h.cd.continuous.continuousAt, Eventually.of_forall (fun x => (h.radius x).le)⟩
    exact ht (ho.mem _ hq)

lemma edge_ok (ha : 0 < a) (hr : RegularNear k G U)
    (hb : ∀ p ∈ U, Boundary a G.mat p)
    (ht : ∀ p ∈ U, a * rad (sp p) = π / 2 → G.time p (tx 1 0)) :
    Edge a k U G (mark a) (edge a) where
  cd := edge_cd _
  radius := edge_radius ha
  right := mark_edge ha
  left _ := edge_mark ha
  conformal q hq := by
    obtain ⟨c, hc, he⟩ := hb _ hq (edge_radius ha q)
    exact ⟨_, div_pos hc (pow_pos ha 2), (edge_metric ha G.mat q c).mp he⟩
  time q hq := by
    obtain ⟨O, hs, ho⟩ := hr
    have he : (1 / a) • tx 1 (0 : V 3) = tx (1 / a) 0 := by rw [← tx_smul, mul_one, smul_zero]
    rw [edge_jac_time, ← he]
    exact (ho.good _ (hs hq)).time_smul (one_div_pos.mpr ha) (ht _ hq (edge_radius ha q))

lemma slice_time (hb : Boundary a g p) (hp : a * rad (sp p) = π / 2) :
    (Lor.ofSlice g).time p (tx 1 0) := by
  obtain ⟨c, hc, he⟩ := hb hp
  have h0 : sp p ⬝ᵥ sp (tx 1 0) = 0 := by rw [sp_tx, dotProduct_zero]
  refine ⟨?_, one_pos⟩
  rw [he _ _ h0 h0, tx_zero, sp_tx, dotProduct_zero, mul_zero, add_zero, mul_one, mul_neg_one]
  exact neg_lt_zero.mpr hc

-- Local bridges

lemma slice_regular (ho : IsOpen U) (hd : ∀ p ∈ U, ContDiffAt ℝ k g p)
    (hs : ∀ p ∈ U, Sliced (g p)) :
    (Lor.ofSlice g).Regular k U := by
  have hc : ContDiffOn ℝ k g U := fun p hp => (hd p hp).contDiffWithinAt
  exact Lor.regular_flat.mpr ⟨Lor.goodOn_flat.mpr
    ⟨fun p hp => (hs p hp).good, hc.continuousOn.cone_ofSlice hs⟩, ho, hc⟩

lemma scale_regular (h : G.Regular k U) {c : V 4 → ℝ}
    (hd : ∀ p ∈ U, ContDiffAt ℝ k c p) (hs : ∀ p ∈ U, 0 < c p) :
    (⟨fun p => (G.cone p).scale (c p)⟩ : Lor (flat 4)).Regular k U := by
  have hc : ContDiffOn ℝ k c U := fun p hp => (hd p hp).contDiffWithinAt
  refine Lor.regular_flat.mpr ⟨Lor.goodOn_flat.mpr
    ⟨fun p hp => (h.good p hp).scale (hs p hp), fun p hp => ?_⟩, h.isOpen,
    hc.smul h.contDiffOn⟩
  exact ((Lor.goodOn_flat.mp h.toGoodOn).2 p hp).tendsto.cone_scale
    (hc.continuousOn p hp) (h.good p hp) (hs p hp)

lemma ricci_flat (g : V 4 → Mat 4 4) (p : V 4) :
    (flat 4).ricci g p = Coord.ricci g p := by
  rw [Mfd.ricci, Mfd.inChart_flat _ p]
  rfl

lemma slice_regularNear (h : ∀ p ∈ U, Basic a k g p) :
    RegularNear k (Lor.ofSlice g) U := by
  let O := {p | ContDiffAt ℝ k g p ∧ Sliced (g p)}
  have hs : interior O ⊆ O := interior_subset
  exact ⟨interior O,
    fun p hp => mem_interior_iff_mem_nhds.mpr ((h p hp).near_cd.and (h p hp).near_sliced),
    slice_regular isOpen_interior (fun _ hp => (hs hp).1) (fun _ hp => (hs hp).2)⟩

lemma wall_dirichlet (ha : 0 < a) (hk : 2 ≤ k) (hk' : k ≤ ∞) (ho : Open a U)
    (h : ∀ p ∈ U, Basic a k g p) (hb : ∀ p ∈ U, Boundary a g p) :
    (wall a g).Dirichlet k U :=
  let hr := slice_regularNear h
  dirichlet ha hk hk' ho hr (edge_ok ha hr hb (fun p hp => slice_time (hb p hp)))

lemma wall_cone (ha : 0 < a) (hp : a * rad (sp p) < π / 2) :
    (wallOf a G m).g.cone p = (G.cone p).scale ((omega a p ^ 2)⁻¹) := by
  change (G.cone p).scale (if 0 < omega a p then _ else _) = _
  rw [ite_eq_left (omega_pos ha hp)]

lemma wall_mat_scale :
    (omega a p ^ 2)⁻¹ • g p = a ^ 2 • phys a g p := by
  rw [omega, div_pow, inv_div, div_eq_mul_inv, phys, mul_smul]

lemma wall_phys (g : V 4 → Mat 4 4) (ha : 0 < a) (hp : a * rad (sp p) < π / 2) :
    (wall a g).g.cone p = Cone.ofSlice (a ^ 2 • phys a g p) := by
  rw [← wall_mat_scale, Cone.ofSlice_smul (inv_pos.mpr (pow_pos (omega_pos ha hp) 2))]
  exact wall_cone (G := Lor.ofSlice g) (m := mark a) ha hp

lemma wall_einstein (ha : 0 < a) (hk' : k ≤ ∞) (hs : U ⊆ ball a)
    (hr : RegularNear k G U)
    (hric : ∀ p ∈ U, a * rad (sp p) < π / 2 →
      Coord.ricci (phys a G.mat) p = (-3 * a ^ 2) • phys a G.mat p) :
    (wallOf a G m).g.Einstein (-3) k (interior U) where
  toRegular := by
    obtain ⟨O, hs', ho⟩ := hr
    have hi := ho.mono isOpen_interior (interior_subset.trans hs')
    have hp : ∀ p ∈ interior U, 0 < omega a p ^ 2 :=
      fun _ h => pow_pos (omega_pos ha (int_lt hs h)) _
    exact (scale_regular (c := fun q => (omega a q ^ 2)⁻¹) hi
        (fun q hq => (((cd_omega a).of_le hk').contDiffAt.pow 2).inv (hp q hq).ne')
        (fun q hq => inv_pos.mpr (hp q hq))).congr
      (fun _ hq => wall_cone ha (int_lt hs hq))
  ricci p hp := by
    have he : (wallOf a G m).g.mat =ᶠ[𝓝 p] a ^ 2 • phys a G.mat := by
      filter_upwards [near_lt (int_lt hs hp)] with q hq
      rw [Lor.mat, wall_cone ha hq]
      exact wall_mat_scale (g := G.mat)
    rw [ricci_flat, Coord.ricci_congr he, Coord.ricci_smul (pow_ne_zero _ ha.ne'),
      hric p (interior_subset hp) (int_lt hs hp), he.eq_of_nhds, Pi.smul_apply, smul_smul]

lemma good (ha : 0 < a) (hk : 2 ≤ k) (hk' : k ≤ ∞) (ho : Open a U)
    (hr : RegularNear k G U)
    (hric : ∀ p ∈ U, a * rad (sp p) < π / 2 →
      Coord.ricci (phys a G.mat) p = (-3 * a ^ 2) • phys a G.mat p)
    (he : Edge a k U G m e) :
    (wallOf a G m).Good k U where
  toDirichlet := dirichlet ha hk hk' ho hr he
  einstein := wall_einstein ha hk' ho.subset hr hric
  injOn := Set.LeftInvOn.injOn (f₁' := e) (fun _ hp =>
    he.left _ ((face_iff ha (ho.subset hp.1)).mp hp.2))

public theorem makeFreeAPI : FreeAPI where
  wall_good ha hk hk' ho hr hric hb ht :=
    good ha hk hk' ho hr hric (edge_ok ha hr hb ht)

lemma good_of_edge (ha : 0 < a) (hk : 2 ≤ k) (hk' : k ≤ ∞) (ho : Open a U)
    (h : ∀ p ∈ U, Solution a k g p)
    (he : Edge a k U (Lor.ofSlice g) m e) :
    ({ wall a g with mark := m } : Wall (flat 4)).Good k U :=
  good ha hk hk' ho (slice_regularNear (fun p hp => (h p hp).toBasic))
    (fun p hp => (h p hp).ricci) he

lemma wall_good (ha : 0 < a) (hk : 2 ≤ k) (hk' : k ≤ ∞) (ho : Open a U)
    (h : ∀ p ∈ U, Valid a k g p) :
    (wall a g).Good k U :=
  makeFreeAPI.wall_good ha hk hk' ho (slice_regularNear (fun p hp => (h p hp).toBasic))
    (fun p hp => (h p hp).ricci) (fun p hp => (h p hp).boundary)
    (fun p hp => slice_time (h p hp).boundary)

/-! ## Interior geometry -/

lemma phys_regular (h : Basic a k g p) (hp : a * rad (sp p) < π / 2) :
    ContDiffAt ℝ k (phys a g) p ∧ Sliced (phys a g p) := by
  have hpos := pow_pos (factor_pos h.pos hp) 2
  exact ⟨((((cd_factor a).of_le h.high).contDiffAt.pow 2).inv hpos.ne').smul h.cd,
    h.sliced.smul (inv_pos.mpr hpos)⟩

lemma valid_coat {γ : V 4 → Mat 4 4} (ha : 0 < a) (hk : 2 ≤ k) (hk' : k ≤ ∞)
    (hp : a * rad (sp p) < π / 2)
    (hr : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ k γ q)
    (hs : ∀ᶠ q in 𝓝 p, Sliced (γ q))
    (he : Coord.ricci γ p = (-3 * a ^ 2) • γ p) :
    Valid a k (coat a γ) p := by
  have hpγ : phys a (coat a γ) =ᶠ[𝓝 p] γ :=
    (near_lt hp).mono fun _ hq => phys_coat ha hq
  refine Solution.valid ⟨⟨ha, hk, hk', hp.le, ?_, ?_⟩, fun _ => ?_⟩ hp
  · exact hr.mono fun _ hq => (((cd_factor a).of_le hk').contDiffAt.pow _).smul hq
  · filter_upwards [near_lt hp, hs] with q hq hs'
    exact hs'.smul (pow_pos (factor_pos ha hq) _)
  · rw [Coord.ricci_congr hpγ, he, hpγ.eq_of_nhds]

lemma einstein (ho : IsOpen U) (h : ∀ p ∈ U, Solution a k g p) :
    (Lor.ofSlice (phys a g)).Einstein (-3 * a ^ 2) k U := by
  have hs : U ⊆ ball a := fun p hp => (h p hp).mem
  have hi : ∀ p ∈ U, a * rad (sp p) < π / 2 :=
    fun p hp => int_lt hs (ho.interior_eq.symm ▸ hp)
  have hr := fun p hp => phys_regular (h p hp).toBasic (hi p hp)
  exact ⟨slice_regular ho (fun p hp => (hr p hp).1) (fun p hp => (hr p hp).2),
    fun p hp => (ricci_flat _ p).trans ((h p hp).ricci (hi p hp))⟩

lemma solution_congr {g' : V 4 → Mat 4 4}
    (h : Solution a k g p) (he : g =ᶠ[𝓝 p] g') : Solution a k g' p where
  pos := h.pos
  low := h.low
  high := h.high
  mem := h.mem
  near_cd := by
    filter_upwards [h.near_cd, he.symm.eventuallyEq_nhds] with _ hq he'
    exact hq.congr_of_eventuallyEq he'
  near_sliced := by
    filter_upwards [h.near_sliced, he] with _ hq he' using he' ▸ hq
  ricci hp := by
    have he' : phys a g' =ᶠ[𝓝 p] phys a g :=
      he.symm.mono fun q hq => by rw [phys, phys, hq]
    rw [Coord.ricci_congr he', he'.eq_of_nhds, h.ricci hp]

lemma valid_congr {g' : V 4 → Mat 4 4}
    (h : Valid a k g p) (he : g =ᶠ[𝓝 p] g') : Valid a k g' p :=
  ⟨solution_congr h.toSolution he, fun hp => by rw [← he.eq_of_nhds]; exact h.boundary hp⟩

public lemma phys_metric (h : Basic a k g p) (hp : a * rad (sp p) < π / 2) :
    Coord.IsMetricAt 2 (phys a g) p where
  contDiffAt := (phys_regular h hp).1.of_le h.low
  eventually_isSymm := by
    filter_upwards [near_lt hp, h.near_sliced] with _ hq hs
    exact (hs.smul (inv_pos.mpr (pow_pos (factor_pos h.pos hq) _))).isSymm
  det_ne := (phys_regular h hp).2.toLorentz.det_ne

lemma ricci_pull [CurvatureAPI] {f : V 4 → V 4} (h : Solution a k g (f p))
    (hp : a * rad (sp (f p)) < π / 2)
    (hf : ContDiffAt ℝ 3 f p)
    (hn : (jacmat f p).det ≠ 0) :
    Coord.ricci (Coord.pullback f (phys a g)) p =
      (-3 * a ^ 2) • Coord.pullback f (phys a g) p := by
  rw [CurvatureAPI.ricci_pullback (phys_metric h.toBasic hp) hf hn, Coord.pullback, Coord.pullback,
    h.ricci hp, smul_pull]

/-! ## Embedding criterion -/

variable {V' : Set (V 4)}

lemma emb {W : Wall (flat 4)} {f : V 4 → V 4} (ha : 0 < a)
    (hs : U ⊆ ball a) (hm : MapsTo f U V')
    (hd : ContDiff ℝ (k + 1) f)
    (hi : Function.Injective f) (ho : IsOpenMap f)
    (hn : ∀ x, (jacmat f x).det ≠ 0)
    {c : ℝ} (hc : 0 < c)
    (hg : ∀ x, (W.h.cone (f x)).pull (jacmat f x) = (Cone.ofSlice (g x)).scale (c ^ 2))
    (hz : ∀ x, W.Ω (f x) = c * omega a x)
    (he : ∀ q, W.mark (f (edge a q)) = q) :
    (wall a g).Emb W k U V' f := by
  have hcd := (cd_iff_contDiff (flat 4) (flat 4)).mpr hd
  rw [jacmat_eq_jac] at hn hg
  refine ⟨⟨⟨univ, isOpen_univ, subset_univ _, hcd.cdOn⟩, fun x _ => hn x,
    ⟨isOpen_interior, ?_, hcd.cdOn, ?_, fun x _ => hn x⟩, ?_, ?_⟩, hi.injOn⟩
  · intro x hx
    exact interior_mono hm.image_subset (ho.image_interior_subset U ⟨x, hx, rfl⟩)
  · intro x hx
    have hx' := omega_pos ha (int_lt hs hx)
    change ((W.h.cone (f x)).scale (if 0 < W.Ω _ then _ else _)).pull _ =
      (Cone.ofSlice (g x)).scale (if 0 < omega a x then (omega a x ^ 2)⁻¹ else 1)
    rw [hz, ite_eq_left hx', ite_eq_left (mul_pos hc hx'), Cone.pull_scale, hg, Cone.scale_scale,
      mul_pow, mul_inv_rev, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hc.ne'), mul_one]
  · intro x hx
    exact ⟨hm hx.1, (hz x).trans (mul_eq_zero_of_right _ hx.2)⟩
  · intro x hx
    have hx' := edge_mark ha ((face_iff ha (hs hx.1)).mp hx.2)
    have he' := he (mark a x)
    rw [hx'] at he'
    exact he'

/-! ## Time shift -/

lemma sp_shift (p : V 4) (b : ℝ) : sp (p + tx b 0) = sp p := by
  rw [sp_add, sp_tx, add_zero]

lemma solution_shift (h : Solution a k g (p + tx b 0)) : Solution a k (shift b g) p := by
  have hd : ContDiff ℝ k (fun q : V 4 => q + tx b 0) := contDiff_id.add contDiff_const
  refine ⟨⟨h.pos, h.low, h.high, ?_, ?_, hd.continuous.continuousAt.eventually h.near_sliced⟩,
    fun hp => ?_⟩
  · simpa only [sp_shift] using h.mem
  · exact (hd.continuous.continuousAt.eventually h.near_cd).mono fun q hq =>
      hq.comp q hd.contDiffAt
  · rw [phys_shift]
    exact (Coord.ricci_comp_add_right ..).trans (h.ricci (by rwa [sp_shift]))

lemma induces_shift {c : ℝ} {M : Mat 4 4} (h : Induces (p + tx b 0) M c) :
    Induces p M c := by
  simpa only [Induces, sp_shift] using h

lemma valid_shift (h : Valid a k g (p + tx b 0)) : Valid a k (shift b g) p :=
  ⟨solution_shift h.toSolution, fun hp =>
    let ⟨c, hc, he⟩ := h.boundary (by rwa [sp_shift])
    ⟨c, hc, induces_shift he⟩⟩

lemma fg_shift (h : FG a g (p + tx b 0)) : FG a (shift b g) p where
  radial := by simpa only [shift, sp_shift] using h.radial
  normalized hp := induces_shift (h.normalized (by rwa [sp_shift]))

lemma emb_shift (k : ℕ∞ω) (g : V 4 → Mat 4 4)
    (ha : 0 < a) (hs : U ⊆ ball a) (hm : MapsTo (· + tx b 0) U V') :
    (wall a (shift b g)).Emb
      { wall a g with mark := fun p => ((mark a p).1 - a * b, (mark a p).2) }
      k U V' (· + tx b 0) := by
  have hj (x : V 4) : jacmat (· + tx b 0) x = 1 := by
    refine Matrix.ext_of_mulVec_single fun i => ?_
    have hd : HasFDerivAt (fun y => y + tx b 0) (.id ℝ _) x := (hasFDerivAt_id x).add_const _
    rw [jacmat_mulVec, hd.fderiv, Matrix.one_mulVec]
    rfl
  refine emb ha hs hm (contDiff_id.add contDiff_const) (fun _ _ => add_right_cancel)
    (isOpenMap_add_right _) (fun x => by rw [hj, Matrix.det_one]; exact one_ne_zero)
    one_pos (fun x => ?_) (fun x => ?_) (fun q => ?_)
  · rw [hj, Cone.pull_one, one_pow, Cone.scale_one]; rfl
  · change omega a (x + tx b 0) = _
    rw [one_mul, omega, omega, factor, factor, sp_shift]
  · have he : edge a q + tx b 0 = edge a (q.1 + a * b, q.2) := by
      dsimp only [edge]
      rw [← tx_add, add_zero, add_div, mul_div_cancel_left₀ _ ha.ne']
    dsimp only
    rw [he, mark_edge ha, add_sub_cancel_right]

/-! ## Time reversal -/

def flipLin : V 4 →L[ℝ] V 4 := (eta 4).mulVecLin.toContinuousLinearMap

lemma cd_flip : ContDiff ℝ k timeFlip := flipLin.contDiff

lemma jacmat_flip (p : V 4) : jacmat timeFlip p = eta 4 := by
  change jacmat flipLin p = _
  refine Matrix.ext_of_mulVec_single fun i => ?_
  rw [jacmat_mulVec, flipLin.fderiv]
  rfl

lemma hn_flip (p : V 4) : (jacmat timeFlip p).det ≠ 0 := by
  rw [jacmat_flip]
  exact (lorentz_eta _).det_ne

lemma pullback_flip (g : V 4 → Mat 4 4) : rev g = Coord.pullback timeFlip g := by
  funext p
  rw [Coord.pullback, jacmat_flip, rev]

lemma sliced_flip {M : Mat 4 4} (h : Sliced M) : Sliced (pull M (eta 4)) := by
  refine h.pull_of_zero (lorentz_eta _).det_ne fun v hv => ?_
  change timeFlip v 0 = _
  rw [timeFlip_coord, hv, neg_zero]

lemma solution_rev [CurvatureAPI] (h : Solution a k g (timeFlip p)) : Solution a k (rev g) p where
  pos := h.pos
  low := h.low
  high := h.high
  mem := by simpa only [sp_timeFlip] using h.mem
  near_cd := (flipLin.continuous.continuousAt.eventually h.near_cd).mono fun q hq =>
    (hq.comp q flipLin.contDiff.contDiffAt).pull contDiffAt_const
  near_sliced := (flipLin.continuous.continuousAt.eventually h.near_sliced).mono fun _ hq =>
    sliced_flip hq
  ricci hp := by
    rw [phys_rev, pullback_flip]
    exact ricci_pull h (by rwa [sp_timeFlip]) cd_flip.contDiffAt (hn_flip _)

lemma induces_rev {c : ℝ} {M : Mat 4 4} (h : Induces (timeFlip p) M c) :
    Induces p (pull M (eta 4)) c := by
  intro v w hv hw
  rw [bil_pull]
  change bil M (timeFlip v) (timeFlip w) = _
  rw [h, sp_timeFlip, sp_timeFlip, timeFlip_coord, timeFlip_coord, neg_mul_neg]
  · rwa [sp_timeFlip, sp_timeFlip]
  · rwa [sp_timeFlip, sp_timeFlip]

lemma valid_rev [CurvatureAPI] (h : Valid a k g (timeFlip p)) : Valid a k (rev g) p :=
  ⟨solution_rev h.toSolution, fun hp =>
    let ⟨c, hc, he⟩ := h.boundary (by rwa [sp_timeFlip])
    ⟨c, hc, induces_rev he⟩⟩

lemma fg_rev (h : FG a g (timeFlip p)) : FG a (rev g) p where
  radial := by
    have he : eta 4 *ᵥ tx 0 (sp p) = tx 0 (sp p) := by
      change timeFlip _ = _
      rw [timeFlip_tx, neg_zero]
    have hr := h.radial
    rw [sp_timeFlip] at hr
    rw [rev, pull, (isSymm_eta 4).eq, ← Matrix.mulVec_mulVec, he, ← Matrix.mulVec_mulVec, hr, he]
  normalized hp := induces_rev (h.normalized (by rwa [sp_timeFlip]))

lemma cone_rev (M : Mat 4 4) :
    (Cone.ofSlice M).reverse.pull (eta 4) = Cone.ofSlice (pull M (eta 4)) := by
  refine Cone.ext rfl ?_
  funext v
  rw [Cone.ofSlice_time, bil_pull]
  change (bil M (-timeFlip v) (-timeFlip v) < 0 ∧ 0 < (-timeFlip v) 0) = _
  rw [bil_neg_neg, Pi.neg_apply, timeFlip_coord, neg_neg]
  rfl

lemma emb_rev (k : ℕ∞ω) (g : V 4 → Mat 4 4)
    (ha : 0 < a) (hs : U ⊆ ball a) (hm : MapsTo timeFlip U V') :
    (wall a (rev g)).Emb (N := flat 4)
      ⟨(wall a g).h.reverse, (wall a g).Ω, fun p => (-(mark a p).1, (mark a p).2)⟩
      k U V' timeFlip := by
  let e : V 4 ≃ₜ V 4 :=
    ⟨⟨timeFlip, timeFlip, timeFlip_timeFlip, timeFlip_timeFlip⟩,
      flipLin.continuous, flipLin.continuous⟩
  refine emb ha hs hm cd_flip e.injective e.isOpenMap hn_flip one_pos
    (fun x => ?_) (fun x => ?_) (fun q => ?_)
  · rw [jacmat_flip, one_pow, Cone.scale_one]
    exact cone_rev _
  · change omega a (timeFlip x) = _
    rw [one_mul, omega, omega, factor, factor, sp_timeFlip]
  · have he : timeFlip (edge a q) = edge a (-q.1, q.2) := by
      dsimp only [edge]
      rw [timeFlip_tx, neg_div]
    dsimp only
    rw [he, mark_edge ha, neg_neg]

/-! ## Dilation -/

lemma cd_dilate (b : ℝ) : ContDiff ℝ k (fun p : V 4 => b • p) :=
  contDiff_id.const_smul b

lemma jac_dilate (b : ℝ) (p : V 4) : jacmat (b • ·) p = b • 1 := by
  have hd : HasFDerivAt (b • ·) (b • ContinuousLinearMap.id ℝ _) p :=
    (hasFDerivAt_id p).const_smul b
  refine Matrix.ext_of_mulVec_single fun i => ?_
  rw [jacmat_mulVec, hd.fderiv, Matrix.smul_mulVec, Matrix.one_mulVec]
  rfl

lemma hn_dilate (hb : 0 < b) (p : V 4) : (jacmat (b • ·) p).det ≠ 0 := by
  rw [jac_dilate, Matrix.det_smul, Matrix.det_one, mul_one]
  exact pow_ne_zero _ hb.ne'

lemma radius_dilate (a : ℝ) (hb : 0 < b) (p : V 4) :
    a * rad (sp (b • p)) = a * b * rad (sp p) := by
  rw [sp_smul, rad_smul, abs_of_pos hb, mul_assoc]

lemma pullback_dilate (b : ℝ) (g : V 4 → Mat 4 4) :
    Coord.pullback (b • ·) g = b ^ 2 • dilate b g := by
  funext p
  rw [Coord.pullback, jac_dilate, pull_smul, pull_one, Pi.smul_apply, dilate]

lemma solution_dilate [CurvatureAPI] (hb : 0 < b) (h : Solution a k g (b • p)) :
    Solution (a * b) k (dilate b g) p := by
  have hd := cd_dilate (k := k) b
  refine ⟨⟨mul_pos h.pos hb, h.low, h.high, ?_, ?_,
    hd.continuous.continuousAt.eventually h.near_sliced⟩, fun hp => ?_⟩
  · rw [← radius_dilate a hb]; exact h.mem
  · exact (hd.continuous.continuousAt.eventually h.near_cd).mono fun q hq =>
      hq.comp q hd.contDiffAt
  · have hr := ricci_pull (f := (b • ·)) h (by rwa [radius_dilate _ hb])
      (cd_dilate b).contDiffAt (hn_dilate hb p)
    rw [pullback_dilate, Coord.ricci_smul (pow_ne_zero _ hb.ne'), Pi.smul_apply, smul_smul] at hr
    rw [phys_dilate _ hb, hr, mul_pow, mul_assoc]

lemma induces_dilate {c : ℝ} {M : Mat 4 4} (h : Induces (b • p) M c) :
    Induces p M c := by
  intro v w hv hw
  exact h v w (by rw [sp_smul, smul_dotProduct, hv, smul_zero])
    (by rw [sp_smul, smul_dotProduct, hw, smul_zero])

lemma valid_dilate [CurvatureAPI] (hb : 0 < b) (h : Valid a k g (b • p)) :
    Valid (a * b) k (dilate b g) p :=
  ⟨solution_dilate hb h.toSolution, fun hp =>
    let ⟨c, hc, he⟩ := h.boundary (by rwa [radius_dilate _ hb])
    ⟨c, hc, induces_dilate he⟩⟩

lemma fg_dilate (hb : 0 < b) (h : FG a g (b • p)) :
    FG (a * b) (dilate b g) p where
  radial := by
    apply smul_right_injective _ hb.ne'
    dsimp only
    rw [← Matrix.mulVec_smul, ← tx_smul, mul_zero, ← sp_smul, dilate, h.radial]
  normalized hp := induces_dilate (h.normalized (by rwa [radius_dilate _ hb]))

lemma cone_dilate (hb : 0 < b) (M : Mat 4 4) :
    (Cone.ofSlice M).pull (b • 1) = (Cone.ofSlice M).scale (b ^ 2) := by
  rw [← Cone.ofSlice_pull, pull_smul, pull_one, Cone.ofSlice_smul (pow_pos hb _)]
  intro v
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, mul_pos_iff_of_pos_left hb]

lemma emb_dilate (k : ℕ∞ω) (g : V 4 → Mat 4 4)
    (ha : 0 < a) (hb : 0 < b) (hs : U ⊆ ball (a * b)) (hm : MapsTo (b • ·) U V') :
    (wall (a * b) (dilate b g)).Emb (wall a g) k U V' (b • ·) := by
  refine emb (mul_pos ha hb) hs hm (cd_dilate b) (smul_right_injective _ hb.ne')
    (isOpenMap_smul₀ hb.ne') (hn_dilate hb) hb (fun x => ?_) (fun x => ?_) (fun q => ?_)
  · rw [jac_dilate]
    exact cone_dilate hb _
  · change omega a _ = _
    rw [omega, omega, factor_smul _ hb]
    field_simp
  · have he (z : ℝ) : b * (z / (a * b)) = z / a := by field_simp
    have he' : b • edge (a * b) q = edge a q := by
      rw [edge, edge, ← tx_smul, smul_smul, he, he]
    rw [he']
    exact mark_edge ha q

/-! ## Assembly -/

public theorem makeAPI [CurvatureAPI] : API where
  smooth_factor := smooth_factor
  smooth_timeFlip := cd_flip
  jacmat_timeFlip := jacmat_flip
  interior_eq _ := interior_eq
  phys_regular := phys_regular
  valid_coat := valid_coat
  einstein := einstein
  mark_edge := mark_edge
  edge_mark := edge_mark
  edge_radius := edge_radius
  edge_metric := edge_metric
  wall_face g := wall_face g
  wall_open g := wall_open g
  wall_phys g := wall_phys g
  wall_dirichlet := wall_dirichlet
  wall_good := wall_good
  solution_congr := solution_congr
  solution_rev := solution_rev
  solution_dilate := solution_dilate
  solution_shift := solution_shift
  valid_congr := valid_congr
  valid_rev := valid_rev
  valid_dilate := valid_dilate
  valid_shift := valid_shift
  fg_rev := fg_rev
  fg_dilate := fg_dilate
  fg_shift := fg_shift
  emb_rev k g := emb_rev k g
  emb_dilate k g := emb_dilate k g
  emb_shift k g := emb_shift k g

end Canvas.Chart
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Canvas.Chart.makeFreeAPI
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Canvas.Chart.makeAPI

/-! ## Twisted marking -/

section
namespace Align.Twist.Construction

open Canvas
open scoped _root_.ContDiff Real _root_.Matrix Matrix.Norms.Elementwise

sb_fix_matrix

variable {t s : Twist} {p : V 4}

lemma mono_clock (h : t.Good) : StrictMono t.clock :=
  strictMono_of_deriv_pos h.pos

lemma rad_map (h : t.Good) (p : V 4) : rad (sp (t.map p)) = rad (sp p) := by
  rw [sp_map]
  apply (sq_eq_sq₀ (rad_nonneg _) (rad_nonneg _)).mp
  rw [rad_sq, rad_sq, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.mulVec_mulVec, h.ortho, Matrix.one_mulVec]

lemma smooth_map (h : t.Good) : ContDiff ℝ ∞ t.map := by
  have hd : ContDiff ℝ ∞ (fun p : V 4 => p 0) := contDiff_apply ℝ ℝ _
  exact (h.smooth_clock.comp hd).tx ((h.smooth_rot.comp hd).matrix_mulVec contDiff_sp)

lemma mark_time (h : t.Good) (hp : rad (sp p) = π / 2) :
    (t.mark p).1 = t.clock (p 0) := by
  have he := congrFun (Chart.edge_mark one_pos (p := t.map p) (by rw [one_mul, rad_map h, hp])) 0
  rw [edge, tx_zero, div_one] at he
  exact he

lemma good_ident : ident.Good where
  smooth_clock := contDiff_id
  smooth_rot := contDiff_const
  bijective := Function.bijective_id
  pos x := by simp [ident]
  ortho x := by simp [ident]

lemma diff_clock (h : t.Good) : Differentiable ℝ t.clock :=
  h.smooth_clock.differentiable (by decide)

lemma good_comp (ht : t.Good) (hs : s.Good) : (t.comp s).Good where
  smooth_clock := ht.smooth_clock.comp hs.smooth_clock
  smooth_rot := (ht.smooth_rot.comp hs.smooth_clock).matrix_mul hs.smooth_rot
  bijective := ht.bijective.comp hs.bijective
  pos x := by
    dsimp only [comp]
    rw [deriv_comp x (diff_clock ht _) (diff_clock hs _)]
    exact mul_pos (ht.pos _) (hs.pos _)
  ortho x := by
    dsimp only [comp]
    rw [Matrix.transpose_mul, mul_assoc, ← mul_assoc (t.rot _)ᵀ, ht.ortho, one_mul, hs.ortho]

lemma left_inv (h : t.Good) (x : ℝ) : Function.invFun t.clock (t.clock x) = x :=
  Function.leftInverse_invFun h.bijective.1 _

lemma right_inv (h : t.Good) (x : ℝ) : t.clock (Function.invFun t.clock x) = x :=
  Function.rightInverse_invFun h.bijective.2 _

lemma good_inv (h : t.Good) : t.inv.Good := by
  let e := ((mono_clock h).orderIsoOfSurjective _ h.bijective.2).toHomeomorph
  have he : t.inv.clock = e.symm := funext fun x => e.injective ((right_inv h x).trans
    (e.apply_symm_apply _).symm)
  have hd : ContDiff ℝ ∞ t.inv.clock := he.symm ▸ e.contDiff_symm_deriv
    (fun x => (h.pos x).ne') (fun x => (diff_clock h x).hasDerivAt) h.smooth_clock
  refine ⟨hd, (h.smooth_rot.comp hd).matrix_transpose, he.symm ▸ e.symm.bijective, fun x => ?_,
    fun x => ?_⟩
  · have hr : t.clock ∘ t.inv.clock = id := funext (right_inv h)
    apply (mul_pos_iff_of_pos_left (h.pos (t.inv.clock x))).mp
    rw [← deriv_comp _ (diff_clock h _) (hd.differentiable (by decide) _), hr, deriv_id]
    exact one_pos
  · dsimp only [inv]
    rw [Matrix.transpose_transpose]
    exact mul_eq_one_comm.mp (h.ortho _)

lemma inv_comp (h : t.Good) : t.inv.comp t = ident := by
  dsimp only [comp, inv, ident]
  refine congrArg₂ Twist.mk (funext (left_inv h)) (funext fun x => ?_)
  rw [left_inv h, h.ortho]

lemma comp_inv (h : t.Good) : t.comp t.inv = ident := by
  dsimp only [comp, inv, ident]
  exact congrArg₂ Twist.mk (funext (right_inv h)) (funext fun _ => mul_eq_one_comm.mp (h.ortho _))

lemma map_inv (h : t.Good) (x : V 4) : t.map (t.inv.map x) = x := by
  change (t.map ∘ t.inv.map) x = x
  rw [← comp_map, comp_inv h, ident_map, id_eq]

lemma inv_map (h : t.Good) (x : V 4) : t.inv.map (t.map x) = x := by
  change (t.inv.map ∘ t.map) x = x
  rw [← comp_map, inv_comp h, ident_map, id_eq]

variable {g : V 4 → Mat 4 4}

lemma match_zero (h : t.Aligned g) (hp : rad (sp p) = π / 2) :
    g p = pull (emptyMetric (t.map p)) (jac (flat 4) (flat 4) t.map p) := by
  have hb := norm_le_jnorm 2 (g - Coord.pullback t.map emptyMetric) p
  rw [h.match_jet p hp, norm_le_zero_iff, Pi.sub_apply, sub_eq_zero,
    Coord.pullback, jacmat_eq_jac] at hb
  exact hb

lemma cd_map (h : t.Good) : Cd (flat 4) (flat 4) ∞ t.map :=
  (cd_iff_contDiff (flat 4) (flat 4)).mpr (smooth_map h)

def twisted (t : Twist) : cyl → V 4 := t.inv.map ∘ edge 1

lemma twisted_cd (h : t.Good) : Cd cyl (flat 4) ∞ (twisted t) :=
  (cd_map (good_inv h)).comp (Chart.edge_cd 1)

lemma twisted_rad (h : t.Good) (q : cyl) : rad (sp (twisted t q)) = π / 2 := by
  rw [twisted, Function.comp_apply, rad_map (good_inv h)]
  simpa only [one_mul] using Chart.edge_radius one_pos q

lemma twisted_eq (h : t.Good) (q : cyl) : t.map (twisted t q) = edge 1 q := map_inv h _

lemma twisted_jac (h : t.Good) (q : cyl) :
    jac (flat 4) (flat 4) t.map (twisted t q) * jac cyl (flat 4) (twisted t) q =
      jac cyl (flat 4) (edge 1) q := by
  have he : t.map ∘ twisted t = edge 1 := funext (twisted_eq h)
  rw [← jac_comp q ((cd_map h _).of_le (by decide)) ((twisted_cd h _).of_le (by decide)), he]

lemma time_jac (h : t.Good) (x v : V 4) :
    (jac (flat 4) (flat 4) t.map x *ᵥ v) 0 = deriv t.clock (x 0) * v 0 := by
  rw [jac_flat_mulVec]
  calc
    _ = fderiv ℝ (fun y => t.map y 0) x v := by
      rw [fderiv_apply ((smooth_map h).differentiable (by decide) _)]
      rfl
    _ = _ := by
      let L : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
      change fderiv ℝ (t.clock ∘ L) x v = _
      rw [fderiv_comp _ (diff_clock h _) L.differentiableAt, L.fderiv,
        ContinuousLinearMap.comp_apply, show L v = v 0 • (1 : ℝ) by rw [smul_eq_mul, mul_one]; rfl,
        map_smul, fderiv_apply_one_eq_deriv, smul_eq_mul, mul_comm]
      rfl

lemma edge_ok [EmptyAPI] (h : t.Aligned g) (U : Set (V 4)) :
    Chart.Edge 1 ∞ U (Lor.ofSlice g) t.mark (twisted t) where
  cd := twisted_cd h.toGood
  radius q := by rw [one_mul, twisted_rad h.toGood]
  right q := by
    rw [Twist.mark, Function.comp_apply, twisted_eq h.toGood, Chart.mark_edge one_pos]
  left p hp := by
    have hp' : 1 * rad (sp (t.map p)) = π / 2 := by rwa [rad_map h.toGood]
    rw [Twist.mark, Function.comp_apply, twisted, Function.comp_apply, Chart.edge_mark one_pos hp',
      inv_map h.toGood]
  conformal q _ := by
    have he := (Chart.edge_metric one_pos emptyMetric q 1).mp
      ((EmptyAPI.fg _).normalized (Chart.edge_radius one_pos q))
    rw [one_pow, div_one] at he
    refine ⟨1, one_pos, ?_⟩
    change pull (g _) _ = _
    rw [match_zero h (twisted_rad h.toGood q), twisted_eq h.toGood, ← pull_mul,
      twisted_jac h.toGood]
    exact he
  time q _ := by
    have ht : (Lor.ofSlice emptyMetric).time (edge 1 q) (tx 1 0) :=
      Chart.slice_time (EmptyAPI.fg _).boundary (Chart.edge_radius one_pos q)
    have hv : jac (flat 4) (flat 4) t.map (twisted t q) *ᵥ
        (jac cyl (flat 4) (twisted t) q *ᵥ Pi.single 0 1) = tx 1 0 := by
      rw [Matrix.mulVec_mulVec, twisted_jac h.toGood, Chart.edge_jac_time, div_one]
    constructor
    · rw [match_zero h (twisted_rad h.toGood q), twisted_eq h.toGood, bil_pull, hv]
      exact ht.1
    · apply (mul_pos_iff_of_pos_left (h.pos ((twisted t q) 0))).mp
      rw [← time_jac h.toGood, hv, tx_zero]
      exact one_pos

public theorem makeTwistAPI [EmptyAPI] : Twist.API where
  strictMono_clock := mono_clock
  rad_map := rad_map
  smooth_map := smooth_map
  mark_time h := mark_time h
  good_ident := good_ident
  good_comp := good_comp
  good_inv := good_inv
  inv_comp := inv_comp
  comp_inv := comp_inv
  wall_good ht ho hg :=
    Chart.good_of_edge one_pos (by decide) le_rfl ho hg (edge_ok ht _)

end Align.Twist.Construction
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Align.Twist.Construction.makeTwistAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
