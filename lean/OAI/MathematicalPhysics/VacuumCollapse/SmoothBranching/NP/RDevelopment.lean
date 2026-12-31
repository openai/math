module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.RSamples
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Development into a flat comparison geometry

Using parallel tractor frames along rays, develop the null cone into a
tractor vector space. The generators lie in fixed totally null planes.
Their images will give a canonical round marking based at the vertex.

On the whole cone even the transverse coframe vectors are as in the flat
comparison, by the radial curvature identity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP

open scoped VacuumCollapse.Extensions.Matrix

sb_fix_matrix
set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions

open Cartan _root_.Filter _root_.Set News G
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

local notation "interval" => Icc (0 : ℝ) 1
variable {A : Conn} {I : V 4 → V 6} {P : V 4 → Mat 6 6} {x : V 4}

/-! ### Geometry -/

lemma closure_vac [GeometryAPI] (ha : Regular A ∞ x)
    (hi : ContDiffAt ℝ ∞ I x) (hv : x ∈ vacClosure A I 0) :
    Vac A I 0 x ∧ ∀ i j, F A x i j *ᵥ I x = 0 := by
  have h : x ∈ closure (interior {y | Vac A I 0 y}) :=
    closure_mono (interior_mono (fun _ e => e.2)) hv
  have k := vac_boundary (ha.of_le (by decide)) (hi.of_le (by decide)) h
  exact ⟨k.1, k.2.2.2.2⟩

lemma closure_ym [YMAPI] (ha : Regular A ∞ x)
    (hi : ContDiffAt ℝ ∞ I x) (hv : x ∈ vacClosure A I 0) :
    ym A x = 0 := by
  apply YMAPI.ym_vanish (I := I) (ha.of_le (by decide))
  have t := (hi.of_le (show 2 ≤ (∞ : ℕ∞ω) by decide)).eventually (by decide)
  unfold vacClosure at hv
  rw [mem_closure_iff_frequently] at hv ⊢
  refine (hv.and_eventually t).mono (fun y h => mem_interior_iff_mem_nhds.mpr ?_)
  filter_upwards [mem_interior_iff_mem_nhds.mp h.1, h.2.eventually (by decide)] with z hz hi
  exact ⟨hz.2.normal, hi, hz.2.parallel, by rw [pair_X_right]; exact hz.1⟩

def position (P : V 4 → Mat 6 6) (x : V 4) := P x *ᵥ X

structure Developed (A : Conn) (I : V 4 → V 6) (P : V 4 → Mat 6 6) : Prop where
  transport : ∃ S, Parallel S A P ∧ scri ⊆ S
  cdI {x : V 4} : x ∈ scri → ContDiffAt ℝ ∞ I x
  vacuum {x : V 4} : x ∈ scri → Vac A I 0 x
  FI {x : V 4} : x ∈ scri → ∀ i j, F A x i j *ᵥ I x = 0
  closure {x : V 4} : x ∈ scri → x ∈ vacClosure A I 0
  sliced {x : V 4} : x ∈ scri → Sliced (metric (A x))
  zero {x : V 4} : x ∈ scri → omegaOf I x = 0
  simple {x : V 4} : x ∈ scri → x ≠ 0 → fderiv ℝ (omegaOf I) x ≠ 0
  ruled {x : V 4} : x ∈ scri → bil (metric (A x)) x x = 0
  tip : ∃ c : ℝ, 0 < c ∧ I 0 = c • X ∧ position P 0 = c⁻¹ • X
  normalized (v) : P 0 *ᵥ evalOne (e (A 0)) v = ofMiddle v

def incl : V 4 →L[ℝ] V 6 :=
  LinearMap.toContinuousLinearMap ⟨⟨ofMiddle, ofMiddle_add⟩, ofMiddle_smul⟩

lemma initial_map (f : Fiber) (hf : Good f) (hg : metric f = eta 4)
    {c : ℝ} (hc : c ≠ 0) :
    ∃ H, IsOrtho H ∧ H *ᵥ X = c⁻¹ • X ∧
      ∀ v, H *ᵥ evalOne (e f) v = ofMiddle v := by
  have b := basis_frameMid (m := 1) (by simp)
  have k : Cartan.IsBasis (c⁻¹ • X) (frameMid 1) (c • Y₀) := by
    refine ⟨⟨?_, ?_, b.det⟩, ?_, ?_, ?_⟩
    · rw [pair_smul_left, pair_smul_right, b.null, mul_zero, mul_zero]
    · intro i; rw [pair_smul_left, b.orth, mul_zero]
    · rw [pair_smul_left, pair_smul_right, b.unit, mul_one, inv_mul_cancel₀ hc]
    · rw [pair_smul_left, pair_smul_right, b.null_y, mul_zero, mul_zero]
    · intro i; rw [pair_smul_left, b.orth_y, mul_zero]
  refine ⟨_, hf.basis.byBasis_ortho k (by rw [gram_frameMid, pull_one]; exact hg.symm),
    hf.basis.byBasis_ξ .., fun v => ?_⟩
  simp only [evalOne, Matrix.mulVec_sum, Matrix.mulVec_smul, hf.basis.byBasis_frame]
  change ∑ i, v i • incl ((1:Mat 4 4).col i) = incl v
  simp only [← map_smul, ← map_sum]
  congr 1
  ext j
  simp [Matrix.col, Matrix.one_apply]

lemma develop [GeometryAPI] {S : Set (V 4)}
    (ho : IsOpen S) (hs : scri ⊆ S) (ha : ∀ x ∈ S, Regular A ∞ x)
    (hi : ∀ x ∈ scri, ContDiffAt ℝ ∞ I x)
    (hv : ∀ x ∈ scri, x ∈ vacClosure A I 0)
    (hm : ∀ x ∈ scri, Sliced (metric (A x)))
    (hz : ∀ x ∈ scri, omegaOf I x = 0)
    (hd : ∀ x ∈ scri, x ≠ 0 → fderiv ℝ (omegaOf I) x ≠ 0)
    (hr : ∀ x ∈ scri, bil (metric (A x)) x x = 0)
    (hg : metric (A 0) = eta 4)
    (ht : ∃ c : ℝ, 0 < c ∧ I 0 = c • X) :
    ∃ P, Developed A I P := by
  obtain ⟨c, hc, e⟩ := ht
  have h0 := hs Face.apex
  obtain ⟨H, hh, hX, hE⟩ := initial_map _ (ha 0 h0).good hg hc.ne'
  obtain ⟨D, P, hp, h, hsub⟩ := parallel_exists ho ha h0 hh
  have k x hx := closure_vac (ha _ (hs hx)) (hi x hx) (hv x hx)
  subst H
  exact ⟨P, ⟨D, hp, fun x hx => hsub x (fun _ t => hs (Face.smul hx t))⟩, fun hx => hi _ hx,
    fun hx => (k _ hx).1, fun hx => (k _ hx).2, fun hx => hv _ hx, fun hx => hm _ hx,
    fun hx => hz _ hx, fun hx => hd _ hx, fun hx => hr _ hx, ⟨c, hc, e, hX⟩, hE⟩

lemma Rig.Good.developed [GeometryAPI] {r : Rig} (hr : r.Good) :
    ∃ P, Developed r.A0 r.I0 P := by
  have s := hr.lower.trans hr.sub
  refine develop hr.isOpen s hr.regular (fun _ h => hr.cd_I0 _ (s h)) ?_
    (fun _ h => hr.sliced _ (s h)) hr.zero hr.dΩ hr.ruled hr.g_tip hr.I_tip
  intro x h
  have d := hr.dense _ (s h)
  rw [vacClosure]
  rw [mem_closure_iff_frequently] at d ⊢
  refine (d.and_eventually (hr.isOpen.eventually_mem (s h))).mono (fun y hy => ?_)
  have hc : ContinuousAt r.Ω0 y :=
    (continuousAt_pi.mp (hr.cd_I0 _ hy.2).continuousAt) 0
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [hc.eventually_ne hy.1, hr.isOpen.mem_nhds hy.2] with z h1 h2
  exact ⟨h1, hr.normal z h2, hr.parallel z h2, hr.null z h2⟩

namespace Developed

variable (d : Developed A I P)
include d

def dom (d : Developed A I P) := d.transport.choose

lemma par : Parallel d.dom A P := d.transport.choose_spec.1

lemma mem (hx : x ∈ scri) : x ∈ d.dom := d.transport.choose_spec.2 hx

lemma reg (hx : x ∈ scri) : Regular A ∞ x := d.par.regular (d.mem hx)

lemma good (hx : x ∈ scri) : Good (A x) := (d.reg hx).good

lemma cd (hx : x ∈ scri) : ContDiffAt ℝ ∞ P x := d.par.cd (d.mem hx)

lemma ortho (hx : x ∈ scri) : IsOrtho (P x) := d.par.ortho (d.mem hx)

lemma K_eq (hx : x ∈ scri) : K A x = 0 := (d.vacuum hx).normal.1

lemma diffI (hx : x ∈ scri) : DifferentiableAt ℝ I x :=
  (d.cdI hx).differentiableAt (by simp)

lemma scale (hx : x ∈ scri) (v) :
    fderiv ℝ (omegaOf I) x v = pair (I x) (evalOne (e (A x)) v) :=
  scale_deriv (d.good hx) (d.diffI hx) (d.vacuum hx).parallel v

lemma ym_zero [YMAPI] (hx : x ∈ scri) : ym A x = 0 :=
  closure_ym (d.reg hx) (d.cdI hx) (d.closure hx)

lemma radial (hx : x ∈ scri) (hn : x ≠ 0) :
    ∃ a : ℝ, a ≠ 0 ∧ Coord.gradUp (toMetric A) (omegaOf I) x = a • x := by
  have e := Face.grad_radial hx hn (d.good hx) (d.sliced hx) (d.diffI hx)
    (d.vacuum hx).parallel (d.vacuum hx).normEq (fun _ => d.zero) (d.ruled hx)
  refine ⟨_, fun he => d.simple hx hn ?_, e⟩
  ext v
  rw [← Face.raise (d.good hx).det, e, he, zero_smul, bil_zero_right]
  rfl

lemma decomp (hx : x ∈ scri) (hn : x ≠ 0) :
    ∃ a b : ℝ, a ≠ 0 ∧ I x = b • X + a • evalOne (e (A x)) x := by
  obtain ⟨a, h, e⟩ := d.radial hx hn
  have k := parallel_decomp (d.good hx) (d.diffI hx) (d.vacuum hx).parallel
  rw [e, evalOne_smul, d.zero hx, zero_smul, zero_add] at k
  exact ⟨a, _, h, k⟩

lemma F_tip [GeometryAPI] : F A 0 = 0 := by
  obtain ⟨_, hc, e, _⟩ := d.tip
  have h := Face.apex
  exact apex_F ((d.reg h).of_le (by decide)) ((d.cdI h).of_le (by decide)) (d.closure h) hc.ne' e

lemma F_shape [GeometryAPI] (hx : x ∈ scri) (i j) :
    ∃ u, pair X u = 0 ∧ F A x i j = wedge X u := by
  let γ (t : ℝ) := t • x
  have g (t) : HasDerivAt γ x t := by simpa using (hasDerivAt_id' t).smul_const x
  have s t (ht : t ∈ interval) : γ t ∈ scri := Face.smul hx ht
  obtain ⟨_, hc, e, _⟩ := d.tip
  rw [show x = γ 1 from (one_smul ℝ x).symm]
  refine (generator_F zero_le_one
    (fun t ht => (d.reg (s t ht)).of_le (by decide))
    (fun t ht => (d.cdI (s t ht)).of_le (by decide))
    (fun t ht => d.closure (s t ht)) hc.ne' (by simpa [γ] using e)
    (fun _ _ => contDiffAt_id.smul contDiffAt_const)
    (fun t ht => d.zero (s t ht)) ?_).2 i j
  intro t ht
  rw [(g t).deriv]
  by_cases hn : x = 0
  · exact ⟨0, by rw [zero_smul]; exact hn⟩
  obtain ⟨a, ha, h⟩ := d.radial (s t (Ioc_subset_Icc_self ht)) (smul_ne_zero ht.1.ne' hn)
  exact ⟨(a*t)⁻¹, by rw [h]; unfold γ; rw [smul_smul a, inv_smul_smul₀ (mul_ne_zero ha ht.1.ne')]⟩

/-! ### Shape along rays -/

lemma cd_position (hx : x ∈ scri) : ContDiffAt ℝ ∞ (position P) x :=
  (d.cd hx).matrix_mulVec contDiffAt_const

lemma PI (hx : x ∈ scri) : P x *ᵥ I x = X := by
  have k := d.par.const (d.mem hx) (fun _ t => d.diffI (Face.smul hx t)) (by
    intro t ht
    rw [(d.vacuum (Face.smul hx (Ioc_subset_Icc_self ht))).parallel]
    simp [evalOne])
  obtain ⟨_, hc, e, f⟩ := d.tip
  rw [k, e, Matrix.mulVec_smul, ← position, f, smul_inv_smul₀ hc.ne']

lemma top_zero (hx : x ∈ scri) : position P x 0 = 0 := by
  rw [← pair_X_left (position P x), ← d.PI hx, position]
  rw [(d.ortho hx).pair_map, pair_X_right]
  exact d.zero hx

end Developed

def alpha (P : V 4 → Mat 6 6) (x : V 4) := position P x 1
def beta (P : V 4 → Mat 6 6) (x : V 4) := middle (position P x) 0

namespace Developed
variable (d : Developed A I P)
include d

lemma middle_tip : middle (position P 0) = 0 := by
  obtain ⟨_, _, _, e⟩ := d.tip
  rw [e, middle_smul, middle_X, smul_zero]

lemma beta_ne (hx : x ∈ scri) (hn : x ≠ 0) : beta P x ≠ 0 := by
  intro hb
  have e := (d.ortho hx).pair_map X X
  rw [← position, pair_X_left, X_zero, pair_slots, d.top_zero hx,
    zero_mul, mul_zero, zero_add, zero_add] at e
  have z := (sliced_eta 4).spacelikeTime _ e.le hb
  have r : position P x = alpha P x • X := by
    apply slots_ext
    · simp [d.top_zero hx]
    · simp [alpha]
    · rw [z, middle_smul, middle_X, smul_zero]
  have k : X = alpha P x • I x := d.par.inj (d.mem hx)
    (by rw [Matrix.mulVec_smul, d.PI hx]; exact r)
  have ha : alpha P x ≠ 0 := by
    intro h
    rw [h, zero_smul] at k
    exact one_ne_zero ((X_one.symm).trans (congrFun k 1))
  apply d.simple hx hn
  ext v
  rw [d.scale hx]
  apply (mul_eq_zero.mp ?_).resolve_left ha
  rw [← pair_smul_left, ← k, (d.good hx).frame.eval]

-- The normalized middle component has zero ray derivative, by
-- I lying in the span of position and its derivative.

lemma shape (hx : x ∈ scri) (hn : x ≠ 0) :
    0 < beta P x ∧ middle (position P x) = beta P x • ((x 0)⁻¹ • x) := by
  let y (t : ℝ) := middle (position P (t • x))
  let v (t : ℝ) := P (t • x) *ᵥ evalOne (e (A (t • x))) x
  have dy t (ht : t ∈ interval) : HasDerivAt y (middle (v t)) t := by
    have k := (d.par.deriv (d.mem hx) ht).matrix_mulVec (hasDerivAt_const t X)
    rw [Matrix.mulVec_zero, add_zero, ← Matrix.mulVec_mulVec, ← evalOne_e] at k
    exact hasDerivAt_pi.mpr (fun i => hasDerivAt_pi.mp k i.succ.succ)
  have tip : HasDerivAt y x 0 := by
    simpa only [v, zero_smul, d.normalized, middle_ofMiddle] using dy 0 (by simp)
  have l := tip.tendsto_slope_zero_right
  have z : y 0 = 0 := by simp only [y, zero_smul, d.middle_tip]
  simp only [zero_add, z, sub_zero] at l
  have l' i : Tendsto (fun t => t⁻¹ * y t i) (𝓝[>] 0) (𝓝 (x i)) := tendsto_pi_nhds.mp l i
  have xp := Face.pos hx hn
  have nz t (ht : t ∈ Ioc (0 : ℝ) 1) : y t 0 ≠ 0 :=
    d.beta_ne (Face.smul hx (Ioc_subset_Icc_self ht)) (smul_ne_zero ht.1.ne' hn)

  have dyi t (ht : t ∈ Ioc (0 : ℝ) 1) i :=
    hasDerivAt_pi.mp (dy t (Ioc_subset_Icc_self ht)) i
  have nh := Ioc_mem_nhdsGT (zero_lt_one' ℝ)
  have last : (1 : ℝ) ∈ Ioc 0 1 := ⟨zero_lt_one, le_rfl⟩
  rw [show middle (position P x) = y 1 by simp [y], show beta P x = y 1 0 by simp [y, beta]]
  constructor
  · obtain ⟨t, ht, h⟩ := ((eventually_mem_set.mpr nh).and
      ((l' 0).eventually (lt_mem_nhds xp))).exists
    by_contra! bad
    obtain ⟨s, hs, k⟩ := isPreconnected_Ioc.intermediate_value₂ last ht
      (fun s hs => (dyi s hs 0).continuousAt.continuousWithinAt) continuousOn_const bad
      (pos_of_mul_pos_right h (inv_pos.mpr ht.1).le).le
    exact nz s hs k
  ext i
  have q t (ht : t ∈ Ioc (0 : ℝ) 1) : HasDerivAt (fun s => y s i / y s 0) 0 t := by
    refine ((dyi t ht i).div (dyi t ht 0) (nz t ht)).congr_deriv ?_
    have s := Face.smul hx (Ioc_subset_Icc_self ht)
    obtain ⟨a, b, ha, e⟩ := d.decomp s (smul_ne_zero ht.1.ne' hn)
    have k := d.PI s
    rw [e, evalOne_smul, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul] at k
    have r := congrArg middle k
    simp only [middle_add, middle_smul, middle_X] at r
    change b • y t + a • t • middle (v t) = 0 at r
    have w j : b * y t j + a * (t * middle (v t) j) = 0 := congrFun r j
    rw [div_eq_zero_iff]
    left
    apply mul_left_cancel₀ (mul_ne_zero ha ht.1.ne')
    linear_combination y t 0 * w i - y t i * w 0
  have h : x i / x 0 = y 1 i / y 1 0 := by
    refine tendsto_nhds_unique ((l' i).div (l' 0) xp.ne') (tendsto_const_nhds.congr' ?_)
    filter_upwards [nh] with t ht
    rw [Pi.div_apply, mul_div_mul_left _ _ (inv_ne_zero ht.1.ne')]
    exact constant_of_has_deriv_right_zero
      (fun s hs => (q s ⟨ht.1.trans_le hs.1, hs.2⟩).continuousAt.continuousWithinAt)
      (fun s hs => (q s ⟨ht.1.trans_le hs.1, hs.2.le⟩).hasDerivWithinAt)
      1 ⟨ht.2, le_rfl⟩
  simp only [Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul, h, mul_div_cancel₀ _ (nz 1 last)]

lemma position_eq (hx : x ∈ scri) (hn : x ≠ 0) :
    position P x = alpha P x • X + beta P x • ofMiddle ((x 0)⁻¹ • x) := by
  apply slots_ext
  · simp [d.top_zero hx]
  · simp [alpha]
  · rw [(d.shape hx hn).2, middle_add, middle_smul, middle_smul,
      middle_X, middle_ofMiddle, smul_zero, zero_add]

lemma plane (hx : x ∈ scri) {t : ℝ} (ht : t ∈ Ioc 0 1) :
    ∃ a b : ℝ, position P x = a • X + b • position P (t • x) := by
  rcases eq_or_ne x 0 with rfl | hn
  · exact ⟨0, 1, by simp⟩
  have s := Face.smul hx (Ioc_subset_Icc_self ht)
  have sn := smul_ne_zero ht.1.ne' hn
  let b := beta P x / beta P (t • x)
  refine ⟨alpha P x - b * alpha P (t • x), b, ?_⟩
  rw [d.position_eq hx hn, d.position_eq s sn, Pi.smul_apply, smul_eq_mul,
    mul_inv_rev, ← smul_smul, inv_smul_smul₀ ht.1.ne', smul_add, smul_smul b, smul_smul b,
    show b * beta P (t • x) = beta P x from div_mul_cancel₀ _ (d.beta_ne s sn), sub_smul]
  abel

/-! ### Radial curvature identity for the coframe -/

/-- Another solution with the same radial component and curvature
annihilations has identical coframe on the cone, including transverse
slots. -/
lemma same_e {B : Conn}
    (db : ∀ y ∈ scri, DifferentiableAt ℝ B y)
    (hr : ∀ y ∈ scri, (fun z => evalOne (A z) z) =ᶠ[𝓝 y] (fun z => evalOne (B z) z))
    (hf : ∀ y ∈ scri, K B y = 0 ∧ ∀ i j, F B y i j *ᵥ I y = 0)
    (hx : x ∈ scri) :
    e (A x) = e (B x) := by
  funext i
  apply d.par.agree (d.mem hx) (fun _ h => db _ (Face.smul hx h))
    (fun _ h => hr _ (Face.smul hx h))
  intro t ht j i
  have s := Face.smul hx (Ioc_subset_Icc_self ht)
  obtain ⟨a, b, e⟩ := d.plane hx ht
  have k : position P x = P (t • x) *ᵥ (a • I (t • x) + b • X) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, d.PI s]
    exact e
  rw [← position, k, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mul_assoc,
    mat_inv_mul (d.ortho s).det_ne, mul_one,
    Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    Matrix.sub_mulVec, Matrix.sub_mulVec, d.FI s, (hf _ s).2, ← K, ← K, d.K_eq s, (hf _ s).1]
  simp

lemma pure_e (hx : x ∈ scri) : e (pureConn P x) = e (A x) := by
  symm
  refine d.same_e (fun _ hy => (d.par.pure_cd (d.mem hy)).differentiableAt (by simp))
    (fun _ hy => ?_) (fun _ hy => ?_) hx
  · filter_upwards [d.par.open'.mem_nhds (d.mem hy)] with _ h using d.par.pure_radial h
  · unfold K; rw [d.par.pure_F (d.mem hy)]
    simp; rfl

lemma pure_regular (hx : x ∈ scri) : Regular (pureConn P) ∞ x :=
  d.par.pure_regular (d.mem hx) (d.pure_e hx).symm

lemma fderiv_position (hx : x ∈ scri) (v : V 4) :
    fderiv ℝ (position P) x v = P x *ᵥ evalOne (e (A x)) v := by
  unfold position
  rw [isBoundedBilinearMap_matrix_mulVec.fderiv_comp_apply
      (d.par.diff (d.mem hx)) (differentiableAt_const X),
    fderiv_const_apply, zero_apply, Matrix.mulVec_zero, add_zero, d.par.pure_eval (d.mem hx),
    ← Matrix.mulVec_mulVec, ← evalOne_e, d.pure_e hx]

lemma fderiv_position_tip (v : V 4) :
    fderiv ℝ (position P) 0 v = ofMiddle v :=
  (d.fderiv_position Face.apex v).trans (d.normalized v)

end Developed

/-! ### Canonical time and angular scale -/

abbrev markTime (P : V 4 → Mat 6 6) (x : V 4) := alpha P x / beta P x
abbrev markWeight (P : V 4 → Mat 6 6) (x : V 4) := (beta P x)⁻¹

namespace Face

/-- The point `x` (off the vertex) has direction `n`. -/
structure Along (x : V 4) (n : V 3) : Prop where
  mem : x ∈ scri
  ne : x ≠ 0
  dir : sp x = x 0 • n

lemma Along.norm {n} (h : Along x n) : (x 0)⁻¹ • x = tx 1 n := by
  calc
    _ = (x 0)⁻¹ • tx (x 0) (sp x) := by rw [tx_sp]
    _ = _ := by
      have nz := (pos h.mem h.ne).ne'
      rw [← tx_smul, h.dir, inv_smul_smul₀ nz, inv_mul_cancel₀ nz]

lemma along {t} (ht : t ∈ Ioo 0 topTime) {n} (hn : n ∈ sky) :
    Along (tx t (t • n)) n :=
  ⟨⟨by rw [sp_tx, rad_smul, show rad n = 1 from hn, mul_one, abs_of_pos ht.1]; rfl,
    ht.2⟩, fun h => ht.1.ne' (congrFun h 0), sp_tx ..⟩

end Face

namespace Developed
open Face

variable (d : Developed A I P)
include d

lemma cd_alpha (hx : x ∈ scri) : ContDiffAt ℝ ∞ (alpha P) x :=
  contDiffAt_pi.mp (d.cd_position hx) _

lemma cd_beta (hx : x ∈ scri) : ContDiffAt ℝ ∞ (beta P) x :=
  contDiffAt_pi.mp (d.cd_position hx) _

lemma cd_markWeight (hx : x ∈ scri) (hn : x ≠ 0) : ContDiffAt ℝ ∞ (markWeight P) x :=
  (d.cd_beta hx).inv (d.beta_ne hx hn)

lemma cd_markTime (hx : x ∈ scri) (hn : x ≠ 0) : ContDiffAt ℝ ∞ (markTime P) x :=
  (d.cd_alpha hx).div (d.cd_beta hx) (d.beta_ne hx hn)

lemma markWeight_pos (hx : x ∈ scri) (hn : x ≠ 0) : 0 < markWeight P x :=
  inv_pos.mpr (d.shape hx hn).1

lemma map_markWeight {n} (hx : Along x n) :
    markWeight P x • position P x = markTime P x • X + incl (tx 1 n) := by
  rw [d.position_eq hx.mem hx.ne, hx.norm]
  rw [markWeight, smul_add, inv_smul_smul₀ (d.beta_ne hx.mem hx.ne), smul_smul, ← div_eq_inv_mul]
  rfl

/-- Tangent pairs (on cone, on sky). -/
def Tangent (x v : V 4) (b : V 3) : Prop :=
  ∃ (z : ℝ → V 4) (n : ℝ → V 3) (t : ℝ), z t = x ∧
    HasDerivAt z v t ∧ HasDerivAt n b t ∧ ∀ᶠ t in 𝓝 t, Along (z t) (n t)

variable {v w : V 4} {a b : V 3}

omit d in
lemma Tangent.face (h : Tangent x v a) : x ∈ scri ∧ x ≠ 0 := by
  rcases h with ⟨_, _, _, rfl, _, _, h⟩
  exact ⟨h.self_of_nhds.mem, h.self_of_nhds.ne⟩

-- The differential of position, in the round scale. This one
-- formula gives the angular metric and affine parameter law.

lemma map_tangent (h : Tangent x v a) :
    P x *ᵥ (markWeight P x • evalOne (e (A x)) v + fderiv ℝ (markWeight P) x v • X) =
      fderiv ℝ (markTime P) x v • X + incl (tx 0 a) := by
  obtain ⟨hx, hne⟩ := h.face
  obtain ⟨z, n, t, rfl, hz, hn, h⟩ := h
  have dw := ((d.cd_markWeight hx hne).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt _ hz
  have du := ((d.cd_markTime hx hne).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt _ hz
  have dz := ((d.cd_position hx).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt _ hz
  have da := incl.hasFDerivAt.comp_hasDerivAt _ ((hasDerivAt_const t 1).tx hn)
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, ← d.fderiv_position hx]
  exact (dw.smul dz).unique (((du.smul_const X).add da).congr_of_eventuallyEq
    (h.mono fun _ hy => d.map_markWeight hy))

lemma metric_tangent (h : Tangent x v a) (k : Tangent x w b) :
    markWeight P x ^ 2 * bil (metric (A x)) v w = a ⬝ᵥ b := by
  have hx := h.face.1
  have r := congrArg₂ pair (d.map_tangent h) (d.map_tangent k)
  have f := (d.good hx).frame
  have s y : pair (evalOne (e (A x)) y) X = 0 := by rw [Cartan.pair_comm, f.eval]
  rw [(d.ortho hx).pair_map] at r
  simp only [pair_add_left, pair_add_right, pair_smul_left, pair_smul_right, s,
    f.eval, f.null, pair_evalOne, mul_zero, zero_add, add_zero] at r
  simp only [show ⇑incl = ofMiddle from rfl, pair_X_left, pair_X_right, pair_ofMiddle_left,
    middle_ofMiddle, bil_eta_tx] at r
  rw [sq, mul_assoc]
  simpa [metric] using r

lemma gradient (h : Tangent x v 0) (w) :
    markWeight P x * bil (metric (A x)) v w =
      fderiv ℝ (markTime P) x v * fderiv ℝ (omegaOf I) x w := by
  have hx := h.face.1
  have e : _ = fderiv ℝ (markTime P) x v • I x :=
    d.par.inj (d.mem hx) ((d.map_tangent h).trans (by
      rw [Matrix.mulVec_smul, d.PI hx, tx_zero_zero, map_zero, add_zero]))
  rw [d.scale hx, ← pair_smul_left, ← e, pair_add_left, pair_smul_left, pair_smul_left,
    (d.good hx).frame.eval, mul_zero, add_zero, pair_evalOne]
  rfl

lemma markTime_ne (h : Tangent x v 0) (hv : v ≠ 0) :
    fderiv ℝ (markTime P) x v ≠ 0 := by
  intro e
  apply hv
  obtain ⟨hx, hn⟩ := h.face
  suffices ∀ w, bil (metric (A x)) v w = 0 by
    ext i
    have hi := this ((metric (A x))⁻¹ *ᵥ Pi.single i 1)
    rwa [bil, Matrix.mulVec_mulVec, mat_mul_inv (d.good hx).det, Matrix.one_mulVec,
      dotProduct_single_one] at hi
  intro w
  exact (mul_eq_zero.mp ((d.gradient h w).trans (by rw [e, zero_mul]))).resolve_left
    (d.markWeight_pos hx hn).ne'

omit d in
lemma tangent_da {z : V 4 → V 4} {p} {ψ : V 3 → V 3}
    (hp : p ∈ cyl) (dz : DifferentiableAt ℝ z p)
    (ds : DifferentiableAt ℝ ψ (sp p))
    (h : ∀ q ∈ cyl, q 0 = p 0 → Along (z q) (ψ (sp q))) (i) :
    Tangent (z p) (da i z p) (fderiv ℝ ψ (sp p) (sp (ea i p))) := by
  let y (t : ℝ) := p + t • Pi.single i.succ 1
  have y0 : y 0 = p := by simp [y]
  have dy : HasDerivAt y (Pi.single i.succ 1) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single i.succ 1 : V 4)).const_add p
  have dq := (df_toCyl (cyl_sp_ne hp)).hasFDerivAt.comp_hasDerivAt_of_eq _ dy y0.symm
  rw [← pd, pd_succ_toCyl hp] at dq
  let q := toCyl ∘ y
  have q0 : q 0 = p := by simp only [q, Function.comp_apply, y0, toCyl_eq hp]
  refine ⟨z ∘ q, fun t => ψ (sp (q t)), 0, by rw [Function.comp_apply, q0],
    ?_, ?_, ?_⟩
  · exact (dz.hasFDerivAt.comp_hasDerivAt_of_eq _ dq q0.symm)
  · exact ds.hasFDerivAt.comp_hasDerivAt_of_eq _ dq.sp (congrArg sp q0.symm)
  · filter_upwards [(continuous_sp.continuousAt.comp dy.continuousAt).eventually_ne
      (show sp (y 0) ≠ 0 by rw [y0]; exact cyl_sp_ne hp)] with t ht
    apply h _ (toCyl_mem ht)
    simp [toCyl, y]

lemma tangent_ratio {z : V 4 → V 4} {p} {ψ : V 3 → V 3} {w v}
    (hp : p ∈ cyl) (dz : DifferentiableAt ℝ z p)
    (ds : DifferentiableAt ℝ ψ (sp p))
    (h : ∀ q ∈ cyl, q 0 = p 0 → Along (z q) (ψ (sp q)))
    (r : RoundAt (toMetric A) (omegaOf I) z w v p) :
    (markWeight P (z p) / w p) ^ 2 =
      (∑ i, let t := fderiv ℝ ψ (sp p) (sp (ea i p)); t ⬝ᵥ t) / 2 := by
  have k i := tangent_da hp dz ds h i
  rw [eq_div_iff (by norm_num), ← q_trace hp]

  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← r.cut, div_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ r.positive.ne')]
  exact d.metric_tangent (k i) (k i)

-- radial speed on a curve of round points with constant direction.

lemma round_speed {z : V 4 → V 4} {τ : ℝ → ℝ} {t dt : ℝ} {n n' : V 3} {w v}
    (dtau : HasDerivAt τ dt t)
    (dz : DifferentiableAt ℝ z (tx (τ t) n))
    (h : ∀ᶠ t in 𝓝 t, Along (z (tx (τ t) n)) n')
    (r : RoundAt (toMetric A) (omegaOf I) z w v (tx (τ t) n)) :
    HasDerivAt (fun t => markTime P (z (tx (τ t) n)))
      (markWeight P (z (tx (τ t) n)) / w (tx (τ t) n) * dt) t := by
  let p := tx (τ t) n
  have k := dz.hasFDerivAt.comp_hasDerivAt _ (dtau.tx (hasDerivAt_const t n))
  rw [show tx dt 0 = dt • (Pi.single (0 : Fin 4) 1 : V 4) by
    rw [← tx_single_zero, ← tx_smul, mul_one, smul_zero], map_smul, ← pd] at k
  have b : Tangent (z p) (dt • pd 0 z p) 0 := ⟨_, _, _, rfl, k, hasDerivAt_const _ n', h⟩
  obtain ⟨hx, hn⟩ := b.face
  have f := (d.cd_markTime hx hn).differentiableAt (by simp)
  refine (f.hasFDerivAt.comp_hasDerivAt _ k).congr_deriv ?_

  have nz := d.simple hx hn
  rw [Ne, ContinuousLinearMap.ext_iff, not_forall] at nz
  obtain ⟨u, hu⟩ := nz
  change _ ≠ 0 at hu
  apply mul_right_cancel₀ hu
  change _ * fderiv ℝ (omegaOf I) (z p) u = markWeight P (z p) / w p * dt * _
  rw [← d.gradient b, bil_smul_left, r.gradient]
  unfold toMetric
  have hp : w p ≠ 0 := r.positive.ne'
  subst p; field_simp

end Developed

/-! ### Affine structure at both ends -/

namespace Vertex

open Face

abbrev Point := ℝ × V 3

def put (q : Point) := tx q.1 (q.1 • q.2)

lemma cd_put : ContDiff ℝ ∞ put :=
  contDiff_fst.tx (contDiff_fst.smul contDiff_snd)

lemma put_zero (n) : put (0, n) = 0 := by simp [put, tx_zero_zero]

abbrev U (P : V 4 → Mat 6 6) (q : Point) := markTime P (put q)
abbrev W (P : V 4 → Mat 6 6) (q : Point) := markWeight P (put q)

end Vertex
namespace Developed
open Face Vertex
local notation "life" => Ioo 0 topTime

variable (d : Developed A I P) {t : ℝ} {n : V 3}
include d

lemma cd_U (ht : t ∈ life) (hn : n ∈ sky) :
    ContDiffAt ℝ ∞ (U P) (t, n) :=
  (d.cd_markTime (along ht hn).mem (along ht hn).ne).comp (f := put) (t, n) cd_put.contDiffAt

lemma cd_W (ht : t ∈ life) (hn : n ∈ sky) :
    ContDiffAt ℝ ∞ (W P) (t, n) :=
  (d.cd_markWeight (along ht hn).mem (along ht hn).ne).comp (f := put) (t, n) cd_put.contDiffAt

-- At small radius, time and weight have simple poles.

lemma early (n : V 3) :
    ∃ u w : Point → ℝ, ContDiffAt ℝ ∞ u (0, n) ∧ ContDiffAt ℝ ∞ w (0, n) ∧
      0 < u (0, n) ∧ 0 < w (0, n) ∧
      ∀ᶠ q in 𝓝 ((0 : ℝ), n), U P q = u q / q.1 ∧ W P q = w q / q.1 := by
  let b q := chord (beta P) (put q, 0) (tx 1 q.2)

  have az : 0 < alpha P (put (0, n)) := by
    obtain ⟨_, h, _, r⟩ := d.tip
    simpa [put_zero, alpha, r]
  have b0 : b (0, n) = 1 := by
    simp only [b, put_zero, chord_diag]
    unfold beta middle sp
    rw [fderiv_apply ((d.cd_position apex).differentiableAt (by simp)),
      ContinuousLinearMap.comp_apply, d.fderiv_position_tip]
    rfl
  have bp : 0 < b (0, n) := b0.symm ▸ zero_lt_one
  have cb : ContDiffAt ℝ ∞ b (0, n) := by
    have h : ContDiffAt ℝ ∞ (chord (beta P)) (put (0, n), 0) :=
      contDiffAt_chord (by simpa [put_zero] using d.cd_beta apex) (by decide)
    apply ContDiffAt.clm_apply _ (contDiffAt_const.tx contDiffAt_snd)
    exact h.comp (f := fun q => (put q, 0)) _ (cd_put.contDiffAt.prodMk contDiffAt_const)
  have ca := (d.cd_alpha (show put (0, n) ∈ scri by rw [put_zero]; exact apex)).comp _ cd_put.contDiffAt
  refine ⟨_, _, ca.div cb bp.ne', cb.inv bp.ne', div_pos az bp, inv_pos.mpr bp, ?_⟩
  have h := eventually_chord_apply_sub (f := beta P) (x := put (0, n)) (y := 0)
    (by simpa [put_zero] using (d.cd_beta apex).of_le (show (1 : ℕ∞ω) ≤ ∞ by decide))
  filter_upwards [(cd_put.continuous.continuousAt.prodMk_nhds tendsto_const_nhds).eventually h] with q h
  have e : beta P (put q) = b q * q.1 := by
    rw [mul_comm, ← smul_eq_mul]
    dsimp only [b]
    rw [← map_smul, ← tx_smul, mul_one, ← put]
    rwa [show beta P 0 = 0 by rw [beta, d.middle_tip]; rfl, sub_zero, sub_zero, eq_comm] at h
  constructor
  · rw [U, markTime, e, ← div_div]; rfl
  · rw [W, markWeight, e, mul_inv, div_eq_mul_inv]; rfl

lemma limit (n : V 3) : Tendsto (fun t => U P (t, n)) (𝓝[>] 0) atTop := by
  obtain ⟨u, _, hu, _, h, _, e⟩ := d.early n
  have k : Tendsto (fun t : ℝ => (t, n)) (𝓝[>] 0) (𝓝 (0, n)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)
  refine ((hu.continuousAt.tendsto.comp k).pos_mul_atTop h tendsto_inv_nhdsGT_zero).congr' ?_
  exact (k.eventually e).mono fun _ h => (h.1.trans (div_eq_mul_inv ..)).symm

lemma cd_radial (hn : n ∈ sky) (ht : t ∈ life) :
    ContDiffAt ℝ ∞ (fun t => U P (t, n)) t :=
  (d.cd_U ht hn).comp t (contDiffAt_id.prodMk contDiffAt_const)

lemma continuous_radial (hn : n ∈ sky) :
    ContinuousOn (fun t => U P (t, n)) life :=
  fun _ ht => (d.cd_radial hn ht).continuousAt.continuousWithinAt

lemma deriv_ne (hn : n ∈ sky) (ht : t ∈ life) :
    deriv (fun t => U P (t, n)) t ≠ 0 := by
  have dz : HasDerivAt (fun t => put (t, n)) (tx 1 n) t :=
    (hasDerivAt_id' t).tx (by simpa using (hasDerivAt_id' t).smul_const n)
  have k : Tangent (put (t, n)) (tx 1 n) 0 :=
    ⟨_, _, _, rfl, dz, hasDerivAt_const t n, (isOpen_Ioo.eventually_mem ht).mono fun _ h => along h hn⟩
  have diff := (d.cd_markTime k.face.1 k.face.2).differentiableAt (by simp)
  rw [show (fun t => U P (t, n)) = markTime P ∘ (fun t => put (t, n)) from rfl,
    (diff.hasFDerivAt.comp_hasDerivAt _ dz).deriv]
  exact d.markTime_ne k (fun h => one_ne_zero (congrFun h 0))

lemma deriv_neg (hn : n ∈ sky) (ht : t ∈ life) :
    deriv (fun t => U P (t, n)) t < 0 := by
  by_contra! h
  have pos s (hs : s ∈ life) : 0 < deriv (fun t => U P (t, n)) s := by
    by_contra! hn'
    obtain ⟨x, hx, he⟩ := isPreconnected_Ioo.intermediate_value₂ hs ht
      (fun _ hx => ((d.cd_radial hn hx).derivWithin (m := 0) (by decide)).continuousAt.continuousWithinAt)
      continuousOn_const hn' h
    exact d.deriv_ne hn hx he
  have mono := strictMonoOn_of_deriv_pos (convex_Ioo ..) (d.continuous_radial hn)
    (fun _ h => pos _ (interior_subset h))
  obtain ⟨s, hs, e⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT ht.1)).and
    ((d.limit n).eventually (eventually_ge_atTop (U P (t, n))))).exists
  exact (mono ⟨hs.1, hs.2.trans ht.2⟩ ht hs.2).not_ge e

lemma decreasing (hn : n ∈ sky) : StrictAntiOn (fun t => U P (t, n)) life :=
  strictAntiOn_of_deriv_neg (convex_Ioo ..) (d.continuous_radial hn)
    (fun _ h => d.deriv_neg hn (interior_subset h))

def tEnd (R : ℝ) := topTime - 1.4 * R

-- At the other end use stationary radius R. Compare the two
-- markings on spheres of constant R. Scale ratio k doesn't depend
-- on R, by comparing angular metrics (no classification of
-- conformal maps needed). Thus the times are related affinely.

lemma late {ψ : V 3 → V 3} {h : ℝ → ℝ} (hs : SkyDiffeo ψ)
    (sta : Stationary (toMetric A) (omegaOf I) ψ h) :
    ∃ a : ℝ, 0 < a ∧ ∃ k l : V 3 → ℝ,
      ∀ n ∈ sky, 0 < k n ∧ ContDiffAt ℝ ∞ k n ∧ ContDiffAt ℝ ∞ l n ∧
        ∀ R ∈ Ioo 0 a, W P (tEnd R, n) = k n / R ∧ U P (tEnd R, n) = k n * h R + l n := by
  obtain ⟨a, pa, ha, z, w, v, hz⟩ := sta.1
  have tl R (hR : R ∈ Ioo 0 a) : tEnd R ∈ life := by
    rcases hR with ⟨_, _⟩
    constructor <;> unfold tEnd <;> linarith
  have ps R (hR : R ∈ Ioo 0 a) n (hn : n ∈ sky) : 0 < W P (tEnd R, n) * R :=
    mul_pos (d.markWeight_pos (along (tl _ hR) hn).mem (along (tl _ hR) hn).ne) hR.1
  obtain ⟨s, hs'⟩ := nonempty_Ioo.mpr pa
  let k n := W P (tEnd s, n) * s
  let l n := U P (tEnd s, n) - k n * h s
  refine ⟨a, pa, k, l, fun n hn => ?_⟩
  have ck : ContDiffAt ℝ ∞ k n :=
    ((d.cd_W (tl _ hs') hn).comp n (contDiffAt_const.prodMk contDiffAt_id)).mul contDiffAt_const
  have cl : ContDiffAt ℝ ∞ l n :=
    ((d.cd_U (tl _ hs') hn).comp n (contDiffAt_const.prodMk contDiffAt_id)).sub (ck.mul contDiffAt_const)
  refine ⟨ps s hs' n hn, ck, cl, ?_⟩
  obtain ⟨m, hm, rfl⟩ : ∃ m ∈ sky, ψ m = n := by
    obtain ⟨χ, hχ, _, _, hi⟩ := hs.2.2
    exact ⟨_, hχ hn, hi hn⟩
  have local_z R hR := (hz R hR).2.2.2 m hm
  have path R (hR : R ∈ Ioo 0 a) b (hb : b ∈ sky) : Along (z (tx (h R) b)) (ψ b) := by
    rw [((hz R hR).2.2.2 b hb).2.1]
    exact along (tl R hR) (hs.1 hb)
  have ratio R (hR : R ∈ Ioo 0 a) : (W P (tEnd R, ψ m) * R) ^ 2 =
      (∑ i, let t := fderiv ℝ ψ m (sp (ea i (tx 0 m))); t ⬝ᵥ t) / 2 := by
    obtain ⟨cz, e, g, r, _⟩ := local_z R hR
    have rat := d.tangent_ratio (ψ := ψ) (tx_mem_cyl.mpr hm) (cz.differentiableAt (by simp))
      (by rw [sp_tx]; exact (hs.2.1 _ hm).differentiableAt (by simp))
      (fun q hq h0 => by
        have y := path R hR (sp q) hq
        change _ = h R at h0
        rwa [← h0, tx_sp] at y)
      r
    rw [e, g, div_inv_eq_mul] at rat
    simpa only [sp_tx, ea, q, tEnd, W, put] using rat
  have slope R (hR : R ∈ Ioo 0 a) : W P (tEnd R, ψ m) * R = k (ψ m) :=
    (sq_eq_sq₀ (ps R hR _ hn).le (ps s hs' _ hn).le).mp
      ((ratio R hR).trans (ratio s hs').symm)
  have speed R (hR : R ∈ Ioo 0 a) :
      HasDerivAt (fun R => U P (tEnd R, ψ m) - k (ψ m) * h R) 0 R := by
    obtain ⟨cz, e, g, r, _⟩ := local_z R hR
    have hh := (hz R hR).1.differentiableAt (by simp)
    have u := d.round_speed hh.hasDerivAt (cz.differentiableAt (by simp))
      ((isOpen_Ioo.eventually_mem hR).mono fun _ hx => path _ hx _ hm) r
    change _ = put (tEnd R, ψ m) at e
    rw [e, g, div_inv_eq_mul, ← W, slope R hR] at u
    have b := u.sub (hh.hasDerivAt.const_mul (k (ψ m)))
    rw [sub_self] at b
    exact b.congr_of_eventuallyEq ((isOpen_Ioo.eventually_mem hR).mono fun x hx =>
      by rw [Pi.sub_apply, (local_z x hx).2.1]; rfl)

  intro R hR
  refine ⟨(eq_div_iff hR.1.ne').mpr (slope R hR), sub_eq_iff_eq_add'.mp ?_⟩
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun _ h => (speed _ h).differentiableAt.differentiableWithinAt)
    (fun _ h => (speed _ h).deriv) hR hs'

open Ultra

omit d in
lemma limit_h {g Ω ψ h} (sta : Stationary g Ω ψ h) :
    Tendsto h (𝓝[>] 0) atBot := by
  apply tendsto_iff_near.mpr
  intro R hr

  obtain ⟨a, ha, _, _, _, _, hy⟩ := sta.1
  have neg : Ev (h R < 0) := (hr.mem (Ioo_mem_nhdsGT ha)).mono fun p => (hy _ p).2.2.1
  have pos : Ev (0 < R) := hr.mem self_mem_nhdsWithin
  have small := near_zero_iff.mp (hr.mono nhdsWithin_le_nhds)
  have k := (sta.2 R 1 pos small (.of_forall zero_lt_one) .rfl).2.1
  simp only [mul_one] at k
  have hz : Near (𝓝[<] 0) (h R)⁻¹ := by
    refine tendsto_nhdsWithin_iff.mpr ⟨near_zero_iff.mpr ?_, neg.mono fun h => inv_neg''.mpr h⟩
    intro b
    apply small
    exact (k.2.mul b).congr (.of_forall (one_mul _))
      (neg.mono fun h => by rw [mul_assoc, mul_inv_cancel₀ h.ne, mul_one])
  simpa only [inv_inv] using hz.map tendsto_inv_nhdsLT_zero

def Long (P : V 4 → Mat 6 6) : Prop :=
  ∀ n ∈ sky, SurjOn (fun t => U P (t, n)) life univ

lemma long {ψ : V 3 → V 3} {h : ℝ → ℝ} (hs : SkyDiffeo ψ)
    (sta : Stationary (toMetric A) (omegaOf I) ψ h) : Long P := by
  obtain ⟨a, pa, k, l, hk⟩ := d.late hs sta
  intro n hn u _
  obtain ⟨pk, _, _, he⟩ := hk n hn
  obtain ⟨R, hR, hR', h⟩ :=
    ((eventually_mem_set.mpr (Ioo_mem_nhdsGT pa)).and
      ((eventually_mem_set.mpr (Ioo_mem_nhdsGT (show 0 < (0.1 : ℝ) by norm_num))).and
      ((limit_h sta).eventually (eventually_le_atBot ((u - l n) / k n))))).exists
  have ht : tEnd R ∈ life := by
    obtain ⟨_, _⟩ := hR'
    constructor <;> norm_num [tEnd, topTime] <;> linarith
  have lo : U P (tEnd R, n) ≤ u := by rwa [(he R hR).2, ← le_sub_iff_add_le, mul_comm, ← le_div_iff₀ pk]
  exact isPreconnected_Ioo.intermediate_value₂_eventually₁ ht
    (le_principal_iff.mpr (Ioo_mem_nhdsGT (by norm_num [topTime]))) (d.continuous_radial hn)
    continuousOn_const lo ((d.limit n).eventually (eventually_ge_atTop _))

/-! ### Inverting time -/

end Developed

namespace Vertex

lemma implicit {f : Point → ℝ} {t n} (c : ContDiffAt ℝ ∞ f (t, n))
    (h : deriv (fun t => f (t, n)) t ≠ 0) :
    ∃ g : Point → ℝ, ContDiffAt ℝ ∞ g (f (t, n), n) ∧
      (∀ᶠ p in 𝓝 (t, n), g (f p, p.2) = p.1) ∧
      ∀ᶠ p in 𝓝 (f (t, n), n), f (g p, p.2) = p.1 := by
  have m : (∞ : ℕ∞ω) ≠ 0 := by simp
  let L := fderiv ℝ f (t, n)
  have df : HasFDerivAt f L (t, n) := (c.differentiableAt m).hasFDerivAt
  rw [show (fun t => f (t, n)) = f ∘ (fun t => (t, n)) from rfl,
    (df.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t n))).deriv] at h
  let G := L.prod (ContinuousLinearMap.snd ℝ _ _)
  have hi : LinearMap.ker G.toLinearMap = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨s, b⟩ e
    have r : b = 0 := congrArg Prod.snd e
    subst b
    have k : L (s, 0) = 0 := congrArg Prod.fst e
    rw [show (s, (0 : V 3)) = s • ((1, 0) : Point) by simp, map_smul, smul_eq_mul] at k
    rw [(mul_eq_zero.mp k).resolve_right h]
    rfl

  let M := ContinuousLinearEquiv.ofBijective G hi (LinearMap.range_eq_top.mpr
    (LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hi)))
  have d : HasFDerivAt (fun p => (f p, p.2)) M.toContinuousLinearMap (t, n) :=
    df.prodMk hasFDerivAt_snd
  have cd := c.prodMk contDiffAt_snd
  have e := cd.hasStrictFDerivAt' d m
  refine ⟨_, (cd.to_localInverse d m).fst, e.eventually_left_inverse.mono
    (fun _ he => congrArg Prod.fst he), e.eventually_right_inverse.mono (fun p he => ?_)⟩
  change (_, _) = p at he
  rw [← congrArg Prod.snd he]
  exact congrArg Prod.fst he

def toPoint (p : V 4) : Point := (p 0, dir (sp p))

lemma toPoint_eq {p} (hp : p ∈ cyl) : toPoint p = (p 0, sp p) := by
  rw [toPoint, dir_eq hp]

lemma cd_toPoint {p} (hp : p ∈ cyl) : ContDiffAt ℝ ∞ toPoint p :=
  (contDiff_apply ℝ ℝ (0 : Fin 4)).contDiffAt.prodMk
    ((contDiffAt_dir (cyl_sp_ne hp)).comp _ contDiff_sp.contDiffAt)

/-- Radius corresponding to marked time. -/
def time (P : V 4 → Mat 6 6) (q : Point) : ℝ :=
  Function.invFunOn (fun t => U P (t, q.2)) (Ioo 0 topTime) q.1

def param (P : V 4 → Mat 6 6) (p : V 4) := put (time P (toPoint p), (toPoint p).2)

def weight (P : V 4 → Mat 6 6) (p : V 4) := markWeight P (param P p)

end Vertex

namespace Developed
open Vertex Face
local notation "life" => Ioo 0 topTime
variable (d : Developed A I P) (len : Long P) {t : ℝ} {n : V 3} {p : V 4}
include d

lemma time_U (hn : n ∈ sky) (ht : t ∈ life) :
    time P (U P (t, n), n) = t :=
  (d.decreasing hn).injOn.leftInvOn_invFunOn ht

include len

lemma time_eq (hn : n ∈ sky) (s : ℝ) :
    time P (s, n) ∈ life ∧ U P (time P (s, n), n) = s := by
  obtain ⟨t, ht, rfl⟩ := len n hn (mem_univ s)
  rw [d.time_U hn ht]
  exact ⟨ht, rfl⟩

lemma cd_param (hp : p ∈ cyl) : ContDiffAt ℝ ∞ (param P) p := by
  have hn : sp p ∈ sky := hp
  obtain ⟨ht, e⟩ := d.time_eq len hn (p 0)
  obtain ⟨g, c, l, r⟩ := Vertex.implicit (d.cd_U ht hn) (d.deriv_neg hn ht).ne
  have z := l.self_of_nhds
  rw [e, ← toPoint_eq hp] at c z r
  have gt : g (toPoint p) ∈ life := by rw [z, toPoint_eq hp]; exact ht
  have ct := cd_toPoint hp
  suffices h : ContDiffAt ℝ ∞ (time P ∘ toPoint) p from
    cd_put.contDiffAt.comp p (h.prodMk ct.snd)
  apply (c.comp p ct).congr_of_eventuallyEq
  filter_upwards [ct.continuousAt.eventually r,
    (c.comp p ct).continuousAt.eventually (isOpen_Ioo.eventually_mem gt),
    continuous_sp.continuousAt.eventually_ne (cyl_sp_ne hp)] with y ey hy h
  have k := d.time_U (show (toPoint y).2 ∈ sky from rad_dir h) hy
  rw [Function.comp_apply, ey] at k
  exact k

lemma param_along (hp : p ∈ cyl) : Along (param P p) (sp p) := by
  rw [param, toPoint_eq hp]
  exact along (d.time_eq len hp (p 0)).1 hp

lemma mark_param (hp : p ∈ cyl) : markTime P (param P p) = p 0 := by
  rw [param, toPoint_eq hp]
  exact (d.time_eq len hp (p 0)).2

omit len in
lemma param_left (ht : t ∈ life) (hn : n ∈ sky) :
    param P (tx (U P (t, n)) n) = put (t, n) := by
  rw [param, toPoint_eq (tx_mem_cyl.mpr hn), sp_tx, tx_zero, d.time_U hn ht]

lemma pd_param (hp : p ∈ cyl) : pd 0 (param P) p 0 < 0 := by
  have hn : sp p ∈ sky := hp
  obtain ⟨t, ht, e⟩ := len _ hn (mem_univ (p 0))
  let f (t : ℝ) := U P (t, sp p)
  have dp := ((d.cd_param len hp).differentiableAt (by simp)).hasFDerivAt
  have df : DifferentiableAt ℝ f t := (d.cd_radial hn ht).differentiableAt (by simp)
  have k := dp.comp_hasDerivAt_of_eq t (df.hasDerivAt.tx (hasDerivAt_const _ (sp p)))
    (by rw [show f t = p 0 from e, tx_sp])
  rw [show tx (deriv f t) 0 = deriv f t • (Pi.single (0 : Fin 4) 1 : V 4) by
    rw [← tx_single_zero, ← tx_smul, mul_one, smul_zero], map_smul, ← pd] at k
  have a := hasDerivAt_pi.mp k 0
  have r : deriv f t * pd 0 (param P) p 0 = 1 :=
    a.unique ((hasDerivAt_id' t).congr_of_eventuallyEq
      ((isOpen_Ioo.eventually_mem ht).mono fun _ ht => congrFun (d.param_left ht hn) 0))
  exact neg_of_mul_pos_right (by rw [r]; exact zero_lt_one) (d.deriv_neg hn ht).le

lemma parametrizes : Parametrizes (param P) := by
  refine ⟨fun _ => d.cd_param len, ⟨?_, ?_, ?_⟩, ?_, fun _ => d.pd_param len⟩
  · intro p hp
    exact ⟨(d.param_along len hp).mem, (d.param_along len hp).ne⟩
  · intro p hp q hq e
    have f := d.param_along len hp
    have g := d.param_along len hq
    have s : p 0 = q 0 := by rw [← d.mark_param len hp, ← d.mark_param len hq, e]
    have t : sp p = sp q := by
      have h : tx (1 : ℝ) (sp p) = tx 1 (sp q) := by rw [← f.norm, ← g.norm, e]
      simpa using congrArg sp h
    rw [← tx_sp p, s, t, tx_sp]
  · rintro x ⟨hx, hn⟩
    have xp := pos hx hn
    let n := (x 0)⁻¹ • sp x
    have ns : rad n = 1 := by rw [rad_smul, hx.1, abs_of_pos (inv_pos.mpr xp), inv_mul_cancel₀ xp.ne']
    refine ⟨_, tx_mem_cyl.mpr ns, (d.param_left ⟨xp, hx.2⟩ ns).trans ?_⟩
    rw [put]
    change tx (x 0) (_ • (_ • sp x)) = x
    rw [smul_inv_smul₀ xp.ne', tx_sp]
  · exact ⟨id, ⟨mapsTo_id _, fun _ _ => contDiffAt_id, id, mapsTo_id _, fun _ _ => contDiffAt_id,
      fun _ _ => rfl, fun _ _ => rfl⟩, fun _ hp => (d.param_along len hp).dir⟩

end Developed

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP
