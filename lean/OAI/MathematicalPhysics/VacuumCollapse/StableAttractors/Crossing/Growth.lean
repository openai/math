module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Crossing.Ideal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.SecondRenderSignAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportTail
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondCrossingPseudolocal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportFlow
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportCos
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEOpticAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonAttractor
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Hamilton
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Variation
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEJoint
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcColumns

/-!
# Growth of ideal transport on the radial set

Differentiate ideal transport on this set. Via symplecticity, get that
the rows of its matrix (3×3 block) describe backward transport of
the scaled radial frame by differentiated radial motion. Hence it
costs a small exponential rate. Two copies are affordable for the radial
estimate, so we can upgrade conormality through two derivatives.

Proof also organizes the successive systems as tensor lifts by ideal
transport, and verifies their `NoPoly` (linear-growth exclusion).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Crossing

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Est Price
open Set Filter Topology Cyl ER Wave Wave.HF
open Ray (Phase)
open scoped Matrix.Norms.Elementwise Accelerate FastAdditive Wave.FastMat

open Ray (hamil freq dil)
open scoped DiffRules

namespace Lab

variable (m : Lab) (e : Bool) (s t : ℝ) {x : X 3} {z : Phase 3}

/-! ## Symplecticity of ray transport -/

lemma p_slice (hz : z.2 ≠ 0) : CAt 10000 (m.p e t) z := by est

lemma traj_slice (hz : z.2 ≠ 0) : CAt 4000 (traj m.q e s t) z :=
  CAt.chain (f := fun y => (s, t, y)) (m.traj_reg e s t hz) (by est)

lemma tangent_der (hz : z.2 ≠ 0) (v : Phase 3) :
    HasDerivAt (fun r => fderiv ℝ (traj m.q e s r) z v)
      (fderiv ℝ (hamil (m.p e t)) (traj m.q e s t z)
        (fderiv ℝ (traj m.q e s t) z v)) t := by
  have h := (m.path e s t hz).flows.hasDerivAt_fderiv (by
    intro r _
    have hn := (m.path e s r hz).end_ne
    apply joint_of_contDiffAt
    change CAt 1 (fun p : ℝ × Phase 3 => hamil (m.p e p.1) p.2) (r, traj m.q e s r z)
    unfold Ray.hamil pd
    est <;> exact hn)
  simpa only [map_zero, add_zero, ContinuousLinearMap.comp_apply] using!
    h.clm_apply (hasDerivAt_const t v)

lemma traj_sympl (hz : z.2 ≠ 0) (u v : Phase 3) :
    sympl (fderiv ℝ (traj m.q e s t) z u) (fderiv ℝ (traj m.q e s t) z v) =
      sympl u v := by
  let D r := fderiv ℝ (traj m.q e s r) z
  have h (r) : HasDerivAt (fun a => sympl (D a u) (D a v)) 0 r := by
    have hn := (m.path e s r hz).end_ne
    have hd := (sympl_moves (Moves.of_deriv (m.tangent_der e s r hz u))
      (Moves.of_deriv (m.tangent_der e s r hz v))).to_deriv
    unfold sympl at hd
    rwa [Ray.inf_symplectic ((m.p_slice e r hn).lower (by decide))] at hd
  have he : traj m.q e s s = id := funext fun _ => traj_self _ _ _ _
  simpa [D, he] using
    is_const_of_deriv_eq_zero (fun r => (h r).differentiableAt) (fun r => (h r).deriv) t s

end Lab

/-! ## Fundamental solution -/

variable {ι κ : Type} [Fintype ι] [Fintype κ]

omit [Fintype ι] in
lemma deriv_mat {f : ℝ → Matrix ι κ ℂ} {g : Matrix ι κ ℂ} {t : ℝ} :
    HasDerivAt f g t ↔ ∀ i j, HasDerivAt (fun u => f u i j) (g i j) t :=
  (hasDerivAt_pi (φ := fun u i j => f u i j)).trans (forall_congr' fun _ => hasDerivAt_pi)

variable [DecidableEq ι]

omit [Fintype ι] in
lemma shift_zero (F : Flow 3 ι) (t z) : (F.shift 0).b t z = F.b t z := by simp [Flow.shift]

lemma fundamental_zero {F : Flow 3 ι} (hF : F.Reg 1 univ)
    (s t : ℝ) {z : Phase 3} (hz : z.2 ≠ 0)
    (Y : ℝ → Matrix ι κ ℂ)
    (hY : ∀ u, HasDerivAt Y (F.b u (F.ray s u z) * Y u) u) :
    Y t = F.wt 0 s t z * Y s :=
  hF.wt_unique le_rfl (subset_univ _) hz 0 fun u _ => by
    rw [shift_zero]
    exact (hY u).hasDerivWithinAt

namespace Lab

variable (m : Lab) (e : Bool) (s t : ℝ) {x : X 3} {z : Phase 3}

def extra : Flow 3 Gen := ⟨m.p e, m.connect e⟩

abbrev weight := (m.extra e).wt 0

lemma extra_reg : (m.extra e).Reg 1 univ :=
  ⟨(m.p_tc e).lower (by decide), (m.connect_ok e).tc.lower (by decide)⟩

lemma atom_transport (hz : z.2 ≠ 0) (i : Gen) :
    (m.atom e i t (traj m.q e s t z) : ℂ) =
      ∑ j, m.weight e s t z i j * (m.atom e j s z : ℂ) := by
  let Y (t) : Matrix Gen Unit ℂ := Matrix.of fun i _ => (m.atom e i t (traj m.q e s t z) : ℂ)
  have hY (u) : HasDerivAt Y (m.connect e u (traj m.q e s u z) * Y u) u := by
    refine deriv_mat.mpr fun j _ => ?_
    simp only [Y, Matrix.of_apply, Matrix.mul_apply]
    have hn := (m.path e s u hz).end_ne
    rw [← m.connect_eq e j u hn]
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u (m.atom_deriv e u j s hz)
  have he := congrArg (fun M => M i ()) (fundamental_zero (m.extra_reg e) s t hz Y hY)
  simpa only [weight, Y, Matrix.of_apply, Matrix.mul_apply, traj_self] using he

/-! ## Differentiating across the radial set -/

lemma sympl_dual_tangent (j : Fin 3) (hx : x ≠ 0) (v : X 3) :
    sympl (m.dual e j t (m.Z e t x)) (fderiv ℝ (m.Z e t) x v) = v j / len x := by
  rw [sympl_flip, m.sympl_dual _ _ _ (m.near_Z _ _ hx), projZ,
    m.foot_Z _ _ hx, m.fderiv_foot_Z _ _ hx]; ring

lemma sympl_dual_atom (j : Fin 3) (i : Gen) (hx : x ≠ 0) :
    fderiv ℝ (m.atom e i t) (m.Z e t x) (m.dual e j t (m.Z e t x)) =
      if i = some j then 1 else 0 := by
  rw [← Ray.omega_hamil]
  cases i with
  | none =>
    rw [m.hamil_none _ _ hx]
    simp [Ray.omega, Ray.taut]
  | some i =>
    change sympl _ _ = _
    rw [m.hamil_atom _ _ _ hx, tan, m.sympl_dual_tangent _ _ _ hx]
    by_cases hij : i = j <;> simp [axis_apply, @eq_comm _ j i, hij, (len_pos.mpr hx).ne']

/-- Identify column j by differentiating atom transport along the dual vector to
atom j. No derivative falls on the weight at leading order because atoms vanish. -/
lemma weight_entry (hx : x ≠ 0) (i : Gen) (j : Fin 3) :
    let z := m.Z e s x
    let v := m.dual e j s z
    m.weight e s t z i (some j) =
      (sympl (fderiv ℝ (traj m.q e s t) z v)
        (hamil (m.atom e i t) (m.Z e t (m.slide s t x))) : ℂ) := by
  intro z v
  have hn : z.2 ≠ 0 := m.Z_ne e s hx
  have hd (k : Gen) :
      Moves (fun y => m.atom e k s y • m.weight e s t y i k)
        z v 0 (if k = some j then m.weight e s t z i k else 0) := by
    have hw : DifferentiableAt ℝ (fun y => m.weight e s t y i k) z :=
      (differentiableAt_pi.mp (differentiableAt_pi.mp
        (((m.extra_reg e).cos_wt (s := s) (t := t) le_rfl (subset_univ _) 0).cat z hn).diff1 i)) k
    have ha : Moves (m.atom e k s) z v 0 (if k = some j then 1 else 0) :=
      ⟨((m.atom_ok e k).slice s hn).diff (by decide),
       m.atom_V e k s x hx, m.sympl_dual_atom e s j k hx⟩
    refine (ha.smul (Moves.of_diff hw)).change (zero_smul _ _) ?_
    split <;> simp
  have ht := ((Moves.of_diff (v := v) ((m.traj_slice e s t hn).diff (by decide))).trans
    (Moves.of_diff (((m.atom_ok e i).slice t (m.path e s t hn).end_ne).diff
      (by decide)))).trans (Moves.clm Complex.ofRealCLM)
  have he := (Moves.sum (s := Finset.univ) fun k _ => hd k).eq ht (by
    filter_upwards [continuousAt_snd.eventually (eventually_ne_nhds hn)] with y hy
    rw [Complex.ofRealCLM_apply, m.atom_transport e s t hy i]
    simp [Complex.real_smul, mul_comm])
  rw [← m.traj_Z e s t hx, sympl, Ray.omega_hamil]
  simpa using he

lemma push_tangent (hx : x ≠ 0) (v : X 3) :
    let y := m.slide s t x
    fderiv ℝ (traj m.q e s t) (m.Z e s x)
      (fderiv ℝ (m.Z e s) x (fderiv ℝ (m.slide t s) y v)) =
    fderiv ℝ (m.Z e t) y v := by
  intro y
  have hy : y ≠ 0 := m.slide_ne s t hx
  have hn := m.slide_ne t s hy
  have hr := m.traj_slice e s t (m.Z_ne e s hn)
  have h : (fun a => traj m.q e s t (m.Z e s (m.slide t s a))) =ᶠ[𝓝 y] m.Z e t := by
    filter_upwards [eventually_ne_nhds hy] with a ha
    rw [m.traj_Z e s t (m.slide_ne t s ha), m.slide_trans t s t ha, m.slide_self t ha]
  have he := variation_eq h v
  rwa [show m.slide t s y = x from (m.slide_trans s t s hx).trans (m.slide_self _ hx)] at he

lemma weight_block (hx : x ≠ 0) (i j : Fin 3) :
    m.weight e s t (m.Z e s x) (some i) (some j) =
      ((m.ratio s t x * pd i (m.slide t s) (m.slide s t x) j : ℝ) : ℂ) := by
  rw [m.weight_entry e s t hx, m.hamil_atom _ _ _ (m.slide_ne s t hx), tan,
    ← m.push_tangent e s t hx, m.traj_sympl e s t (m.Z_ne e s hx),
    m.sympl_dual_tangent _ _ _ hx, m.len_slide s t hx, map_smul, Pi.smul_apply, smul_eq_mul,
    pd, mul_assoc, mul_div_cancel_left₀ _ (len_pos.mpr hx).ne']

lemma weight_none (hx : x ≠ 0) (i : Gen) :
    m.weight e s t (m.Z e s x) i none = if i = none then 1 else 0 := by
  let Y : Matrix Gen Unit ℂ := Matrix.of fun i _ => if i = none then 1 else 0
  have h (u) : m.connect e u (traj m.q e s u (m.Z e s x)) * Y = 0 := by
    rw [m.traj_Z e s u hx]
    ext i _
    simpa [Y, Matrix.mul_apply] using m.connect_col e i u (m.slide_ne s u hx)
  have hd := fundamental_zero (m.extra_reg e) s t (m.Z_ne e s hx)
    (fun _ => Y) (fun u => (h u).symm ▸ hasDerivAt_const u Y)
  have he := congrArg (fun M => M i ()) hd.symm
  simpa [weight, Y, Matrix.mul_apply] using he

lemma weight_side (hx : x ≠ 0) (j : Fin 3) :
    m.weight e s t (m.Z e s x) none (some j) = 0 := by
  rw [m.weight_entry e s t hx, m.hamil_none _ _ (m.slide_ne s t hx),
    sympl_flip, sympl_zero, neg_zero, Complex.ofReal_zero]

/-! ## Growth -/

lemma pd_slide_smul {c : ℝ} (hc : 0 < c) (hx : x ≠ 0) (i : Fin 3) :
    pd i (m.slide s t) (c • x) = pd i (m.slide s t) x := by
  have h : (fun y => m.slide s t (c • y)) =ᶠ[𝓝 x] fun y => c • m.slide s t y :=
    Eventually.of_forall fun _ => m.slide_smul _ _ _ hc
  have hn := smul_ne_zero hc.ne' hx
  have he := variation_eq h (axis (X 3) i)
  apply smul_right_injective _ hc.ne'
  simpa only [pd, zero_smul, add_zero, map_smul] using he

lemma pd_slide (hx : x ∈ shell 3) (i j : Fin 3) :
    pd i (m.slide s t) x j =
      m.ratio s t x * (pd i (m.turn s t) x j +
        (x i + pd i (fun y => Real.log (m.ratio s t y)) x) * m.turn s t x j) := by
  let l := fun y => Real.log (m.ratio s t y)
  have hn := shell_ne hx
  have hp := m.ratio_pos s t hn
  have he : (fun y => (len y * Real.exp (l y)) • m.turn s t y)
      =ᶠ[𝓝 x] m.slide s t := by
    filter_upwards [eventually_ne_nhds hn] with y hy
    simp [l, Real.exp_log (m.ratio_pos s t hy), slide]
  have hr : CAt 1 l x := by unfold l; est <;> first | exact hp.ne' | exact hn
  have hd := variation_eq he (axis (X 3) i)
  rw [show Real.exp (l x) = _ from Real.exp_log hp,
    show len x = 1 from hx, dot_axis] at hd
  unfold pd
  rw [← hd]
  simp only [one_mul, div_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, l]
  ring

/-- Uniform bounds on the extra transport on radial trajectories. -/
lemma weight_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ s t x, x ≠ 0 →
      ‖m.weight e s t (m.Z e s x)‖ ≤ C * Real.exp (0.01 * m.κ * |t-s|) := by
  let μ := 0.01 * m.κ
  have hp : 0 < μ := mul_pos (by norm_num) m.kpos
  have hg : HorGrowth .inner m.g m.H μ :=
    m.opt.growth.mono (by
      change 5 * m.c.α * m.κ ≤ 0.01 * m.κ
      price only [m.alpha, m.kpos])
  obtain ⟨B, hB, hgB⟩ := hg.log_factor hp m.hor m.side m.pos m.gper m.Hper
  obtain ⟨ν, hν, A, hA, hgA⟩ := hg
  refine ⟨A+B+1, by positivity, ?_⟩
  intro s t x hx
  rw [Matrix.norm_le_iff (by positivity)]
  let R := Real.exp (μ * |s-t|)
  rw [abs_sub_comm]
  have hR : 1 ≤ R := Real.one_le_exp_iff.mpr (by positivity)
  intro i j
  change _ ≤ _ * R
  have hb : 1 ≤ (A+B+1)*R := by price only [hA, hB, hR]
  rcases j with (_|j)
  · rw [m.weight_none e s t hx]
    exact le_trans (by split <;> simp) hb
  rcases i with (_|i)
  · rw [m.weight_side e s t hx]
    exact le_trans (by simp) hb
  rw [m.weight_block e s t hx, Complex.norm_real, slide,
    m.pd_slide_smul _ _ (mul_pos (len_pos.mpr hx) (m.ratio_pos s t hx)) (m.turn_ne s t hx),
    m.pd_slide t s (m.turn_mem s t hx), ← mul_assoc, m.ratio_trans s t s hx,
    m.ratio_self s hx, one_mul]
  set y := m.turn s t x
  have hy : y ∈ shell 3 := m.turn_mem s t hx
  have hy' := shell_ne hy
  have h1 : ‖pd i (m.turn t s) y j‖ ≤ A * R := by
    have he : Real.exp (ν * |s-t|) ≤ R :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hν.le (abs_nonneg _))
    exact (norm_le_pi_norm _ j).trans ((norm_pd_le _ i y).trans
      ((hgA t s y hy).trans (mul_le_mul_of_nonneg_left he hA.le)))
  have h2 : ‖pd i (fun y => Real.log (m.ratio t s y)) y‖ ≤ B * R := by
    have he : (fun y => Real.log (m.ratio t s y)) =ᶠ[𝓝 y]
        fun y => Real.log (Ray.factor m.g t s (m.lift t y)) := by
      filter_upwards [eventually_ne_nhds hy'] with y hy
      rw [m.factor_lift t s hy]
    rw [pd, he.fderiv_eq]
    exact (norm_pd_le _ i y).trans (hgB t s y hy)
  have hyi : ‖y i‖ ≤ 1 := (norm_apply_le_len y i).trans (show len y = 1 from hy).le
  have hj : ‖m.turn t s y j‖ ≤ 1 :=
    (norm_apply_le_len _ j).trans (show len _ = 1 from m.turn_mem t s hy').le
  price only [h1, h2, hyi, hj, hR]

end Lab

/-! ## Backward decay on the radial set -/

namespace Lab
variable (m : Lab) (e : Bool) (s t : ℝ)

/-- Decay for shifted levels on the dual, also for systems augmented
to include the ideal regularity. -/
structure Safe (F : Flow 3 ι) (b : ℝ) : Prop where
  p : F.p = m.p e
  regB : PSym m.L 1000 0 F.b
  decay (k : ℝ) (hk : k ≤ -1) :
    ∃ C : ℝ, 0 < C ∧ ∀ s t, t ≤ s → ∀ x, x ≠ 0 →
      ‖F.wt k s t (m.Z e s x)‖ ≤ C * Real.exp (b * m.κ * (s-t))

namespace Safe
variable {m e} {F : Flow 3 ι} {b : ℝ} (h : m.Safe e F b)
include h

lemma reg : F.Reg 1000 univ := by
  refine ⟨?_, h.regB.tc⟩
  rw [h.p]
  exact (m.p_tc e).lower (by decide)

lemma ray : F.ray = traj m.q e := by
  unfold Flow.ray
  rw [h.p]
  rfl

end Safe

abbrev adj := adjFlow m.T e

lemma adj_b (z) : (m.adj e).b t z =
    -star ((m.gen e t z).map Complex.ofReal) := by
  change -star (_ + _) = _
  congr 2
  ext i j
  by_cases h : i = j <;> simp [gen, p, h] <;> rfl

/-- Duality + redshift bound on the radial trajectories. -/
lemma safe_adj : m.Safe e (m.adj e) (-0.30) where
  p := rfl
  regB := PSym.of_tc (((m.flowReg e).shift_reg m.c.r).dual_reg.b.lower (by decide))
    (fun t => by funext z; rw [m.adj_b, m.adj_b, m.gen_add])
  decay k hk := by
    obtain ⟨r, hr, C, hC, hd⟩ := m.red.reduced (j := -k + m.c.r) m.waveLike (by price)
    refine ⟨C, hC, fun s t ht x hx => ?_⟩
    let y := m.slide s t x
    have hy : y ≠ 0 := m.slide_ne s t hx
    have hn := m.Z_ne e s hx
    have hn' := m.Z_ne e t hy
    have ht' := m.trapped_Z e t hy
    change r < -0.30 * m.κ at hr
    specialize hd e t s (m.Z e t y) ht ⟨hn', ht'.2.1 s, fun u _ => ht'.2.2 u⟩
    have he : ((flow m.T.wave e).shift m.c.r).ray s t (m.Z e s x) = m.Z e t y :=
      m.traj_Z e s t hx
    unfold adj adjFlow
    rw [((m.flowReg e).shift_reg _).dual_wt (by decide) (subset_univ _) hn, he,
      (m.flowReg e).shift_wt (by decide) (subset_univ _) hn',
      flow_wt (m.track e t s hn'), norm_star]
    rw [Matrix.norm_le_iff (by positivity)] at hd ⊢
    intro i j
    rw [Matrix.map_apply, Complex.norm_real]
    exact (hd i j).trans (by gcongr)

end Lab

/-! ## Tensor lift -/

open Lab (Gen)

def block (A : EndMat Gen) (B : EndMat ι) : EndMat (Gen × ι) :=
  Matrix.of fun i j => A i.1 j.1 * B i.2 j.2

def left (ι : Type) [Fintype ι] [DecidableEq ι] :
    EndMat Gen →L[ℝ] EndMat (Gen × ι) :=
  (Matrix.kroneckerBilinear.flip 1).toContinuousLinearMap

def right (ι : Type) [Fintype ι] :
    EndMat ι →L[ℝ] EndMat (Gen × ι) :=
  (Matrix.kroneckerBilinear 1).toContinuousLinearMap

lemma left_def (A : EndMat Gen) : left ι A = block A 1 := rfl

omit [DecidableEq ι] in
lemma right_def (A : EndMat ι) : right ι A = block 1 A := rfl

omit [Fintype ι] in
lemma block_one : block 1 (1 : EndMat ι) = 1 := Matrix.one_kronecker_one

omit [DecidableEq ι] in
lemma block_mul (A A' : EndMat Gen) (B B' : EndMat ι) :
    block A B * block A' B' = block (A * A') (B * B') :=
  (Matrix.mul_kronecker_mul A A' B B').symm

omit [DecidableEq ι] in
lemma block_norm (A : EndMat Gen) (B : EndMat ι) : ‖block A B‖ ≤ ‖A‖ * ‖B‖ := by
  rw [Matrix.norm_le_iff (by positivity)]
  intro i j
  rw [block, Matrix.of_apply, norm_mul]
  gcongr <;> exact (Matrix.norm_le_iff (norm_nonneg _)).mp le_rfl _ _

omit [DecidableEq ι] in
lemma deriv_block {f : ℝ → EndMat Gen} {g : ℝ → EndMat ι} {a b} {t : ℝ}
    (hf : HasDerivAt f a t) (hg : HasDerivAt g b t) :
    HasDerivAt (fun u => block (f u) (g u))
      (block a (g t) + block (f t) b) t :=
  deriv_mat.mpr fun i j => (deriv_mat.mp hf i.1 j.1).fun_mul (deriv_mat.mp hg i.2 j.2)

namespace Lab

variable (m : Lab) (e : Bool)

/-- Tensor with radial ideal generators. -/
def plus (F : Flow 3 ι) : Flow 3 (Gen × ι) :=
  ⟨F.p, fun t z => right ι (F.b t z) + left ι (m.connect e t z)⟩

namespace Safe
variable {m e} {F : Flow 3 ι} {b : ℝ} (h : m.Safe e F b)
include h

lemma plus_b : PSym m.L 1000 0 (m.plus e F).b :=
  (h.regB.clm _).add (((m.connect_ok e).lower (by decide)).clm _)

lemma plus_wt (k s t : ℝ) {z : Phase 3} (hz : z.2 ≠ 0) :
    (m.plus e F).wt k s t z = block (m.weight e s t z) (F.wt k s t z) := by
  have hr : (m.plus e F).Reg 1000 univ := ⟨h.reg.p, h.plus_b.tc⟩
  have he (u) := (m.extra_reg e).wt_deriv (s := s) (t := u) le_rfl (subset_univ _) hz 0
  simp only [shift_zero] at he
  let Y u := block (m.weight e s u z) (F.wt k s u z)
  have hy : Y s = 1 := by
    unfold Y weight; rw [Flow.wt_self _ _ _ hz, Flow.wt_self _ _ _ hz, block_one]
  suffices Y t = (m.plus e F).wt k s t z * Y s by
    rw [hy, Matrix.mul_one] at this
    exact this.symm
  apply hr.wt_unique (by decide) (subset_univ _) hz k
  intro u _
  apply HasDerivAt.hasDerivWithinAt
  have hb (w) : ((m.plus e F).shift k).b u w =
      left ι ((m.extra e).b u w) + right ι ((F.shift k).b u w) := by
    have hone : right ι 1 = 1 := block_one
    simp only [Flow.shift, plus, extra, map_add, map_smul, hone]
    abel
  have he' : (m.extra e).ray = F.ray := h.ray.symm
  rw [he'] at he
  unfold Y
  rw [hb, Matrix.add_mul, left_def, right_def, block_mul, block_mul,
    Matrix.one_mul, Matrix.one_mul]
  exact deriv_block (he u) (h.reg.wt_deriv (by decide) (subset_univ _) hz k)

lemma plus : m.Safe e (m.plus e F) (b+0.01) where
  p := h.p
  regB := h.plus_b
  decay k hk := by
    obtain ⟨C, hC, hw⟩ := m.weight_bound e
    obtain ⟨D, hD, hd⟩ := h.decay k hk
    refine ⟨C*D, mul_pos hC hD, fun s t ht x hx => ?_⟩
    rw [h.plus_wt k s t (m.Z_ne e s hx)]
    refine (block_norm _ _).trans
      ((mul_le_mul (hw s t x hx) (hd s t ht x hx) (norm_nonneg _) (by positivity)).trans ?_)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht), mul_mul_mul_comm,
      ← Real.exp_add]
    exact le_of_eq (by congr 2; ring)

end Safe
end Lab

/-! ## Regularity upgrade -/

omit [DecidableEq ι] in
lemma norm_mv {𝕜 : Type} [NormedRing 𝕜] (A : Matrix ι κ 𝕜) (v : κ → 𝕜) :
    ‖A.mulVec v‖ ≤ (Fintype.card κ : ℝ) * ‖A‖ * ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  calc
    _ ≤ ∑ j, ‖A i j * v j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : κ, ‖A‖ * ‖v‖ := Finset.sum_le_sum fun j _ =>
      (norm_mul_le _ _).trans (mul_le_mul
        ((Matrix.norm_le_iff (norm_nonneg _)).mp le_rfl _ _)
        (norm_le_pi_norm v j) (norm_nonneg _) (norm_nonneg _))
    _ = _ := by simp [mul_assoc]

lemma decay_linear {r : ℝ} (hr : r < 0) :
    Tendsto (fun n : ℕ => Real.exp (r*n) * (1+n)) atTop (𝓝 0) := by
  have h (s) := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s (-r) (neg_pos.mpr hr)
  simpa only [Function.comp_def, Real.rpow_zero, Real.rpow_one, neg_neg, ← add_mul,
    mul_comm (Real.exp _), add_zero] using
    ((h 0).add (h 1)).comp tendsto_natCast_atTop_atTop

namespace Lab.Safe

variable {m : Lab} {e : Bool} {F : Flow 3 ι} {b : ℝ} (h : m.Safe e F b)
include h

/-- Rule out even linearly-bounded integer-echo-time orbits:
apply backward decay to recover the starting vector. -/
lemma noPoly (hb : b < 0) {k : ℝ} (hk : k ≤ -1) : F.NoPoly (ball 1) m.L k := by
  obtain ⟨D, hD, hd⟩ := h.decay k hk
  refine Flow.noPoly_ball (h.reg.lower (by decide)) ?_
  intro z hz ht v C hc
  rw [h.ray] at ht
  obtain ⟨x, hx, rfl⟩ := m.of_trapped e 0 hz ht
  let z := m.Z e 0 x
  let A : ℝ := Fintype.card ι
  have hdec := (decay_linear (r := b*m.κ*m.L) (by price only [m.pos, m.kpos, hb])).const_mul (A*D*C)
  rw [mul_zero] at hdec
  refine norm_le_zero_iff.mp (ge_of_tendsto hdec (Eventually.of_forall fun n => ?_))
  let s := n * m.L
  have he : F.ray 0 s z = m.Z e s (m.slide 0 s x) := by rw [h.ray]; exact m.traj_Z _ _ _ hx
  have hy := hd s 0 (mul_nonneg (by positivity) m.pos.le) _ (m.slide_ne 0 s hx)
  rw [← he, sub_zero] at hy
  have hv := hc (n : ℤ)
  rw [Int.cast_natCast, abs_of_nonneg (by positivity)] at hv
  calc
    ‖v‖ = ‖(F.wt k s 0 (F.ray 0 s z)).mulVec ((F.wt k 0 s z).mulVec v)‖ := by
      rw [Matrix.mulVec_mulVec, h.reg.wt_symm (by decide) (subset_univ _) hz, Matrix.one_mulVec]
    _ ≤ A * (D * Real.exp (b*m.κ*s)) * (C*(1+n)) :=
      (norm_mv _ _).trans (mul_le_mul
        (mul_le_mul_of_nonneg_left hy (by positivity))
        hv (norm_nonneg _) (by unfold A; positivity))
    _ = _ := by unfold s; ring_nf

/-- Regularity upgrade applicable also after tensor lifting. -/
lemma upgrade (hb : b < 0)
    {y f : ℝ → V 3 ι} {Q}
    (hg : Generator F Q)
    (hy : (HF.H 3 ι).ContOn (-2) y (Icc 0 m.L))
    (he : Eqn (Icc 0 m.L) Q y f)
    (hf : (HF.H 3 ι).ContOn (-1) f (Icc 0 m.L))
    (hj : (HF.H 3 ι).Has (-1) (y m.L - y 0))
    (ho : Exterior (ball 1) (-1) y (Icc 0 m.L)) :
    (HF.H 3 ι).ContOn (-1) y (Icc 0 m.L) := by
  have hr := h.reg.lower (show 24 ≤ _ by decide)
  exact Flow.upgrade hr m.pos (by rw [h.p]; exact m.p_add e)
    h.regB.time (fun _ hk => h.noPoly hb hk.2)
    (fun _ _ _ hc => hg.sign hr hc) hy he hf hj ho

end Lab.Safe

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Crossing
