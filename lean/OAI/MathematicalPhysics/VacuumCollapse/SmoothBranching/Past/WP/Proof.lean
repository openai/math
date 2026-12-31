module

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.WP.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein.CauchyDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Wave.First
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Propagation.PropagateGeometry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Wave.Resid
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.LR.Chart

/-!
# Interior evolution of past developments

Provider for `Past.WP.API`.

We use a comparison `v` also encoding all Cauchy
data (not just through the seam).

* First `Interior` treats generic quasilinear wave systems.
  `Setup` (inputs) → `Sol` (solution on a variable interval with
  continuation criterion), in families (`Family.solve`).
* Apply to reduced Einstein. `Evo.solve`: given WP inputs and `Prepared`
  (choices of gauge and exterior comparison metric), obtain `Slab` (vacuum
  solution on a variable interval with continuation criterion). To feed
  the interior solver, we perform a Cauchy-data correction to the comparison.
* `Freeze`: preparations (comparison and gauge choices) and gauge decay estimates.
* `Finish`: establish decay and global continuation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.WP

set_option autoImplicit false
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix
sb_fix_matrix

open SmoothBranching.Extensions Ultra.Extensions Ultra.NearJet.Extensions

open _root_.Filter _root_.Set Ultra PDE
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
  FastInstances FastInstances.Elementwise FastInstances.Normed

namespace Interior

variable {P E : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Setup (W : Wave P E) (T : ℝ) (p : V 4 → P) (v : V 4 → E) : Prop where
  time : 2 < T
  params (x : V 4) : T ≤ x 0 → ContDiffAt ℝ 80 p x
  cd (x : V 4) : T ≤ x 0 → ContDiffAt ℝ 80 v x
  dom (x : V 4) : T ≤ x 0 → (p x, v x) ∈ W.dom
  resid (x : V 4) : T ≤ x 0 → α x ≤ 0 → W.resid p v =ᶠ[𝓝 x] 0
  seam (x : V 4) : T ≤ x 0 → α x = 0 → (Cone.ofSlice (W.metric p v x)).mono (grad α x)

structure Sol (W : Wave P E) (T : ℝ) (p : V 4 → P) (v : V 4 → E)
    (J : Set ℝ) (u : V 4 → E) : Prop where
  isOpen : IsOpen J
  connected : J.OrdConnected
  mem : T ∈ J
  cd (x : V 4) : x 0 ∈ Ici T ∩ J → ContDiffAt ℝ 63 u x
  dom (x : V 4) : x 0 ∈ Ici T ∩ J → (p x, u x) ∈ W.dom
  resid (x : V 4) : x 0 ∈ Ici T ∩ J → W.resid p u =ᶠ[𝓝 x] 0
  outer (x : V 4) : x 0 ∈ Ici T ∩ J → α x ≤ 0 → u =ᶠ[𝓝 x] v
  data (x : V 4) : x 0 = T → u x = v x ∧ grad u x = grad v x
  through {b : ℝ} (hb : T ≤ b) {K : Set ((P × E) × (Fin 4 → E))}
    (hK : IsCompact K) (hKW : MapsTo Prod.fst K W.dom)
    (hu : ∀ x ∈ slab (J ∩ Icc T b), 0 ≤ α x → ((p x, u x), grad u x) ∈ K) : b ∈ J

structure Family (W : Wave P E) (T : ℝ)
    (p : Hy (V 4 → P)) (v : Hy (V 4 → E)) (p₀ : V 4 → P) (v₀ : V 4 → E) : Prop where
  setup : Ev (Setup W T p v)
  tends {x : Hy (V 4)} {x₀ : V 4} : Near (𝓝 x₀) x → Ev (T ≤ x 0) →
    NearJet 80 p p₀ x x₀ ∧ NearJet 80 v v₀ x x₀
  dom (x : V 4) : T ≤ x 0 → (p₀ x, v₀ x) ∈ W.dom
  resid (x : V 4) : T ≤ x 0 → W.resid p₀ v₀ x = 0

/-! ## Change of variables -/

variable {x z : V 4}

-- x classical coordinates; z torus coordinates

def φ (z : V 4) : V 4 := tx (z 0) ((8 * (z 0 - 2)) • sp z)
def ψ (x : V 4) : V 4 := tx (x 0) ((8 * (x 0 - 2))⁻¹ • sp x)
def A (x : V 4) : Mat 4 4 := jacmat φ (ψ x)
def B (x : V 4) : Mat 4 4 := jacmat ψ x

lemma scale_pos (hx : 2 < x 0) : 0 < 8 * (x 0 - 2) :=
  mul_pos (by norm_num) (sub_pos.mpr hx)

lemma cdt : ContDiff ℝ ∞ (fun z : V 4 => z 0) := contDiff_apply _ _ _

lemma cds : ContDiff ℝ ∞ (fun z : V 4 => 8 * (z 0 - 2)) :=
  contDiff_const.mul (cdt.sub contDiff_const)

lemma cdφ : ContDiff ℝ ∞ φ :=
  cdt.tx (cds.fun_smul contDiff_sp)

lemma cdψ (hx : 2 < x 0) : ContDiffAt ℝ ∞ ψ x :=
  cdt.contDiffAt.tx ((cds.contDiffAt.inv (scale_pos hx).ne').fun_smul contDiff_sp.contDiffAt)

lemma φψ (hx : 2 < x 0) : φ (ψ x) = x := by
  simp only [φ, ψ, tx_zero, sp_tx, smul_inv_smul₀ (scale_pos hx).ne', tx_sp]

lemma ψφ (hz : 2 < z 0) : ψ (φ z) = z := by
  simp only [φ, ψ, tx_zero, sp_tx, inv_smul_smul₀ (scale_pos hz).ne', tx_sp]

lemma late (hx : 2 < x 0) : ∀ᶠ y : V 4 in 𝓝 x, 2 < y 0 :=
  (continuous_apply _).continuousAt.eventually (lt_mem_nhds hx)

lemma right_inv (hx : 2 < x 0) : A x * B x = 1 := by
  have e : φ ∘ ψ =ᶠ[𝓝 x] id := (late hx).mono fun _ => φψ
  rw [A, B, ← jacmat_comp (cdφ.differentiable (by decide) _)
    ((cdψ hx).differentiableAt (by decide)), e.jacmat_eq, jacmat_id]

lemma cdA (hx : 2 < x 0) : ContDiffAt ℝ ∞ A x :=
  (cdφ.contDiffAt.jacmat le_rfl).comp x (cdψ hx)

lemma cdB (hx : 2 < x 0) : ContDiffAt ℝ ∞ B x :=
  (cdψ hx).jacmat le_rfl

lemma A_time (x w : V 4) : (A x *ᵥ w) 0 = w 0 := by
  have e i : A x 0 i = if 0 = i then 1 else 0 := by
    rw [A, jacmat_apply, ← pd_apply (cdφ.differentiable (by decide) _)]
    exact pd_proj 0
  simp [Matrix.mulVec, dotProduct, e]

def row (M : Mat 4 4) (q : Fin 4 → E) : Fin 4 → E :=
  fun i => ∑ a, M a i • q a

lemma cd_row : ContDiff ℝ ∞ (fun z : Mat 4 4 × (Fin 4 → E) => row z.1 z.2) :=
  contDiff_pi.mpr fun i => .sum fun a _ =>
    (contDiff_fst.matrix_elem a i).fun_smul (contDiff_pi.mp contDiff_snd a)

lemma dψ (hx : 2 < x 0) : DifferentiableAt ℝ ψ x :=
  (cdψ hx).differentiableAt (by decide)

lemma grad_row {u : V 4 → E} {f : V 4 → V 4}
    (hf : DifferentiableAt ℝ f x) (hu : DifferentiableAt ℝ u (f x)) :
    grad (u ∘ f) x = row (jacmat f x) (grad u (f x)) := by
  funext i
  rw [grad, pd_comp hu hf, fderiv_apply_eq_sum_pd]
  rfl

def shift (x : V 4) (g : Mat 4 4) (q : Fin 4 → E) : E :=
  ∑ i, ∑ j, g i j • ∑ b, pd i (fun y => B y b j) x • q b

open Finset (smul_sum sum_comm)

lemma principal {u : V 4 → E} (g : Mat 4 4) (hx : 2 < x 0)
    (hu : ContDiffAt ℝ 2 u (ψ x)) :
    wavePrincipal g (u ∘ ψ) x =
      shift x g (grad u (ψ x)) + wavePrincipal (B x * g * (B x)ᵀ) u (ψ x) := by
  have d b : DifferentiableAt ℝ (pd b u) (ψ x) :=
    (hu.pd (m := 1) b le_rfl).differentiableAt (by decide)
  have d' b := (d b).comp x (dψ hx)
  have c b j := ((cdB hx).matrix_elem b j).differentiableAt (by decide)
  have h j : pd j (u ∘ ψ) =ᶠ[𝓝 x] fun y => ∑ b, B y b j • (pd b u ∘ ψ) y := by
    filter_upwards [late hx, (dψ hx).continuousAt.eventually (hu.eventually (by decide))]
      with y hy hu
    exact congrFun (grad_row (dψ hy) (hu.differentiableAt (by decide))) j
  have e i b : pd i (pd b u ∘ ψ) x = ∑ a, B x a i • pd a (pd b u) (ψ x) :=
    congrFun (grad_row (dψ hx) (d b)) i
  simp only [wavePrincipal, (h _).pd_eq, pd_fun_sum (fun b _ => (c b _).fun_smul (d' b)),
    pd_fun_smul (c _ _) (d' _), e, Finset.sum_add_distrib, smul_add]
  refine congrArg₂ (· + ·) rfl ?_
  simp only [smul_sum, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul,
    Finset.sum_smul, smul_smul]
  -- i j b a → b a j i; a b j i → b a j i
  conv_rhs => rw [sum_comm]
  conv_lhs =>
    rw [sum_comm] -- j i b a
    enter [2, j]
    rw [sum_comm] -- b i a
    enter [2, b]
    rw [sum_comm] -- a i
  rw [sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  simp only [mul_rotate _ (g _ _), mul_assoc]

-- Torus equation in z such that its residual equals the x-residual.
-- The parameter now keeps track of x as well.

def tor (W : Wave P E) : Wave (V 4 × P) E where
  dom := {s | 2 < s.1.1 0} ∩ {s | (s.1.2, s.2) ∈ W.dom}
  g s := pull (W.g (s.1.2, s.2)) (A s.1.1)
  F z := W.F ((z.1.1.2, z.1.2), row (B z.1.1.1) z.2) -
    shift z.1.1.1 (W.g (z.1.1.2, z.1.2))⁻¹ z.2
  open_dom := (isOpen_lt continuous_const
    (cdt.continuous.comp continuous_fst.fst)).inter
    (W.open_dom.preimage (continuous_fst.snd.prodMk continuous_snd))
  sliced _ hs := (W.sliced _ hs.2).pull_of_zero
    (Matrix.isUnit_det_of_right_inverse (right_inv hs.1)).ne_zero
    (fun v hv => (A_time _ v).trans hv)
  smooth_g s hs := by
    have c := (cdA hs.1).fun_comp s contDiffAt_fst.fst
    have d := (W.smooth_g.contDiffAt (W.open_dom.mem_nhds hs.2)).fun_comp s
      (contDiffAt_fst.snd.prodMk contDiffAt_snd)
    exact ((c.matrix_transpose.matrix_mul d).matrix_mul c).contDiffWithinAt
  smooth_F z hz := by
    have c := (cdB hz.1.1).fun_comp z contDiffAt_fst.fst.fst
    have h : ContDiffAt ℝ ∞ (fun z => (z.1.1.2, z.1.2)) z :=
      contDiffAt_fst.fst.snd.prodMk contDiffAt_fst.snd
    refine ContDiffAt.contDiffWithinAt (ContDiffAt.sub ((W.smooth_F.contDiffAt
      ((W.open_dom.prod isOpen_univ).mem_nhds (by exact ⟨hz.1.2, trivial⟩))).fun_comp z
        (h.prodMk (cd_row.contDiffAt.fun_comp z (c.prodMk contDiffAt_snd)))) ?_)
    have d := ((W.smooth_g.contDiffAt (W.open_dom.mem_nhds hz.1.2)).fun_comp z h).matrix_inv
      (W.sliced _ hz.1.2).toLorentz.det_ne
    exact .sum fun i _ => .sum fun j _ => (d.matrix_elem i j).fun_smul
      (.sum fun b _ => ((((cdB hz.1.1).matrix_elem b j).pd i le_rfl).fun_comp z
        contDiffAt_fst.fst.fst).fun_smul (contDiffAt_pi.mp contDiffAt_snd b))

lemma tor_resid (W : Wave P E) (hx : 2 < x 0)
    {p : V 4 → P} {r : V 4 → V 4 × P} (hr : r (ψ x) = (x, p x))
    {u : V 4 → E} (hu : ContDiffAt ℝ 2 u (ψ x)) :
    (tor W).resid r u (ψ x) = W.resid p (u ∘ ψ) x := by
  simp only [Wave.resid, Wave.metric, tor, hr, inv_pull,
    Matrix.inv_eq_right_inv (right_inv hx), principal _ hx hu,
    grad_row (dψ hx) (hu.differentiableAt (by decide))]
  rw [sub_sub_eq_add_sub, add_comm]
  rfl

/-! ## Periodic geometry -/

def N (z : V 4) : ℝ := ‖reduce (sp z)‖

-- sample: extend φ periodically, agreeing on a buffer of ‖sp z‖ ≤ 1/4.
-- χ supported in that buffer, equal to one on the main ball.
-- Thus `v ∘ σ` is our comparison on the torus.

structure Buffer where
  sample : V 4 → V 4
  χ : V 4 → ℝ
  cd : ContDiff ℝ ∞ sample
  per : PerOn univ sample
  time z : sample z 0 = z 0
  center (z : V 4) : ‖sp z‖ < 1/3 → sample z = φ z
  cdχ : ContDiff ℝ ∞ χ
  perχ : PerOn univ χ
  one (z : V 4) : N z ≤ 1/8 → ∀ᶠ w in 𝓝 z, χ w = 1
  zero (z : V 4) : 1/4 ≤ N z → ∀ᶠ w in 𝓝 z, χ w = 0

lemma buffer : Nonempty Buffer := by
  have per := isPeriodic_reduce.comp (‖·‖)
  obtain ⟨f, pf, cf, -, ef⟩ := exists_contDiff_periodic_local_id_ball 0
    (r := 1/3) (R := 1) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨χ, pχ, cχ, -, one, zero⟩ := exists_contDiff_cutoff _ _ (per.preimage (Iic (1/8)))
    (isClosed_Iic.preimage continuous_norm_reduce) (per.preimage (Ici (1/4)))
    (isClosed_Ici.preimage continuous_norm_reduce)
    (disjoint_left.mpr fun _ h h' => (by norm_num : (1:ℝ)/8 < 1/4).not_ge (le_trans h' h))
  refine ⟨⟨_, _, cdφ.comp (cdt.tx (cf.comp contDiff_sp)),
    fun t _ => pf.comp (φ ∘ tx t), fun _ => rfl, ?_,
    cχ.comp contDiff_sp, fun _ _ => pχ,
    fun z h => continuous_sp.continuousAt.eventually
      (one.filter_mono (nhds_le_nhdsSet (x := sp z) (by exact h))),
    fun z h => continuous_sp.continuousAt.eventually
      (zero.filter_mono (nhds_le_nhdsSet (x := sp z) (by exact h)))⟩⟩
  intro z hz
  simp only [Function.comp_apply, ef (show sp z ∈ _ by simpa using hz.le), id_eq, tx_sp]

def buf := buffer.some
local notation "σ" => buf.sample
local notation "χ" => buf.χ

lemma norm_ψ (hx : 2 < x 0) (ha : 0 ≤ α x) : ‖sp (ψ x)‖ ≤ 1/8 := by
  rw [ψ, sp_tx, norm_smul, Real.norm_of_nonneg (inv_pos.mpr (scale_pos hx)).le,
    inv_mul_le_iff₀ (scale_pos hx)]
  unfold α LR.t at ha
  exact (norm_le_rad _).trans (by linarith)

lemma σψ (hx : 2 < x 0) (ha : 0 ≤ α x) :
    σ ∘ ψ =ᶠ[𝓝 x] id ∧ ∀ᶠ y in 𝓝 x, χ (ψ y) = 1 := by
  have h := norm_ψ hx ha
  refine ⟨?_, (dψ hx).continuousAt.eventually
    (buf.one _ ((norm_reduce_le_norm _).trans h))⟩
  filter_upwards [late hx, (dψ hx).continuousAt.sp.norm.eventually
    (gt_mem_nhds (h.trans_lt (show _ < 1/3 by norm_num)))] with y hy hyn
  exact (buf.center _ hyn).trans (φψ hy)

lemma central (hz : 2 < z 0) (h : N z ≤ 1/4) :
    ψ (σ z) = reduce4 z ∧ ∀ w, fderiv ℝ σ z w = A (σ z) *ᵥ w := by
  have hn : ‖sp (reduce4 z)‖ < 1/3 := h.trans_lt (by norm_num)
  have e : σ =ᶠ[𝓝 (reduce4 z)] φ :=
    (continuous_sp.norm.continuousAt.eventually (gt_mem_nhds hn)).mono fun _ => buf.center _
  have he : ψ (σ z) = reduce4 z := by
    rw [← buf.per.reduce4 (x := z) trivial, e.eq_of_nhds]
    exact ψφ (z := _) (by exact hz)
  refine ⟨he, fun w => ?_⟩
  rw [A, he, jacmat_mulVec, ← (buf.per.fderiv isOpen_univ).reduce4 (x := z) trivial,
    e.fderiv_eq]

-- Periodic exterior. If N = 1/4 then α (σ z) < 0, so a boundary point
-- always corresponds to α = 0 (at times > 2).

def outer : Set (V 4) := {z | 1/4 ≤ N z} ∪ {z | α (σ z) ≤ 0}

lemma continuous_α : Continuous α :=
  ((continuous_apply _).sub (continuous_rad.comp continuous_sp)).sub continuous_const

lemma α_grad (hx : 2 < x 0) (ha : α x = 0) :
    DifferentiableAt ℝ α x ∧ grad α x ≠ 0 := by
  have hn : sp x ≠ 0 := fun h => by
    rw [α, LR.t, h, rad_zero] at ha
    linarith
  have d : DifferentiableAt ℝ α x :=
    ((cdt.differentiable (by decide) x).sub
      ((differentiableAt_rad hn).comp x (differentiable_sp _))).sub_const _
  refine ⟨d, fun h => ?_⟩
  rw [← tx_sp x] at d h
  have a := hasDerivAt_tx_left d
  have b : HasDerivAt (fun u => α (tx u (sp x))) 1 (x 0) :=
    ((hasDerivAt_id' _).sub_const (rad (sp x))).sub_const 2
  exact zero_ne_one ((congrFun h 0).symm.trans (a.unique b))

lemma cN : Continuous N := continuous_norm_reduce.comp continuous_sp
lemma ca : Continuous (α ∘ σ) := continuous_α.comp buf.cd.continuous
lemma closed_outer : IsClosed outer :=
  (isClosed_le continuous_const cN).union (isClosed_le ca continuous_const)

lemma outer_step {g : V 4 → Mat 4 4} {M : Mat 4 4}
    (hg : g z = pull M (A (σ z))) (hs : Sliced M)
    (hz : 2 < z 0) (ho : z ∈ outer)
    (hm : α (σ z) = 0 → (Cone.ofSlice M).mono (grad α (σ z))) :
    PastStep g outer z := by
  rcases lt_or_ge (1/4) (N z) with h|h
  · exact .of_mem_nhds ((cN.continuousAt.eventually (lt_mem_nhds h)).mono
      fun _ hy => Or.inl hy.le)
  obtain ⟨e, d⟩ := central hz h
  have hx : 2 < (σ z) 0 := (buf.time z).symm ▸ hz
  have ha : α (σ z) ≤ 0 := by
    by_contra! hn
    have hl := norm_ψ hx hn.le
    rw [e] at hl
    exact ho.elim (fun h => (by norm_num : (1:ℝ)/8 < 1/4).not_ge
      (le_trans h hl)) (not_le.mpr hn)
  rcases ha.lt_or_eq with ha|ha
  · exact .of_mem_nhds ((ca.continuousAt.eventually (gt_mem_nhds ha)).mono
      fun _ hy => Or.inr hy.le)
  obtain ⟨da, ne⟩ := α_grad hx ha
  intro w hw hneg
  have ht : (Cone.ofSlice (g z)).time w := ⟨hneg, hw⟩
  rw [hg, Cone.ofSlice_pull _ (fun v => by rw [A_time]), Cone.pull_time] at ht
  have pos := hs.good.mono_dot_pos (hm ha) ne ht
  rw [grad_dot] at pos
  have dc := da.hasFDerivAt.comp z (buf.cd.differentiable (by decide) z).hasFDerivAt
  have dl : HasDerivAt (fun h : ℝ => z - h • w) (-w) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_sub z
  rw [show z = z - (0:ℝ) • w by simp] at dc
  have lim := (dc.comp_hasDerivAt 0 dl).tendsto_slope_zero_right
  simp only [Function.comp_apply, zero_add, zero_smul, sub_zero, ha, ContinuousLinearMap.comp_apply,
    map_neg, d, smul_eq_mul] at lim
  filter_upwards [lim.eventually (gt_mem_nhds (neg_lt_zero.mpr pos)),
    self_mem_nhdsWithin] with h hh (hp : 0 < h)
  exact Or.inr (nonpos_of_mul_nonpos_right hh.le (inv_pos.mpr hp))

/-! ## Periodic input -/

def param (p : V 4 → P) (z : V 4) := (σ z, p (σ z))

-- Residual of comparison, minus the cutoff raw-equation residual.
-- Thus solutions agree with comparison through the exterior (by
-- propagation) and solve the raw equation inside.

def force (W : Wave P E) (p : V 4 → P) (v : V 4 → E) (z : V 4) :=
  (tor W).resid (param p) (v ∘ σ) z - χ z • W.resid p v (σ z)

variable {W : Wave P E} {T : ℝ}

section
variable {p : V 4 → P} {v : V 4 → E}

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
lemma per_param : PerOn univ (param p) :=
  buf.per.comp (fun x => (x, p x))

lemma per_force : PerOn univ (force W p v) :=
  ((tor W).perOn_resid isOpen_univ per_param (buf.per.comp v)).sub
    (buf.perχ.smul (buf.per.comp _))

structure Fine (W : Wave P E) (p : V 4 → P) (v : V 4 → E) (x : V 4) : Prop where
  late : 2 < x 0
  p_ok : ContDiffAt ℝ 80 p x
  v_ok : ContDiffAt ℝ 80 v x
  dom : (p x, v x) ∈ W.dom

lemma Fine.ev (h : Fine W p v x) : ∀ᶠ y in 𝓝 x, Fine W p v y := by
  filter_upwards [Interior.late h.late, h.p_ok.eventually (by decide), h.v_ok.eventually (by decide),
    (h.p_ok.prodMk h.v_ok).continuousAt.eventually (W.open_dom.eventually_mem h.dom)]
    with y a b c d
  exact ⟨a, b, c, d⟩

lemma Setup.fine (h : Setup W T p v) (hz : T ≤ z 0) : Fine W p v (σ z) :=
  have hy : T ≤ σ z 0 := by rwa [buf.time]
  ⟨h.time.trans_le hy, h.params _ hy, h.cd _ hy, h.dom _ hy⟩

lemma Setup.before (h : Setup W T p v) :
    ∃ a < T, ∀ z ∈ slab (Ioi a), Fine W p v (σ z) := by
  let U := {z | Fine W p v (σ z)}
  have hu : IsOpen U := isOpen_iff_mem_nhds.mpr fun _ hz =>
    buf.cd.continuous.continuousAt.eventually (Fine.ev hz)
  let K := slabReps (Icc (T-1) T) \ U
  have hc := (((isCompact_slabReps isCompact_Icc).diff hu : IsCompact K).image
    (continuous_apply (0 : Fin 4))).isClosed
  have hm := hc.isOpen_compl.mem_nhds (x := T) (by
    rintro ⟨z, hz, rfl⟩
    exact hz.2 (h.fine le_rfl))
  obtain ⟨a, ha, hs⟩ := exists_Ioc_subset_of_mem_nhds
    (inter_mem hm (lt_mem_nhds (sub_one_lt T))) (exists_lt T)
  refine ⟨a, ha, fun z hz => ?_⟩
  rcases le_total T (z 0) with ht|ht
  · exact h.fine ht
  obtain ⟨hn, hl⟩ := hs (show z 0 ∈ _ from ⟨hz, ht⟩)
  rw [← buf.per.reduce4 (x := z) trivial]
  by_contra hb
  exact hn ⟨reduce4 z, ⟨reduce4_mem_slabReps ⟨hl.le, ht⟩, hb⟩, rfl⟩

lemma cσ : ContDiffAt ℝ 80 σ z := buf.cd.contDiffAt.of_le (by decide)

namespace Fine

variable (h : Fine W p v (σ z))
include h

lemma param_cd : ContDiffAt ℝ 80 (param p) z :=
  cσ.prodMk (h.p_ok.comp z cσ)

lemma v_cd : ContDiffAt ℝ 80 (v ∘ σ) z :=
  h.v_ok.comp z cσ

lemma dom_tor : (param p z, (v ∘ σ) z) ∈ (tor W).dom := ⟨h.late, h.dom⟩

lemma force_cd : ContDiffAt ℝ 73 (force W p v) z :=
  ((tor W).contDiffAt_resid (by decide) (h.param_cd.of_le (by decide))
    (h.v_cd.of_le (by decide)) h.dom_tor).sub
    ((buf.cdχ.contDiffAt.of_le (by decide)).fun_smul
      ((W.contDiffAt_resid (by decide) (h.p_ok.of_le (by decide))
        (h.v_ok.of_le (by decide)) h.dom).comp z (cσ.of_le (by decide))))

end Fine

def val (T : ℝ) (v : V 4 → E) := slice (v ∘ σ) T
def vel (T : ℝ) (v : V 4 → E) := slice (pd 0 (v ∘ σ)) T

lemma Setup.data (h : Setup W T p v) :
    ∃ I, Ici T ⊆ I ∧
      (tor W).PerData 63 I T (param p) (force W p v) (val T v) (vel T v) := by
  obtain ⟨a, ha, hs⟩ := h.before
  have c x := (h.fine (z := tx T x) le_rfl).v_cd
  have txc (x : V 3) : ContDiffAt ℝ (63+10) (tx T) x := contDiffAt_const.tx contDiffAt_id
  have per := buf.per.comp v
  exact ⟨Ioi a, fun _ ht => ha.trans_le ht, by decide, by decide, isOpen_Ioi,
    ordConnected_Ioi, ha, per_param.mono (subset_univ _), per_force.mono (subset_univ _),
    per T trivial, per.pd isOpen_univ 0 T trivial,
    fun z hz => ((hs z hz).param_cd.of_le (by decide)).contDiffWithinAt,
    fun z hz => (hs z hz).force_cd.contDiffWithinAt,
    contDiff_iff_contDiffAt.mpr fun x => ((c x).of_le (by decide)).comp x (txc x),
    contDiff_iff_contDiffAt.mpr fun x => ((c x).pd 0 (by decide)).comp x (txc x),
    fun x => (h.fine (z := tx T x) le_rfl).dom_tor⟩

/-! ## Outer propagation -/

structure Result (W : Wave P E) (T : ℝ) (p : V 4 → P) (v : V 4 → E) (I J : Set ℝ)
    (u : V 4 → E) : Prop extends Setup W T p v where
  inci : Ici T ⊆ I
  sol : (tor W).ContinuingSol 63 I T (param p) (force W p v) (val T v) (vel T v) J u

lemma step {g : V 4 → Mat 4 4} {b : ℝ} (hb : T ≤ b)
    (hz : z ∈ slab (Icc T b)) (ht : T < z 0) : PastStep g (slab (Icc T b)) z :=
  Propagation.step_neg.mp (Propagation.step_slab (by simp) ordConnected_Icc
    (left_mem_Icc.mpr hb) hz (by simpa))

lemma Setup.dep (h : Setup W T p v) {b : ℝ} (hb : T ≤ b) :
    Depends ((tor W).metric (param p) (v ∘ σ)) (slab (Icc T b) ∩ outer) {z | z 0 = T} := by
  refine Propagation.slab_forward ordConnected_Icc (left_mem_Icc.mpr hb) ?_
    (fun _ hz => (tor W).sliced _ (h.fine hz.1).dom_tor)
    (((tor W).perOn_metric per_param (buf.per.comp v)).mono (subset_univ _))
    ((isClosed_slab isClosed_Icc).inter closed_outer) inter_subset_left
    (fun _ hz => hz.1.1) ?_
  · intro z hz
    have hf := h.fine hz.1
    exact ((tor W).contDiffAt_metric (by decide) hf.param_cd hf.v_cd
      hf.dom_tor).continuousAt.continuousWithinAt
  · intro z hz ht
    have hx := h.fine ht.le
    exact (step hb hz.1 ht).inter
      (outer_step rfl (W.sliced _ hx.dom) (h.time.trans ht) hz.2
        (h.seam _ (by rw [buf.time]; exact ht.le)))

namespace Result

variable {I J : Set ℝ} {u : V 4 → E} (h : Result W T p v I J u)
include h

lemma cd_u (hj : z 0 ∈ J) : ContDiffAt ℝ 63 u z :=
  h.sol.cd.contDiffAt ((isOpen_slab h.sol.isOpen).mem_nhds hj)

lemma eq_resid (hz : z 0 ∈ Ici T ∩ J) (ho : z ∈ outer) :
    (tor W).resid (param p) (v ∘ σ) =ᶠ[𝓝 z] (tor W).resid (param p) u := by
  have e : ∀ᶠ w in 𝓝 z, χ w • W.resid p v (σ w) = 0 := by
    rcases ho with hn | ha
    · filter_upwards [buf.zero _ hn] with w hw using by rw [hw, zero_smul]
    · filter_upwards [buf.cd.continuous.continuousAt.eventually
        (h.resid _ (by rw [buf.time]; exact hz.1) ha)] with w hw using by
          rw [hw, Pi.zero_apply, smul_zero]
  filter_upwards [e, (isOpen_slab h.sol.isOpen).eventually_mem hz.2] with w he hw
  rw [h.sol.resid hw, force, he, sub_zero]

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ E] [FinitePropagation]

lemma agree (hz : z 0 ∈ Ici T ∩ J) (ho : z ∈ outer) :
    u =ᶠ[𝓝 z] v ∘ σ := by
  let K := slab (Icc T (z 0)) ∩ outer
  have hj {w} (hw : w ∈ K) : w 0 ∈ J :=
    h.sol.ordConnected.out h.sol.mem hz.2 hw.1
  have hf {w} (hw : w ∈ K) := h.fine hw.1.1
  have hr w (hw : w ∈ K) := h.eq_resid ⟨hw.1.1, hj hw⟩ hw.2
  refine (Wave.nhds_unique (tor W) (h.dep hz.1)
    (isClosed_eq (continuous_apply _) continuous_const)
    (fun _ hw => (hf hw).param_cd.of_le (by decide))
    (fun _ hw => (hf hw).v_cd.of_le (by decide))
    (fun _ hw => (h.cd_u (hj hw)).of_le (by decide))
    (fun _ hw => (hf hw).dom_tor) (fun _ hw => h.sol.dom _ (hj hw))
    hr ?_ z ⟨right_mem_Icc.mpr hz.1, ho⟩).symm
  rintro w ⟨hw, (ht : w 0 = T)⟩
  exact Wave.local_unique (tor W) ((hf hw).param_cd.of_le (by decide))
    ((hf hw).v_cd.of_le (by decide)) ((h.cd_u (hj hw)).of_le (by decide))
    (hf hw).dom_tor (h.sol.dom _ (hj hw)) (hr w hw)
    (by rw [ht, h.sol.slice_val]; exact .rfl)
    (by rw [ht, h.sol.slice_der]; exact .rfl)

/-! ## Return to the cone -/

def field (v u : V 4 → E) (x : V 4) :=
  if α x ≤ 0 then v x else u (ψ x)

lemma interface_eq (hx : x 0 ∈ Ici T ∩ J) (ha : α x = 0) :
    u ∘ ψ =ᶠ[𝓝 x] v := by
  have ht := h.time.trans_le hx.1
  have e := (σψ ht ha.ge).1
  have ey : ψ x ∈ outer := Or.inr (by
    show α (σ (ψ x)) ≤ 0
    rw [show σ (ψ x) = x from e.eq_of_nhds, ha])
  exact ((h.agree (by exact hx) ey).comp_tendsto (dψ ht).continuousAt).trans
    (e.fun_comp v)

lemma inside (hx : x 0 ∈ Ici T ∩ J) (ha : 0 ≤ α x) :
    field v u =ᶠ[𝓝 x] u ∘ ψ := by
  rcases ha.eq_or_lt with e|e
  · filter_upwards [h.interface_eq hx e.symm] with y hy
    exact ite_eq_right_iff.mpr fun _ => hy.symm
  · filter_upwards [continuous_α.continuousAt.eventually (lt_mem_nhds e)] with y hy
    exact ite_eq_right hy.not_ge

lemma outside (hx : x 0 ∈ Ici T ∩ J) (ha : α x ≤ 0) :
    field v u =ᶠ[𝓝 x] v := by
  rcases ha.eq_or_lt with e|e
  · exact (h.inside hx e.ge).trans (h.interface_eq hx e)
  · filter_upwards [continuous_α.continuousAt.eventually (gt_mem_nhds e)] with y hy
    exact ite_eq_left hy.le

lemma field_cd (hx : x 0 ∈ Ici T ∩ J) : ContDiffAt ℝ 63 (field v u) x := by
  rcases le_total (α x) 0 with ha|ha
  · exact ((h.cd x hx.1).of_le (by decide)).congr_of_eventuallyEq (h.outside hx ha)
  · exact ((h.cd_u (z := ψ x) hx.2).comp x
      ((cdψ (h.time.trans_le hx.1)).of_le (by decide))).congr_of_eventuallyEq (h.inside hx ha)

lemma field_dom (hx : x 0 ∈ Ici T ∩ J) : (p x, field v u x) ∈ W.dom := by
  rcases le_total (α x) 0 with ha|ha
  · rw [(h.outside hx ha).eq_of_nhds]
    exact h.dom x hx.1
  · have hd : (p (σ (ψ x)), u (ψ x)) ∈ W.dom := (h.sol.dom (ψ x) hx.2).2
    rw [show σ (ψ x) = x from (σψ (h.time.trans_le hx.1) ha).1.eq_of_nhds] at hd
    rw [(h.inside hx ha).eq_of_nhds]
    exact hd

lemma field_resid (hx : x 0 ∈ Ici T ∩ J) :
    W.resid p (field v u) =ᶠ[𝓝 x] 0 := by
  rcases le_total (α x) 0 with ha|ha
  · exact (W.resid_congr .rfl (h.outside hx ha)).trans (h.resid x hx.1 ha)
  refine (W.resid_congr .rfl (h.inside hx ha)).trans ?_
  have ht := h.time.trans_le hx.1
  obtain ⟨e, c⟩ := σψ ht ha
  have ev : (v ∘ σ) ∘ ψ =ᶠ[𝓝 x] v := e.fun_comp v
  have ctv := (h.fine (z := ψ x) hx.1).v_cd
  filter_upwards [late ht, e, c, (dψ ht).continuousAt.eventually (ctv.eventually (by decide)),
    W.resid_congr (p := p) .rfl ev,
    (isOpen_slab h.sol.isOpen).eventually_mem (show x ∈ _ from hx.2)]
    with y hy (ey : σ (ψ y) = y) cy cv hv hj
  have hr : param p (ψ y) = (y, p y) := by rw [param, ey]
  rw [← tor_resid W hy hr ((h.cd_u (z := ψ y) hj).of_le (by decide)),
    h.sol.resid (show ψ y ∈ _ from hj),
    force, cy, one_smul, tor_resid W hy hr (cv.of_le (by decide)), hv, ey, sub_self]
  rfl

lemma field_data (he : x 0 = T) : field v u x = v x ∧ grad (field v u) x = grad v x := by
  have hx : x 0 ∈ Ici T ∩ J := he.symm ▸ ⟨self_mem_Ici, h.sol.mem⟩
  rcases le_total (α x) 0 with ha|ha
  · exact ⟨(h.outside hx ha).eq_of_nhds, grad_congr (h.outside hx ha)⟩
  have ht := h.time.trans_le hx.1
  have ev : (v ∘ σ) ∘ ψ =ᶠ[𝓝 x] v := (σψ ht ha).1.fun_comp v
  have cv := (h.fine (z := ψ x) hx.1).v_cd.differentiableAt (by decide)
  have cu := (h.cd_u (z := ψ x) hx.2).differentiableAt (by decide)
  have hz : ψ x 0 = T := he
  have he' : slice (pd 0 u) (ψ x 0) = slice (pd 0 (v ∘ σ)) (ψ x 0) := by
    rw [hz, h.sol.slice_der]; rfl
  obtain ⟨e, d⟩ := eq_jet_of_slice cu cv (by rw [hz, h.sol.slice_val]; exact .rfl)
    (by simpa only [slice_sp] using congrFun he' (sp (ψ x)))
  · rw [(h.inside hx ha).eq_of_nhds, grad_congr (h.inside hx ha), ← ev.eq_of_nhds,
      ← grad_congr ev, grad_row (dψ ht) cu, grad_row (dψ ht) cv, d]
    exact ⟨e, rfl⟩

/-! ## Continuation -/

lemma branch {b : ℝ} (hz : z 0 ∈ J ∩ Icc T b) :
    ∃ w : V 4 → E, u =ᶠ[𝓝 z] w ∘ σ ∧ DifferentiableAt ℝ w (σ z) ∧
      (w = v ∨ (w = field v u ∧ σ z ∈ slab (J ∩ Icc T b) ∧ 0 ≤ α (σ z))) := by
  have ht : z 0 ∈ Ici T ∩ J := ⟨hz.2.1, hz.1⟩
  have hx : σ z 0 ∈ Ici T ∩ J := by rwa [buf.time]
  by_cases ho : z ∈ outer
  · exact ⟨v, h.agree ht ho, (h.cd _ hx.1).differentiableAt (by decide), Or.inl rfl⟩
  have hn : N z < 1/4 := lt_of_not_ge fun he => ho (Or.inl he)
  have ha : 0 ≤ α (σ z) := le_of_not_gt fun he => ho (Or.inr he.le)
  refine ⟨_, ?_, (h.field_cd hx).differentiableAt (by decide),
    Or.inr ⟨rfl, show σ z 0 ∈ J ∩ Icc T b by rwa [buf.time], ha⟩⟩
  refine EventuallyEq.trans ?_ (((h.inside hx ha).symm).comp_tendsto
    buf.cd.continuous.continuousAt)
  filter_upwards [late (h.time.trans_le ht.1), cN.continuousAt.eventually (gt_mem_nhds hn),
    (isOpen_slab h.sol.isOpen).eventually_mem hz.1] with y hy hn hj
  rw [Function.comp_apply, Function.comp_apply, (central hy hn.le).1, h.sol.per.reduce4 hj]

lemma coneSol : Sol W T p v J (field v u) := by
  refine ⟨h.sol.isOpen, h.sol.ordConnected, h.sol.mem, fun _ => h.field_cd,
    fun _ => h.field_dom, fun _ => h.field_resid, fun _ => h.outside, fun _ => h.field_data, ?_⟩
  intro b hb K hK hKW hu
  -- Enlarge K by the original comparison states at σ(z)
  let state (w : V 4 → E) (x : V 4) := ((p x, w x), grad w x)
  let D := K ∪ (state v ∘ σ) '' slab (Icc T b)
  have hd : IsCompact D := by
    refine hK.union (((buf.per.comp (state v)).mono (subset_univ _)).isCompact_image
      isCompact_Icc fun z hz => ?_)
    have hf := h.fine hz.1
    exact (((hf.p_ok.prodMk hf.v_ok).continuousAt.prodMk
      ((hf.v_ok.grad (k := 0) (by decide)).continuousAt)).comp
        buf.cd.continuous.continuousAt).continuousWithinAt
  have hd' : MapsTo Prod.fst D W.dom := by
    rintro s (hs|⟨z, hz, rfl⟩)
    · exact hKW hs
    · exact (h.fine hz.1).dom
  -- Pair with σ and its Jacobian
  have per : PerOn univ (jacmat σ) := by
    refine PerOn.mk fun z hz n => (matCL 4 4).injective ?_
    rw [matCL_jacmat, matCL_jacmat, (buf.per.fderiv isOpen_univ).add_latt4 hz]
  let R := (fun z => (σ z, jacmat σ z)) '' slab (Icc T b)
  have hr : IsCompact R :=
    ((buf.per.prodMk per).mono (subset_univ _)).isCompact_image isCompact_Icc fun _ _ =>
      (buf.cd.contDiffAt.prodMk (buf.cd.contDiffAt.jacmat le_rfl)).continuousAt.continuousWithinAt
  let read (s : (V 4 × Mat 4 4) × ((P × E) × (Fin 4 → E))) :=
    (((s.1.1, s.2.1.1), s.2.1.2), row s.1.2 s.2.2)
  have c : Continuous read :=
    ((continuous_fst.fst.prodMk continuous_snd.fst.fst).prodMk continuous_snd.fst.snd).prodMk
      (cd_row.continuous.comp (continuous_fst.snd.prodMk continuous_snd.snd))
  refine h.sol.through (h.inci hb) hb (PerOn.const (1:ℝ)) contDiffOn_const
    (fun _ _ h => (h rfl).elim) ((hr.prod hd).image c) ?_ ?_
  · rintro _ ⟨⟨a, s⟩, ⟨ha, hs⟩, rfl⟩
    obtain ⟨z, hz, rfl⟩ : a ∈ R := ha
    exact ⟨(h.fine hz.1).late, hd' hs⟩
  · intro z hz _
    obtain ⟨w, e, d, hw⟩ := h.branch hz
    have hm : state w (σ z) ∈ D := by
      rcases hw with rfl|⟨rfl, hx, ha⟩
      · exact Or.inr ⟨z, hz.2, rfl⟩
      · exact Or.inl (hu _ hx ha)
    rw [e.eq_of_nhds, grad_congr e, grad_row (buf.cd.differentiable (by decide) z) d]
    exact ⟨(_, state w (σ z)), ⟨⟨z, hz.2, rfl⟩, hm⟩, rfl⟩

end Result

lemma Setup.slice_grad (h : Setup W T p v) :
    slice (grad (v ∘ σ)) T = Wave.First.cauchyGrad (val T v) (vel T v) := by
  funext x i
  cases i using Fin.cases with
  | zero => rfl
  | succ j =>
    have c := (h.fine (z := tx T x) le_rfl).v_cd
    exact (pd_tx_right (c.differentiableAt (by decide)) j).symm

end

/-! ## Startup from a limit solution -/

variable {p : Hy (V 4 → P)} {v : Hy (V 4 → E)} {p₀ : V 4 → P} {v₀ : V 4 → E}

lemma near_resid {y : Hy (V 4)} {y₀ : V 4}
    (hd : (p₀ y₀, v₀ y₀) ∈ W.dom)
    (hp : NearJet 80 p p₀ y y₀) (hv : NearJet 80 v v₀ y y₀) :
    NearJet 73 (W.resid p v) (W.resid p₀ v₀) y y₀ := by
  have h := (hp.prodMk hv).of_le (show 73 ≤ 80 by decide)
  have ha := h.post (((W.smooth_g.contDiffAt (W.open_dom.mem_nhds hd)).matrix_inv
    (W.sliced _ hd).toLorentz.det_ne).of_le (by decide))
  exact (ha.wavePrincipal hv (by decide)).sub
    ((h.prodMk (hv.grad (by decide))).post ((W.smooth_F.contDiffAt
      ((W.open_dom.prod isOpen_univ).mem_nhds (by exact ⟨hd, trivial⟩))).of_le (by decide)))

namespace Family

variable (h : Family W T p v p₀ v₀)
include h

lemma time : 2 < T := ev_const.mp (h.setup.mono fun hs => hs.time)

lemma fine₀ (hz : T ≤ z 0) : Fine W p₀ v₀ (σ z) := by
  have hx : T ≤ σ z 0 := by rwa [buf.time]
  have t := h.tends (.const (σ z)) (.of_forall hx)
  exact ⟨h.time.trans_le hx, t.1.cd₀, t.2.cd₀, h.dom _ hx⟩

lemma tends_buf {y : Hy (V 4)} {y₀ : V 4} (hy : Near (𝓝 y₀) y) (ht : Ev (T ≤ y 0)) :
    NearJet 80 (param p) (param p₀) y y₀ ∧
    NearJet 80 (v ∘ σ) (v₀ ∘ σ) y y₀ ∧
    NearJet 73 (force W p v) (force W p₀ v₀) y y₀ := by
  have c := cσ.nearJet (n := 80) hy
  obtain ⟨hp, hv⟩ := h.tends c.near (ht.mono fun ht => by rwa [buf.time])
  have hf := h.fine₀ ((Near.const T).le (hy.apply 0) ht)
  have a := c.prodMk (c.andThen hp)
  have b := c.andThen hv
  exact ⟨a, b, (near_resid hf.dom_tor a b).sub
    (((buf.cdχ.contDiffAt.of_le (by decide)).nearJet hy).smul
      ((c.of_le (by decide)).andThen (near_resid hf.dom hp hv)))⟩

lemma base : Wave.First.Base (tor W) 63 T
    (param p) (force W p v) (val T v) (vel T v)
    (param p₀) (force W p₀ v₀) (v₀ ∘ σ) where
  per_u := buf.per.comp _
  per_p := per_param
  per_r := per_force
  cd _ ht := (h.fine₀ ht).v_cd.of_le (by decide)
  dom _ ht := (h.fine₀ ht).dom_tor
  resid z ht := by rw [force, h.resid _ (by rw [buf.time]; exact ht), smul_zero, sub_zero]
  param hy ht := by
    have r := h.tends_buf hy ht
    exact ⟨r.1.of_le (by decide), r.2.2⟩
  slice_jet {x x₀} hx := by
    have c : NearJet 73 (tx T) (tx T) x x₀ :=
      (contDiffAt_const.tx contDiffAt_id).nearJet hx
    have b := (h.tends_buf c.near (.of_forall (by exact le_rfl))).2.1
    exact ⟨c.andThen (b.of_le (by decide)),
      (c.andThen (b.grad (by decide))).congr (h.setup.mono fun hs =>
        EventuallyEq.of_eq hs.slice_grad) .rfl⟩

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ E] [FinitePropagation]
  [VarSymAPI] [GalerkinAPI] [Wave.ReductionAPI] [Gate.StressAPI]

theorem solve :
    ∃ (J : Hy (Set ℝ)) (u : Hy (V 4 → E)),
      Ev (Sol W T p v J u) ∧
      ∀ {x : Hy (V 4)} {x₀ : V 4}, Near (𝓝 x₀) x → T < x₀ 0 →
        Ev (x 0 ∈ J) ∧ NearJet 63 u v₀ x x₀ := by
  obtain ⟨I, hI⟩ := ev_exists.mp (h.setup.mono fun hs => hs.data)
  obtain ⟨J, u, hu, t⟩ := h.base.solve (by decide) hI.right hI.left
  have r : Ev (Result W T p v I J u) :=
    ((h.setup.and hI.left).and hu).mono fun h => ⟨h.1.1, h.1.2, h.2⟩
  refine ⟨J, Result.field v u, r.mono fun h => h.coneSol, ?_⟩
  intro x x₀ hx ht
  have hl := h.time.trans ht
  have c : NearJet 63 ψ ψ x x₀ := ((cdψ hl).of_le (by decide)).nearJet hx
  obtain ⟨he, j⟩ := t c.near ht
  have ht' := (hx.apply 0).ev (le_mem_nhds ht)
  have hj : Ev (x 0 ∈ Ici T ∩ J) := ht'.and he
  refine ⟨he, ?_⟩
  have hsplit : Ev (0 ≤ α x ∨ α x ≤ 0) := .of_forall (le_total ..)
  rcases ev_or.mp hsplit with ha|ha
  · have ha₀ := (Near.const 0).le (hx.map continuous_α.continuousAt) ha
    exact (c.andThen j).congr (((r.and hj).and ha).mono fun h =>
      (h.1.1.inside h.1.2 h.2).symm) ((σψ hl ha₀).1.fun_comp v₀)
  · exact ((h.tends hx ht').2.of_le (by decide)).congr
      (((r.and hj).and ha).mono fun h => (h.1.1.outside h.1.2 h.2).symm) .rfl

end Family
end Interior

/-! ## Einstein evolution -/

section
open PDE.Ein

abbrev GaugeFn := V 4 → V 4

/-- Comparison fields compatible with the exterior (but not necessarily
solving the equation inside). -/
structure Comparison (k : ℕ∞ω) (T : ℝ) (e : MetricFn) (b : GaugeFn) (v : MetricFn) :
    Prop where
  gauge (x : V 4) : T ≤ x 0 → ContDiffAt ℝ k b x
  cd (x : V 4) : T ≤ x 0 → ContDiffAt ℝ k v x
  sliced (x : V 4) : T ≤ x 0 → ∀ᶠ y in 𝓝 x, Sliced (v y)
  agree (x : V 4) : T ≤ x 0 → α x ≤ 0 →
    b =ᶠ[𝓝 x] LR.H e ∧ v =ᶠ[𝓝 x] e

structure Prepared (k : ℕ) (T : ℝ) (g : MetricFn) (e : Hy MetricFn)
    (b : Hy GaugeFn) (v : Hy MetricFn) : Prop where
  cmp : Ev (Comparison k T e b v)
  tends {x : Hy (V 4)} {x₀ : V 4} : Near (𝓝 x₀) x → Ev (T ≤ x 0) →
    NearJet k b (LR.H g) x x₀ ∧ NearJet k v g x x₀

structure Slab (T : ℝ) (d : Data) (e : MetricFn) (b : GaugeFn)
    (I : Set ℝ) (u : MetricFn) : Prop where
  isOpen : IsOpen I
  connected : I.OrdConnected
  mem : T ∈ I
  vacuum (x : V 4) : x 0 ∈ Ici T ∩ I → VacuumAt 63 u x
  gauge (x : V 4) : x 0 ∈ Ici T ∩ I → LR.H u =ᶠ[𝓝 x] b
  agree (x : V 4) : x 0 ∈ Ici T ∩ I → α x ≤ 0 → u =ᶠ[𝓝 x] e
  data : Coord.sliceData u T = d
  through {a : ℝ} (ha : T ≤ a) {K : Set (Mat 4 4 × (Fin 4 → Mat 4 4))}
    (hc : IsCompact K) (hs : ∀ z ∈ K, Sliced z.1)
    (hk : ∀ x ∈ slab (I ∩ Icc T a), 0 ≤ α x → (u x, grad u x) ∈ K) : a ∈ I

variable {T : ℝ} {x : V 4} {d : Data} {e v u g : MetricFn} {b : GaugeFn}

open Interior (continuous_α)

def region (T a : ℝ) := slab (Icc T a) ∩ {x | 0 ≤ α x}

lemma compact_region (T a : ℝ) : IsCompact (region T a) := by
  refine ((isCompact_Icc (a := T) (b := a)).prod (isCompact_closedBall 0 a) |>.image
    (continuous_fst.tx continuous_snd)).of_isClosed_subset
      ((isClosed_slab isClosed_Icc).inter (isClosed_le continuous_const continuous_α)) ?_
  rintro x ⟨hx, (ha : 0 ≤ α x)⟩
  have hl := sub_nonneg.mp ha
  have h : rad (sp x) ≤ x 0 := by change 2 ≤ x 0 - _ at hl; linarith
  exact ⟨(x 0, sp x), ⟨hx, mem_closedBall_zero_iff.mpr
    (((norm_le_rad _).trans h).trans hx.2)⟩, tx_sp x⟩

namespace Evo

/-- Propagate a vanishing condition from the bottom and exterior. -/
lemma propagate [FinitePropagation] (g : MetricFn) (Good Zero : V 4 → Prop)
    (step : ∀ K B, Depends g K B → (∀ x ∈ K, Good x) → (∀ x ∈ K ∩ B, Zero x) →
      ∀ x ∈ K, Zero x)
    {a : ℝ} (ha : T ≤ a)
    (ok : ∀ y ∈ slab (Icc T a), ∀ᶠ z in 𝓝 y, Good z)
    (hd : ∀ y : V 4, y 0 = T → Zero y)
    (he : ∀ y ∈ slab (Icc T a), α y ≤ 0 → Zero y)
    (hx : x 0 = a) (hc : ContinuousAt g x) (hs : Sliced (g x)) :
    ∀ᶠ y in 𝓝 x, Zero y := by
  have dep : Depends g (region T a) ({y | y 0 = T} ∪ {y | α y ≤ 0}) := by
    refine Depends.forward (compact_region ..) fun y hy => ?_
    rcases hy.1.1.eq_or_lt with h|h
    · exact Or.inr (Or.inl h.symm)
    rcases (show 0 ≤ α y from hy.2).eq_or_lt with e|e
    · exact Or.inr (Or.inr e.ge)
    exact Or.inl ((Interior.step ha hy.1 h).inter (.of_mem_nhds
      (continuous_α.continuousAt.eventually (le_mem_nhds e))))
  have z := step _ _ dep (fun y hy => (ok y hy.1).self_of_nhds)
    (fun y hy => hy.2.elim (hd y) (he y hy.1.1))
  subst a
  obtain ⟨K, hK, sub, h⟩ := Depends.germ hc hs (ok x ⟨ha, le_rfl⟩)
  refine (eventually_mem_set.mpr hK).mono (step _ _ h (fun _ hy => sub hy) ?_)
  intro y hy
  have h' : y ∈ slab (Icc T (x 0)) :=
    (show y 0 ∈ Icc T (x 0) by rw [show y 0 = x 0 from hy.2]; exact ⟨ha, le_rfl⟩)
  exact (le_total (α y) 0).elim (he y h') fun e => z y ⟨h', e⟩

def negTarget (y : V 4) := target (-y)
def S (b : GaugeFn) := negTarget ∘ b

lemma cdS : ContDiff ℝ ∞ negTarget :=
  contDiff_id.neg.prodMk contDiff_const

lemma C_zero : C (S b) g x = 0 ↔ LR.H g x = b x := by
  rw [C, S, Function.comp_apply, negTarget, gauge_target, ← sub_eq_add_neg, sub_eq_zero]
  rfl

abbrev Params := Settings × (Fin 4 → Settings)

def par (b : GaugeFn) (x : V 4) : Params := (S b x, grad (S b) x)

abbrev proj : Mat 4 4 →L[ℝ] Mat 4 4 := symmMat

def W : Wave Params (Mat 4 4) where
  dom := {z | Sliced (symmMat z.2)}
  g z := symmMat z.2
  F z := Ein.P z.1.1.1 z.1.1.2 (symmMat z.1.2) z.2
  sliced _ := id
  smooth_g := (proj.contDiff.fun_comp contDiff_snd).contDiffOn
  open_dom := isOpen_iff_mem_nhds.mpr fun _ (h : Sliced _) =>
    ((proj.continuous.comp continuous_snd).continuousAt.eventually h.eventually_symm).mono
      fun _ h => h (isSymm_symmMat _)
  smooth_F z hz :=
    (P_cd contDiffAt_fst.fst.fst contDiffAt_fst.fst.snd
      (proj.contDiff.contDiffAt.fun_comp z contDiffAt_fst.snd) contDiffAt_snd
      (show Sliced _ from hz.1).toLorentz.det_ne).contDiffWithinAt

lemma W_dom (hs : Sliced (g x)) : (par b x, g x) ∈ W.dom :=
  show Sliced (symmMat (g x)) by rwa [symmMat_of_isSymm hs.isSymm]

lemma W_resid (hs : (g x).IsSymm) :
    W.resid (par b) g x = FΛ 0 (S b) g x := by
  simp only [Wave.resid, Wave.metric, W, symmMat_of_isSymm hs, FΛ_zero, par, F]

lemma metric_at {k : ℕ∞ω} (c : ContDiffAt ℝ k g x) (s : ∀ᶠ y in 𝓝 x, Sliced (g y)) :
    Coord.IsMetricAt k g x :=
  ⟨c, s.mono fun _ h => h.isSymm, s.self_of_nhds.toLorentz.det_ne⟩

lemma W_vacuum [Reduction] (hv : VacuumAt 100 g x)
    (hS : ContDiffAt ℝ 1 (S b) x) (hb : b =ᶠ[𝓝 x] LR.H g) :
    W.resid (par b) g =ᶠ[𝓝 x] 0 := by
  filter_upwards [hv.cd.eventually (by decide), hv.sliced.eventually_nhds,
    hb.symm.eventuallyEq_nhds, hS.eventually (by decide), hv.ricci] with y c s he cs r
  rw [W_resid s.self_of_nhds.isSymm, Pi.zero_apply,
    ← ricci_iff 0 cs (metric_at (c.of_le (by decide)) s) (he.mono fun _ h => C_zero.mpr h),
    r, zero_smul]

-- Bottom data as three equalities

structure Bottom (T : ℝ) (d : Data) (b : GaugeFn) (v : MetricFn) : Prop where
  h : dataH (slice v T) = d.h
  k : dataK (slice v T) (slice (pd 0 v) T) = d.k
  c : dataC (slice (S b) T) (slice v T) (slice (pd 0 v) T) = 0

structure EvolutionData (T : ℝ) (d : Data) (e : MetricFn) (b : GaugeFn)
    (v : MetricFn) : Prop extends Comparison 81 T e b v where
  time : 2 < T
  ext : Ext T d e
  data : ∀ x, d.VacAt x
  bottom : Bottom T d b v

namespace EvolutionData
variable (h : EvolutionData T d e b v)
include h

lemma settings (hx : T ≤ x 0) : ContDiffAt ℝ 81 (S b) x :=
  (cdS.contDiffAt.of_le (by decide)).comp x (h.gauge x hx)

lemma setup [Reduction] : Interior.Setup W T (par b) v where
  time := h.time
  params x hx := ((h.settings hx).of_le (by decide)).prodMk ((h.settings hx).grad le_rfl)
  cd x hx := (h.cd x hx).of_le (by decide)
  dom _ hx := W_dom (h.sliced _ hx).self_of_nhds
  resid x hx ha := (W.resid_congr .rfl (h.agree x hx ha).2).trans
    (W_vacuum (h.ext.vacuum _ hx (ha.trans zero_le_one))
      ((h.settings hx).of_le (by decide)) (h.agree x hx ha).1)
  seam x hx ha := by
    change (Cone.ofSlice (symmMat (v x))).mono _
    rw [symmMat_of_isSymm (h.sliced _ hx).self_of_nhds.isSymm,
      (h.agree x hx ha.le).2.eq_of_nhds]
    exact h.ext.seam x hx ha

end EvolutionData

def sk : Mat 4 4 →L[ℝ] Mat 4 4 := proj - .id ℝ _

lemma sk_iff (M) : sk M = 0 ↔ M.IsSymm :=
  (sub_eq_zero (a := symmMat M) (b := M)).trans
    ⟨fun h => by rw [← h]; exact isSymm_symmMat _, symmMat_of_isSymm⟩

variable {I : Set ℝ}

/-! ### Verification that interior solutions give the required metric

First use propagation to recover symmetry. Then `F` vanishes and
we propagate gauge constraints, verifying genuine vacuum.
-/

structure Path (T : ℝ) (d : Data) (e : MetricFn) (b : GaugeFn)
    (v : MetricFn) (I : Set ℝ) (u : MetricFn) : Prop
    extends EvolutionData T d e b v where
  sol : Interior.Sol W T (par b) v I u

namespace Path

variable (h : Path T d e b v I u)
include h

lemma sub (hx : x 0 ∈ I) {y : V 4} (hy : y ∈ slab (Icc T (x 0))) :
    y 0 ∈ Ici T ∩ I :=
  ⟨hy.1, h.sol.connected.out h.sol.mem hx hy⟩

lemma mem (hx : x 0 = T) : x 0 ∈ Ici T ∩ I :=
  hx.symm ▸ ⟨self_mem_Ici, h.sol.mem⟩

lemma outer_eq (hx : x 0 ∈ Ici T ∩ I) (ha : α x ≤ 0) :
    u =ᶠ[𝓝 x] e :=
  (h.sol.outer _ hx ha).trans (h.agree x hx.1 ha).2

lemma bottom_u : Bottom T d b u := by
  have eu : slice u T = slice v T := funext fun x => (h.sol.data (tx T x) rfl).1
  have ed : slice (pd 0 u) T = slice (pd 0 v) T :=
    funext fun x => congrFun (h.sol.data (tx T x) rfl).2 0
  constructor
  · rw [eu]; exact h.bottom.h
  · rw [eu, ed]; exact h.bottom.k
  · rw [eu, ed]; exact h.bottom.c

lemma sym_g (hx : x 0 ∈ Ici T ∩ I) : ∀ᶠ y in 𝓝 x, Sliced (proj (u y)) :=
  ((proj.continuous.continuousAt.comp (h.sol.cd x hx).continuousAt).eventually
    (show Sliced _ from h.sol.dom x hx).eventually_symm).mono
      fun _ h => h (isSymm_symmMat _)

variable [FinitePropagation]

lemma sliced_u (hx : x 0 ∈ Ici T ∩ I) : ∀ᶠ y in 𝓝 x, Sliced (u y) := by
  let g y := proj (u y)
  let f y := sk (u y)
  let Zero y := f y = 0 ∧ grad f y = 0
  suffices hz : ∀ᶠ y in 𝓝 x, Zero y by
    filter_upwards [hz, h.sym_g hx] with y hy hs
    rw [← symmMat_of_isSymm ((sk_iff _).mp hy.1)]
    exact hs
  have ok {y : V 4} (hy : y 0 ∈ Ici T ∩ I) (e : u y = v y ∧ grad u y = grad v y) : Zero y := by
    have z : (fun w => sk (v w)) =ᶠ[𝓝 y] fun _ => 0 :=
      (h.sliced y hy.1).mono fun _ hs => (sk_iff _).mpr hs.isSymm
    refine ⟨(congrArg sk e.1).trans z.eq_of_nhds, ?_⟩
    unfold f
    rw [grad_clm _ ((h.sol.cd y hy).differentiableAt (by decide)), e.2,
      ← grad_clm _ ((h.cd y hy.1).differentiableAt (by decide)), grad_congr z, grad_const]
  refine propagate g (fun y => ContDiffAt ℝ 1 g y ∧ Sliced (g y) ∧
    ContDiffAt ℝ 2 f y ∧ wavePrincipal (g y)⁻¹ f y = 0) Zero ?_ hx.1 ?_
      (fun y e => ok (h.mem e) (h.sol.data y e)) ?_ rfl
      (proj.continuous.continuousAt.comp (h.sol.cd x hx).continuousAt)
      (h.sym_g hx).self_of_nhds
  · intro K B dep hk
    exact dep.zero (fun y hy => (hk y hy).1) (fun y hy => (hk y hy).2.1)
      (fun y hy => (hk y hy).2.2.1) (continuousOn_const (c := 0))
      (fun y hy => by rw [(hk y hy).2.2.2, norm_zero, zero_mul])
  · intro y hy
    have hm := h.sub hx.2 hy
    filter_upwards [(h.sol.cd y hm).eventually (by decide), h.sym_g hm,
      h.sol.resid y hm] with z c s r
    have c' := c.of_le (show 2 ≤ 63 by decide)
    refine ⟨proj.contDiff.contDiffAt.fun_comp z (c.of_le (by decide)), s,
      sk.contDiff.contDiffAt.fun_comp z c', (wavePrincipal_clm _ sk c').trans ?_⟩
    have he := sub_eq_zero.mp r
    exact (congrArg sk he).trans ((sk_iff _).mpr (P_symm ..))
  · intro y hy ha
    have hm := h.sub hx.2 hy
    have e := h.sol.outer y hm ha
    exact ok hm ⟨e.eq_of_nhds, grad_congr e⟩

lemma reduced (hx : x 0 ∈ Ici T ∩ I) :
    FΛ 0 (S b) u =ᶠ[𝓝 x] 0 := by
  filter_upwards [h.sol.resid x hx, h.sliced_u hx] with y r s
  rwa [← W_resid s.isSymm]

variable [CauchyAPI]

lemma data_u : Coord.sliceData u T = d := by
  funext x
  have hx := h.mem (x := tx T x) rfl
  have hg := metric_at ((h.sol.cd _ hx).of_le (show 1 ≤ 63 by decide)) (h.sliced_u hx)
  exact Prod.ext (congrFun h.bottom_u.h x) ((CauchyAPI.dataK_slice hg).symm.trans
    (congrFun h.bottom_u.k x))

lemma C_bottom (hx : x 0 = T) : C (S b) u x = 0 ∧ grad (C (S b) u) x = 0 := by
  obtain ⟨y, rfl⟩ : ∃ y, x = tx T y := ⟨sp x, by rw [← hx, tx_sp]⟩
  have hm := h.mem hx
  apply CauchyAPI.vanish_of_constrainedAtΛ
    (metric_at ((h.sol.cd _ hm).of_le (by decide)) (h.sliced_u hm))
    (h.sliced_u hm).self_of_nhds ((h.settings hm.1).of_le (by decide))
    (h.reduced hm).eq_of_nhds
  refine .of_forall fun z => ?_
  rw [ConstrainedAtΛ, h.bottom_u.c, h.bottom_u.h, h.bottom_u.k, mul_zero]
  exact ⟨rfl, (h.data z).ham, (h.data z).mom⟩

variable [Evolution]

lemma C_germ (hx : x 0 ∈ Ici T ∩ I) : ∀ᶠ y in 𝓝 x, C (S b) u y = 0 := by
  suffices hz : ∀ᶠ y in 𝓝 x, C (S b) u y = 0 ∧ grad (C (S b) u) y = 0 from hz.mono fun _ => And.left
  refine propagate u (fun y => ContDiffAt ℝ 2 (S b) y ∧ ContDiffAt ℝ 3 u y ∧
    (∀ᶠ z in 𝓝 y, Sliced (u z)) ∧ FΛ 0 (S b) u =ᶠ[𝓝 y] 0) _
    ?_ hx.1 ?_ (fun _ => h.C_bottom) ?_ rfl (h.sol.cd x hx).continuousAt (h.sliced_u hx).self_of_nhds
  · intro K B dep hk hb y hy
    have z := Evolution.vanish 0 (fun y hy => (hk y hy).1) (fun y hy => (hk y hy).2.1)
      (fun y hy => (hk y hy).2.2.1) (fun y hy => (hk y hy).2.2.2) dep hb y hy
    exact ⟨z.1, z.2.1⟩
  · intro y hy
    have hm := h.sub hx.2 hy
    exact (((h.settings hm.1).of_le (by decide)).eventually (by decide)).and
      ((((h.sol.cd y hm).of_le (by decide)).eventually (by decide)).and
        ((h.sliced_u hm).eventually_nhds.and (h.reduced hm).eventuallyEq_nhds))
  · intro y hy ha
    have hm := h.sub hx.2 hy
    have k : C (S b) u =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [(h.agree y hm.1 ha).1, (h.outer_eq hm ha).eventuallyEq_nhds] with z hz e
      exact (C_congr .rfl e).trans (C_zero.mpr hz.symm)
    exact ⟨k.eq_of_nhds, (grad_congr k).trans (grad_const ..)⟩

variable [Reduction]

lemma slab : Slab T d e b I u where
  isOpen := h.sol.isOpen
  connected := h.sol.connected
  mem := h.sol.mem
  gauge _ hx := (h.C_germ hx).mono fun _ => C_zero.mp
  vacuum x hx := by
    refine ⟨h.sol.cd x hx, h.sliced_u hx, ?_⟩
    filter_upwards [(h.sol.cd x hx).eventually (by decide),
      (h.sliced_u hx).eventually_nhds, h.reduced hx, (h.C_germ hx).eventually_nhds,
      (h.settings hx.1).eventually (by decide)] with y c s f z cs
    exact ((ricci_iff 0 (cs.of_le (by decide))
      (metric_at (c.of_le (by decide)) s) z).mpr f).trans (zero_smul ..)
  agree _ := h.outer_eq
  data := h.data_u
  through {a} ha {K} hc hs hk := by
    have cp := (compact_region T a).image_of_continuousOn
      (f := par b) (fun x hx => (h.setup.params x hx.1.1).continuousAt.continuousWithinAt)
    refine h.sol.through ha ((cp.prod hc).image
      ((continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd)) ?_ ?_
    · rintro _ ⟨⟨p, m, q⟩, ⟨-, hz⟩, rfl⟩
      have hs := hs (m, q) hz
      change Sliced (symmMat m)
      rwa [symmMat_of_isSymm (show m.IsSymm from hs.isSymm)]
    · exact fun x hx hα => ⟨(_, _, _), ⟨⟨x, ⟨hx.2, hα⟩, rfl⟩, hk x hx hα⟩, rfl⟩

end Path

/-! ## Initial data correction

Do gauge completion, setting desired bottom values and velocities.
Add to the comparison an affine extension of the difference from its
current data, with short time cutoff. This doesn't change anything in
the exterior, nor in the limit; thus we still preserve slicedness.
-/

def row (g : Mat 4 4) := g 0

lemma cd_row : ContDiff ℝ ∞ row :=
  contDiff_pi.mpr fun i => contDiff_id.matrix_elem 0 i

def d0 (T : ℝ) (d : Data) (v : MetricFn) (y : V 3) :=
  assemble (row (v (tx T y))) (d.h y)

def d1 (T : ℝ) (d : Data) (b : GaugeFn) (v : MetricFn) :=
  velocity (slice (S b) T) (d0 T d v) d.k 0

-- Cut off before one time unit

def cut (T : ℝ) (x : V 4) := Real.smoothTransition (2 * (T+1-x 0))

def fix (T : ℝ) (d : Data) (b : GaugeFn) (v : MetricFn) (x : V 4) :=
  v x + cut T x • ((d0 T d v (sp x) - slice v T (sp x)) +
    (x 0 - T) • (d1 T d b v (sp x) - slice (pd 0 v) T (sp x)))

variable [CauchyAPI]

-- No change when prescribed data already match.

lemma match_data {y : V 3} (c : ContDiffAt ℝ 1 g (tx T y))
    (hs : ∀ᶠ z in 𝓝 (tx T y), Sliced (g z))
    (hv : v =ᶠ[𝓝 (tx T y)] g) (hb : b (tx T y) = LR.H g (tx T y))
    (hd : Coord.sliceData g T =ᶠ[𝓝 y] d) :
    d0 T d v y = slice v T y ∧ d1 T d b v y = slice (pd 0 v) T y := by
  have t := (continuous_const (y := T)).tx continuous_id' |>.tendsto y
  have e : d0 T d v =ᶠ[𝓝 y] slice g T := by
    filter_upwards [hd, t.eventually hv, t.eventually hs] with z hd hv s
    rw [d0, hv, Data.h, ← hd]
    exact CauchyAPI.assemble_sliceMetric s.isSymm
  rw [slice, slice, hv.eq_of_nhds, hv.pd_eq]
  refine ⟨e.eq_of_nhds, ?_⟩
  have k : dataK (slice g T) (slice (pd 0 g) T) y = d.k y := by
    rw [Data.k, ← hd.eq_of_nhds]
    exact CauchyAPI.dataK_slice (metric_at c hs)
  have z : dataC (slice (S b) T) (slice g T) (slice (pd 0 g) T) y = 0 :=
    (CauchyAPI.dataC_slice _ (c.differentiableAt (by decide))).trans (C_zero.mpr hb.symm)
  exact (CauchyAPI.velocity_congr rfl e k.symm z.symm).trans
    (CauchyAPI.velocity_data _ hs.self_of_nhds
      (pd_symm (hs.mono fun _ s => s.isSymm) _))

lemma exterior (he : Ext T d e) (hv : Comparison 90 T e b v)
    (hx : T ≤ x 0) (ha : α x ≤ 0) :
    fix T d b v =ᶠ[𝓝 x] v := by
  have h : α (tx T (sp x)) ≤ 0 :=
    (sub_le_sub_right (sub_le_sub_right hx _) _).trans ha
  obtain ⟨a, w⟩ := hv.agree (tx T (sp x)) le_rfl h
  have hs : ∀ᶠ y in 𝓝 (sp x), α (tx T y) ≤ 1 :=
    (continuous_α.comp (continuous_const.tx continuous_id)).continuousAt.eventually
      (ge_mem_nhds (h.trans_lt zero_lt_one))
  have hd : Coord.sliceData e T =ᶠ[𝓝 (sp x)] d := hs.mono fun _ => he.data _
  have t := (continuous_const (y := T)).tx continuous_sp |>.tendsto x
  filter_upwards [t.eventually w.eventuallyEq_nhds, t.eventually a,
    (continuous_sp.tendsto x).eventually hd.eventuallyEq_nhds,
    (continuous_sp.tendsto x).eventually hs] with y w a hd hs
  have q := he.vacuum (tx T (sp y)) le_rfl hs
  obtain ⟨e0, e1⟩ := match_data (q.cd.of_le (by decide)) q.sliced w a hd
  rw [fix, e0, e1]
  simp

lemma ref_match (hg : Ref T g) (y : V 3) :
    d0 T (Coord.sliceData g T) g y = slice g T y ∧
    d1 T (Coord.sliceData g T) (LR.H g) g y = slice (pd 0 g) T y :=
  have v := hg.vacuum (tx T y) le_rfl
  match_data (v.cd.of_le (by decide)) v.sliced .rfl rfl .rfl

lemma ref_fix (hg : Ref T g) :
    fix T (Coord.sliceData g T) (LR.H g) g = g := by
  funext x
  simp [fix, (ref_match hg _).1, (ref_match hg _).2]

lemma sym_fix (hd : ∀ y, d.VacAt y) (hv : Comparison 90 T e b v)
    (hx : T ≤ x 0) : ∀ᶠ z in 𝓝 x, (fix T d b v z).IsSymm := by
  filter_upwards [hv.sliced _ hx] with z hz
  have s := hv.sliced (tx T (sp z)) le_rfl
  have h0 : (d0 T d v (sp z)).IsSymm :=
    CauchyAPI.isSymm_assemble _ (hd _).pos.isSymm
  have h1 : (d1 T d b v (sp z)).IsSymm :=
    CauchyAPI.isSymm_velocity _ _ _ (hd _).symm
  exact hz.isSymm.add (((h0.sub s.self_of_nhds.isSymm).add
    ((h1.sub (pd_symm (s.mono fun _ h => h.isSymm) 0)).smul _)).smul _)

lemma bottom_fix (hv : Comparison 90 T e b v)
    (hw : Comparison 81 T e b (fix T d b v)) : Bottom T d b (fix T d b v) := by
  have eq (x : V 3) : ∀ᶠ t in 𝓝 T,
      fix T d b v (tx t x) = v (tx t x) +
        ((d0 T d v x - v (tx T x)) + (t-T) • (d1 T d b v x - pd 0 v (tx T x))) := by
    filter_upwards [gt_mem_nhds (show T < T + 1/2 by linarith)] with t (ht : t < _)
    rw [fix, cut, tx_zero, Real.smoothTransition.one_of_one_le (by linarith), one_smul]
    rfl
  have ew : slice (fix T d b v) T = d0 T d v := by
    funext x
    rw [slice, (eq x).self_of_nhds, sub_self, zero_smul, add_zero, add_sub_cancel]
  have ed : slice (pd 0 (fix T d b v)) T = d1 T d b v := by
    funext x
    have a := hasDerivAt_tx_left ((hv.cd (tx T x) le_rfl).differentiableAt (by decide))
    have c := hasDerivAt_tx_left ((hw.cd (tx T x) le_rfl).differentiableAt (by decide))
    have r := c.unique ((a.add ((((hasDerivAt_id' T).sub_const T).smul_const _).const_add
      _)).congr_of_eventuallyEq (eq x))
    rwa [one_smul, add_sub_cancel] at r
  have hs (x) : Sliced (d0 T d v x) := by
    rw [← ew]; exact (hw.sliced (tx T x) le_rfl).self_of_nhds
  constructor
  · rw [ew]
    exact funext fun x => CauchyAPI.sliceMetric_assemble ..
  · rw [ew, ed]
    exact funext fun x => CauchyAPI.dataK_velocity _ _ _ (hs x)
  · rw [ew, ed]
    exact funext fun x => CauchyAPI.dataC_velocity _ _ _ (hs x)

variable {D : Hy Data} {E V' : Hy MetricFn} {B : Hy GaugeFn}

lemma tends_fix (h : Input T g D E) (p : Prepared 90 T g E B V')
    {y : Hy (V 4)} {y₀ : V 4} (hy : Near (𝓝 y₀) y) (ht : Ev (T ≤ y 0)) :
    NearJet 81 (fix T D B V') g y y₀ := by
  have s : NearJet 81 sp sp y y₀ := contDiff_sp.contDiffAt.nearJet hy
  have t : NearJet 90 (tx T) (tx T) (sp y) (sp y₀) :=
    (contDiffAt_const.tx contDiffAt_id).nearJet s.near
  obtain ⟨jb, jv⟩ := p.tends t.near (.of_forall (by exact le_rfl))
  let D₀ := Coord.sliceData g T
  have jd : NearJet 90 D D₀ (sp y) (sp y₀) :=
    ((h.tendsData _).nearJet (n := 100) s.near).of_le (by decide)
  have j0 : NearJet 90 (d0 T D V') (d0 T D₀ g) (sp y) (sp y₀) :=
    (((t.andThen jv).post (cd_row.contDiffAt.of_le (by decide))).prodMk jd.fst).post
      (CauchyAPI.contDiff_assemble.contDiffAt.of_le (by decide))
  have hs : Sliced (d0 T D₀ g (sp y₀)) := by
    rw [(ref_match h.ref _).1]
    exact (h.ref.vacuum (tx T _) le_rfl).sliced.self_of_nhds
  have l : 81 ≤ (90:ℕ) := by decide
  have jS := ((t.andThen jb).of_le l).post (cdS.contDiffAt.of_le (by decide))
  have j1 : NearJet 81 (d1 T D B V') (d1 T D₀ (LR.H g) g) (sp y) (sp y₀) :=
    (jS.prodMk ((j0.of_le l).prodMk ((j0.grad (by decide)).prodMk
      ((jd.snd.of_le l).prodMk (.fixed s.near))))).post
        ((CauchyAPI.contDiffAt_velocityJet hs).of_le (by decide))
  have c := Interior.cdt.sub (contDiff_const (c := T))
  have cc : ContDiff ℝ ∞ (cut T) :=
    Real.smoothTransition.contDiff.comp
      (contDiff_const.mul (contDiff_const.sub Interior.cdt))
  rw [← ref_fix h.ref]
  have a := s.andThen ((j0.sub (t.andThen jv)).of_le l)
  have b := s.andThen (j1.sub ((t.of_le l).andThen (jv.pd 0 (by decide))))
  exact ((p.tends hy ht).2.of_le l).add
    (((cc.contDiffAt.of_le (by decide)).nearJet hy).smul
      (a.add (((c.contDiffAt.of_le (by decide)).nearJet hy).smul b)))

lemma cmp_fix (he : Ext T d e) (hv : Comparison 90 T e b v)
    (h : ∀ x ∈ region T (T+1),
      ContDiffAt ℝ 81 (fix T d b v) x ∧ ∀ᶠ y in 𝓝 x, Sliced (fix T d b v y)) :
    Comparison 81 T e b (fix T d b v) := by
  have ok (x : V 4) (hx : T ≤ x 0) :
      ContDiffAt ℝ 81 (fix T d b v) x ∧ ∀ᶠ y in 𝓝 x, Sliced (fix T d b v y) := by
    by_cases hm : x ∈ region T (T+1)
    · exact h x hm
    have eq : fix T d b v =ᶠ[𝓝 x] v := by
      rcases le_total (α x) 0 with ha | ha
      · exact exterior he hv hx ha
      have hl : T + 1 < x 0 := lt_of_not_ge fun hg => hm ⟨⟨hx, hg⟩, ha⟩
      filter_upwards [Interior.cdt.continuous.continuousAt.eventually (le_mem_nhds hl)]
        with y (hy : T + 1 ≤ y 0)
      rw [fix, cut, Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul, add_zero]
    refine ⟨((hv.cd x hx).of_le (by decide)).congr_of_eventuallyEq eq, ?_⟩
    filter_upwards [eq, hv.sliced _ hx] with y e s
    rwa [e]
  exact ⟨fun x hx => (hv.gauge x hx).of_le (by decide),
    fun x hx => (ok x hx).1, fun x hx => (ok x hx).2, fun x hx ha =>
      ⟨(hv.agree x hx ha).1, (exterior he hv hx ha).trans (hv.agree x hx ha).2⟩⟩

omit [CauchyAPI] in
lemma sliced_germ {G : Hy MetricFn} {y : Hy (V 4)} {M : Mat 4 4}
    (hy : Near (𝓝 M) (G y)) (hs : Sliced M)
    (hc : Ev (ContinuousAt G y)) (hg : Ev (∀ᶠ z in 𝓝 y, (G z).IsSymm)) :
    Ev (∀ᶠ z in 𝓝 y, Sliced (G z)) := by
  filter_upwards [hy.ev hs.eventually_symm, hc, hg] with i hs c h
  exact c.tendsto.eventually_sliced (hs h.self_of_nhds) h

lemma data_fix (h : Input T g D E) (p : Prepared 90 T g E B V') :
    Ev (EvolutionData T D E B (fix T D B V')) := by
  let G : Hy MetricFn := fix T D B V'
  have hk : Ev (∀ x ∈ region T (T+1),
      ContDiffAt ℝ 81 G x ∧ ∀ᶠ y in 𝓝 x, Sliced (G y)) := by
    refine ev_forall.mpr fun y => ev_imp.mpr fun hm => ?_
    obtain ⟨y₀, hm₀, hy⟩ := (compact_region ..).exists_near hm
    have ht := hm.mono fun hm => hm.1.1
    have j := tends_fix h p hy ht
    refine j.cd.and (sliced_germ j.near ((h.ref.vacuum y₀ hm₀.1.1).sliced.self_of_nhds)
      (j.cd.mono fun c => c.continuousAt) ?_)
    filter_upwards [h.cauchy, p.cmp, ht] with i c v t
    exact sym_fix c.2 v t
  filter_upwards [h.exterior, h.cauchy, p.cmp, hk] with i he c hv hk
  have a := cmp_fix he hv hk
  exact ⟨a, lt_of_lt_of_le (by norm_num) h.time, he, c.2, bottom_fix hv a⟩

theorem solve [Reduction] [Evolution] [FinitePropagation]
    [VarSymAPI] [GalerkinAPI] [Wave.ReductionAPI] [Gate.StressAPI]
    (h : Input T g D E) (p : Prepared 90 T g E B V') :
    ∃ (J : Hy (Set ℝ)) (u : Hy MetricFn), Ev (Slab T D E B J u) ∧
      ∀ {y : Hy (V 4)} {y₀ : V 4}, Near (𝓝 y₀) y → T < y₀ 0 →
        Ev (y 0 ∈ J) ∧ NearJet 63 u g y y₀ := by
  have hd := data_fix h p
  have js {y : Hy (V 4)} {y₀ : V 4} (hy : Near (𝓝 y₀) y) (ht : Ev (T ≤ y 0)) :
      NearJet 90 (S B) (S (LR.H g)) y y₀ :=
    (p.tends hy ht).1.post (cdS.contDiffAt.of_le (by decide))
  have f : Interior.Family W T (par B) (fix T D B V') (par (LR.H g)) g := by
    refine ⟨hd.mono fun d => d.setup, fun hy ht =>
      ⟨((js hy ht).of_le (by decide)).prodMk ((js hy ht).grad (by decide)),
        (tends_fix h p hy ht).of_le (by decide)⟩,
      fun x hx => W_dom (h.ref.vacuum x hx).sliced.self_of_nhds, fun x hx =>
      (W_vacuum (h.ref.vacuum x hx) ?_ .rfl).eq_of_nhds⟩
    exact (js (.const x) (.of_forall hx)).cd₀.of_le (by decide)
  obtain ⟨J, u, s, t⟩ := f.solve
  exact ⟨J, u, (hd.and s).mono (fun hs => Path.slab ⟨hs.1, hs.2⟩), t⟩

end Evo
end

open LR

/-! ## Comparison and gauge -/

namespace Freeze

def cut (s : ℝ) := Real.smoothTransition (2 - 4*s)
def c (s : ℝ) := s * cut s
def ρ (x : V 4) := (t x)⁻¹ * rad (sp x)
def χ (s : ℝ) := Real.smoothTransition (4*s - 2)

def Φ (x : V 4) := tx (t x) ((t x - 2 - c (α x)) • dir (sp x))

def v (g e : MetricFn) (x : V 4) := g x + cut (α x) • (e x - g x)

def corr (f : GaugeFn) (x : V 4) := χ (ρ x) • f (Φ x)
def b (g e : MetricFn) (x : V 4) := H g x + (corr (H e) x - corr (H g) x)

open Interior (continuous_α)

variable {x : V 4} {s : ℝ} {g e : MetricFn}

lemma cd_cut : ContDiff ℝ ∞ cut :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul contDiff_id))

lemma cd_c : ContDiff ℝ ∞ c := contDiff_id.mul cd_cut

lemma cd_χ : ContDiff ℝ ∞ χ :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)

lemma cut_one (h : s ≤ 1/4) : cut s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma cut_zero (h : 1/2 ≤ s) : cut s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma cut_range (s : ℝ) : cut s ∈ Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma c_zero (h : 1/2 ≤ s) : c s = 0 := by rw [c, cut_zero h, mul_zero]

lemma c_upper (s : ℝ) : c s ≤ 1 := by
  rcases le_total s (1/2) with h | h
  · exact (mul_le_mul (h.trans (by norm_num : (1:ℝ)/2 ≤ 1))
      (cut_range s).2 (cut_range s).1 zero_le_one).trans (by norm_num)
  · rw [c_zero h]; exact zero_le_one

lemma c_lower (h : -1 ≤ s) : -1 ≤ c s :=
  (neg_le_neg (cut_range s).2).trans (by
    rw [← neg_one_mul]; exact mul_le_mul_of_nonneg_right h (cut_range s).1)

lemma cd_α (hx : sp x ≠ 0) : ContDiffAt ℝ ∞ α x :=
  (cd_t.sub ((contDiffAt_rad hx).comp _ contDiff_sp.contDiffAt)).sub contDiffAt_const

lemma cd_Φ (hx : sp x ≠ 0) : ContDiffAt ℝ ∞ Φ x :=
  cd_t.tx (((cd_t.sub contDiffAt_const).sub (cd_c.contDiffAt.comp _ (cd_α hx))).smul
    ((contDiffAt_dir hx).comp _ contDiff_sp.contDiffAt))

lemma α_Φ (hx : sp x ≠ 0) (ht : 5 < t x) : α (Φ x) = c (α x) := by
  conv_lhs => rw [α]
  rw [Φ, t_tx, sp_tx, rad_smul, rad_dir hx, abs_of_pos (by linarith [c_upper (α x)])]
  ring

lemma α_Φ_le (hx : sp x ≠ 0) (ht : 20 ≤ t x) : α (Φ x) ≤ 1 := by
  rw [α_Φ hx (by linarith)]
  exact c_upper _

lemma cd_ρ (hx : sp x ≠ 0) (ht : t x ≠ 0) : ContDiffAt ℝ ∞ ρ x :=
  (cd_t.inv ht).mul ((contDiffAt_rad hx).comp _ contDiff_sp.contDiffAt)

lemma ct_t : Continuous t := continuous_apply 0

lemma pos20 (ht : 20 ≤ t x) : 0 < t x := lt_of_lt_of_le (by norm_num) ht

lemma ct_ρ (ht : t x ≠ 0) : ContinuousAt ρ x :=
  (ct_t.continuousAt.inv₀ ht).mul ((continuous_rad.comp continuous_sp).continuousAt)

lemma neρ (h : 0 < ρ x) : sp x ≠ 0 := fun e => by
  rw [ρ, e, rad_zero, mul_zero] at h
  exact lt_irrefl _ h

lemma corr_zero (ht : 20 ≤ t x) (h : ρ x < 1/2) (f : GaugeFn) :
    corr f =ᶠ[𝓝 x] 0 := by
  filter_upwards [(ct_ρ (pos20 ht).ne').eventually (ge_mem_nhds h)] with y (hy : ρ y ≤ 1/2)
  rw [corr, χ, Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul]; rfl

lemma v_interior (h : 1/2 < α x) : v g e =ᶠ[𝓝 x] g :=
  (continuous_α.continuousAt.eventually (le_mem_nhds h)).mono fun y hy => by
    rw [v, cut_zero hy, zero_smul, add_zero]

lemma v_exterior (h : α x ≤ 0) : v g e =ᶠ[𝓝 x] e :=
  (continuous_α.continuousAt.eventually (ge_mem_nhds
    (h.trans_lt (by norm_num : (0:ℝ) < 1/4)))).mono fun y hy => by
      rw [v, cut_one hy, one_smul, add_sub_cancel]

lemma highρ (ht : 20 ≤ t x) (h : α x ≤ 1) : 3/4 < ρ x :=
  (lt_inv_mul_iff₀ (pos20 ht)).mpr (by unfold α at h; linarith)

lemma b_exterior (ht : 20 ≤ t x) (h : α x ≤ 0) : b g e =ᶠ[𝓝 x] H e := by
  filter_upwards [continuous_α.continuousAt.eventually
    (ge_mem_nhds (h.trans_lt (by norm_num : (0:ℝ) < 1/4))),
    (ct_ρ (pos20 ht).ne').eventually (le_mem_nhds (highρ ht (h.trans zero_le_one)))]
    with y hy (hr : 3/4 ≤ ρ y)
  have ep : Φ y = y := by
    rw [Φ, c, cut_one hy, mul_one, show t y - 2 - α y = rad (sp y) by rw [α]; ring, rad_smul_dir]
    exact tx_sp y
  rw [b, corr, corr, ep, χ, Real.smoothTransition.one_of_one_le (by linarith),
    one_smul, one_smul, add_sub_cancel]

variable {T : ℝ} {d : Data}

lemma cd_H (h : VacuumAt 100 g x) : ContDiffAt ℝ 90 (H g) x :=
  Ein.gaugePrincipal_cd (h.cd.of_le (by decide)) (h.cd.grad (by decide))
    h.sliced.self_of_nhds.det_ne

lemma cd_corr (ht : 20 ≤ t x) (f : GaugeFn) (hf : ∀ y, t y = t x → α y ≤ 1 →
    ContDiffAt ℝ 90 f y) : ContDiffAt ℝ 90 (corr f) x := by
  rcases lt_or_ge (ρ x) (1/2) with h|h
  · exact contDiffAt_const.congr_of_eventuallyEq (corr_zero ht h f)
  have hx := neρ (lt_of_lt_of_le (by norm_num) h)
  exact ((cd_χ.contDiffAt.comp _ (cd_ρ hx (pos20 ht).ne')).of_le (by decide)).smul
    ((hf (Φ x) rfl (α_Φ_le hx ht)).comp _ ((cd_Φ hx).of_le (by decide)))

lemma cd_v (hr : Ref T g) (he : Ext T d e) (ht : T ≤ t x) (hl : 20 ≤ T) :
    ContDiffAt ℝ 90 (v g e) x := by
  have hg := (hr.vacuum x ht).cd.of_le (by decide : (90 : ℕ∞ω) ≤ _)
  rcases le_or_gt (α x) 1 with h|h
  · have hx := neρ (lt_trans (by norm_num) (highρ (hl.trans ht) h))
    exact hg.add (((cd_cut.contDiffAt.comp _ (cd_α hx)).of_le (by decide)).smul
      (((he.vacuum x ht h).cd.of_le (by decide)).sub hg))
  · exact hg.congr_of_eventuallyEq (v_interior (by linarith))

variable {D : Hy Data} {E : Hy MetricFn} {p : Hy (V 4)}

lemma time0 (hp : Near (𝓝 x) p) (ht : Ev (T ≤ t p)) : T ≤ t x :=
  (Near.const T).le (hp.apply 0) ht

lemma tendsE (h : Input T g D E) (hp : Near (𝓝 x) p) (ht : Ev (T ≤ t p)) (ha : Ev (α p ≤ 1)) :
    NearJet 100 E g p x :=
  .of_jnorm_sub hp ((h.exterior.and (ht.and ha)).mono fun hh =>
    (hh.1.vacuum _ hh.2.1 hh.2.2).cd) (h.ref.vacuum x (time0 hp ht)).cd
      (h.tendsExt hp (ht.and ha))

lemma tends_v (h : Input T g D E) (hp : Near (𝓝 x) p) (ht : Ev (T ≤ t p)) :
    NearJet 90 (v g E) g p x := by
  have ht₀ := time0 hp ht
  have hg : NearJet 90 g g p x :=
    ((h.ref.vacuum _ ht₀).cd.of_le (by decide)).nearJet hp
  rcases lt_or_ge (1/2) (α x) with ha|ha
  · exact hg.congr ((hp.ev (continuous_α.continuousAt.eventually (lt_mem_nhds ha))).mono
      fun ha => (v_interior ha).symm) .rfl
  have hax : α x < 1 := by linarith
  have he := (tendsE h hp ht (hp.ev (continuous_α.continuousAt.eventually
    (ge_mem_nhds hax)))).of_le (by decide : 90 ≤ _)
  have hx := neρ (lt_trans (by norm_num) (highρ (h.time.trans ht₀) hax.le))
  refine (hg.add ((((cd_cut.contDiffAt.comp _ (cd_α hx)).of_le (by decide)).nearJet hp).smul
    (he.sub hg))).congr (.of_forall .rfl) ?_
  exact Eventually.of_forall fun _ => by simp

lemma tends_corr (h : Input T g D E) (hp : Near (𝓝 x) p) (ht : Ev (T ≤ t p)) :
    NearJet 90 (corr (H E)) (corr (H g)) p x := by
  have ht' := ht.mono fun ht => h.time.trans ht
  have ht₀ := time0 hp ht
  have hl := h.time.trans ht₀
  have nz := (pos20 hl).ne'
  rcases lt_or_ge (ρ x) (1/2) with hr|hr
  · exact (NearJet.fixed (c := (0 : V 4)) hp).congr
      (((hp.ev ((ct_ρ nz).eventually (gt_mem_nhds hr))).and ht').mono
        fun h => (corr_zero h.2 h.1 _).symm)
      (corr_zero hl hr _).symm
  have hx := neρ (lt_of_lt_of_le (by norm_num) hr)
  have jp : NearJet 90 Φ Φ p x := ((cd_Φ hx).of_le (by decide)).nearJet hp
  have ha : Ev (α (Φ p) ≤ 1) :=
    ((hp.ev (continuous_sp.continuousAt.eventually_ne hx)).and ht').mono
      fun h => α_Φ_le h.1 h.2
  have je := tendsE h jp.near ht ha
  have j : NearJet 90 (H E) (H g) (Φ p) (Φ x) :=
    ((je.of_le (by decide)).prodMk (je.grad (by decide))).post
      (Ein.gaugePrincipal_cd contDiffAt_id.fst contDiffAt_id.snd
        (h.ref.vacuum (Φ x) ht₀).sliced.self_of_nhds.det_ne)
  exact (((cd_χ.contDiffAt.comp _ (cd_ρ hx nz)).of_le (by decide)).nearJet hp).smul
    (jp.andThen j)

lemma cd_corr_ref (h : Input T g D E) (ht : T ≤ t x) :
    ContDiffAt ℝ 90 (corr (H g)) x :=
  cd_corr (h.time.trans ht) _ (fun y hy _ => cd_H (h.ref.vacuum y (hy.symm ▸ ht)))

lemma tends_b (h : Input T g D E) (hp : Near (𝓝 x) p) (ht : Ev (T ≤ t p)) :
    NearJet 90 (b g E) (H g) p x := by
  have h₀ := time0 hp ht
  refine (((cd_H (h.ref.vacuum x h₀)).nearJet hp).add ((tends_corr h hp ht).sub
    ((cd_corr_ref h h₀).nearJet hp))).congr (.of_forall .rfl)
      (.of_forall fun _ => by simp)

lemma near_bound {y w : Hy ℝ} (hy : y ≲ w) (h : Near (𝓝 0) w) : Near (𝓝 0) y :=
  (bound_iff_isBigO.mp hy).trans_tendsto h

lemma eta_of_J {w : Hy ℝ} {k : ℕ} (hp : Good p) (he : J k w (dev E) p)
    (hw : Near (𝓝 0) w) : Near (𝓝 (eta 4)) (E p) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr (near_bound (he.val hp) hw)

lemma inside (h : -1 ≤ α x) : Inside x := by
  unfold Inside; unfold α at h; linarith

lemma one_le_Q (h : -1 ≤ α x) : 1 ≤ Q x := by
  apply le_trans _ (inside h).sub_le_Q
  unfold α at h; linarith

lemma limit_v (h : Input T g D E) (ht : Ev (T ≤ t p))
    (ha : Ev (0 ≤ α p ∧ α p ≤ 1)) : ∃ M, Sliced M ∧ Near (𝓝 M) (v g E p) := by
  by_cases hl : Near atTop (t p)
  · have low := ha.mono fun h => (neg_nonpos_of_nonneg zero_le_one).trans h.1
    have hp : Good p := low.mono fun h => inside h
    have ng := eta_of_J hp (h.ref.decay hl low).2.field (hl.map tendsto_inv_atTop_zero)
    have ne := eta_of_J hp (h.collar hl (ha.mono fun h =>
      (abs_of_nonneg h.1).trans_le h.2)).2.field (hl.map (tendsto_rpow_neg_atTop (by norm_num)))
    have hc : Ev (cut (α p) ∈ Icc 0 1) := .of_forall (cut_range _)
    obtain ⟨s, -, ns⟩ := isCompact_Icc.exists_near hc
    refine ⟨_, sliced_eta _, ?_⟩
    simpa only [v, sub_self, smul_zero, add_zero] using ng.add (ns.smul (ne.sub ng))
  rw [near_atTop] at hl
  obtain ⟨a, ha'⟩ := not_forall.mp hl
  obtain ⟨x, -, hp⟩ := (compact_region T a).exists_near (x := p)
    (((ev_not.mpr ha').and (ht.and ha)).mono fun h =>
      ⟨⟨h.2.1, (lt_of_not_ge h.1).le⟩, h.2.2.1⟩)
  exact ⟨_, (h.ref.vacuum x (time0 hp ht)).sliced.self_of_nhds, (tends_v h hp ht).near⟩

lemma sliced_v (h : Input T g D E) (ht : Ev (T ≤ t p)) :
    Ev (∀ᶠ y in 𝓝 p, Sliced (v g E y)) := by
  have split : Ev (α p ≤ 0 ∨ 0 ≤ α p) := .of_forall (le_total ..)
  rcases ev_or.mp split with ha|ha
  · filter_upwards [h.exterior, ht, ha] with i e t a
    filter_upwards [(e.vacuum _ t (a.trans zero_le_one)).sliced,
      v_exterior (g := g) (e := E) a] with y s v
    rwa [v]
  have split : Ev (1/2 < α p ∨ α p ≤ 1/2) := .of_forall (lt_or_ge ..)
  rcases ev_or.mp split with hb|hb
  · filter_upwards [ht, hb] with i t a
    filter_upwards [(h.ref.vacuum _ t).sliced,
      v_interior (g := g) (e := E) a] with y s v
    rwa [v]
  have hb' : Ev (α p ≤ 1) := hb.mono fun a => a.trans (by norm_num)
  obtain ⟨M, hs, hn⟩ := limit_v h ht (ha.and hb')
  refine Evo.sliced_germ hn hs (((h.exterior).and ht).mono fun eh =>
    (cd_v h.ref eh.1 eh.2 h.time).continuousAt) ?_
  filter_upwards [h.exterior, ht, hb'] with i e t a
  filter_upwards [(h.ref.vacuum _ t).sliced, (e.vacuum _ t a).sliced] with y g e
  exact g.isSymm.add ((e.isSymm.sub g.isSymm).smul _)

lemma prepare (h : Input T g D E) : Prepared 90 T g E (b g E) (v g E) := by
  refine ⟨?_, fun hp ht => ⟨tends_b h hp ht, tends_v h hp ht⟩⟩
  have hs : Ev (∀ x, T ≤ t x → ∀ᶠ y in 𝓝 x, Sliced (v g E y)) :=
    ev_forall.mpr fun _ => ev_imp.mpr (sliced_v h)
  filter_upwards [h.exterior, hs] with i e s
  exact ⟨fun x ht => (cd_H (h.ref.vacuum _ ht)).add ((cd_corr (h.time.trans ht) _
    (fun y hy a => cd_H (e.vacuum _ (hy.symm ▸ ht) a))).sub (cd_corr_ref h ht)),
    fun _ ht => cd_v h.ref e ht h.time, s,
    fun x ht a => ⟨b_exterior (h.time.trans ht) a, v_exterior a⟩⟩

/-! ## Radial derivative -/

def N (x : V 4) := tx 0 (n x)
def R (f : GaugeFn) (x : V 4) := fderiv ℝ f x (N x)

/-- Radial derivative into the frozen field gains the derivative of
the clipping function. -/
lemma R_corr {f : GaugeFn} (hd : DifferentiableAt ℝ (corr f) x)
    (hf : DifferentiableAt ℝ f (Φ x)) :
    R (corr f) x = χ (ρ x) • deriv c (α x) • (fderiv ℝ f (Φ x) (N x)) +
      (deriv χ (ρ x) * ((t x)⁻¹ * ρ x)) • f (Φ x) := by
  let m := fun s : ℝ => 1 + s * (t x)⁻¹
  let y := fun s => tx (t x) (m s • sp x)
  have dm : HasDerivAt m (t x)⁻¹ 0 := by
    simpa only [one_mul] using ((hasDerivAt_id' 0).mul_const (t x)⁻¹).const_add 1
  have hm := dm.continuousAt.eventually (lt_mem_nhds (by simp [m] : 0 < m 0))
  have y0 : y 0 = x := by simp [y, m, LR.t]
  have dy : HasDerivAt y (N x) 0 := (hasDerivAt_const ..).tx (dm.smul_const _)
  have dr : HasDerivAt (fun s => rad (sp (y s))) (ρ x) 0 := by
    refine (dm.mul_const _).congr_of_eventuallyEq ?_
    filter_upwards [hm] with s hs
    rw [show sp (y s) = _ from sp_tx .., rad_smul, abs_of_pos hs]
  have da : HasDerivAt (fun s => α (y s)) (-ρ x) 0 :=
    (dr.const_sub (t x)).sub_const _
  have dp : HasDerivAt (fun s => Φ (y s)) (deriv c (α x) • N x) 0 := by
    have dc := (((cd_c.differentiable (by decide) _).hasDerivAt.comp 0 da).const_sub
      (t x - 2)).smul_const (dir (sp x))
    rw [mul_neg, neg_neg, y0, ρ, mul_smul, mul_smul, rad_smul_dir] at dc
    rw [N, ← tx_smul, mul_zero]
    refine ((hasDerivAt_const _ (t x)).tx dc).congr_of_eventuallyEq ?_
    filter_upwards [hm] with s hs
    rw [Φ, show sp (y s) = _ from sp_tx .., dir_smul hs]; rfl
  have dρ : HasDerivAt (fun s => ρ (y s)) ((t x)⁻¹ * ρ x) 0 := dr.const_mul (t x)⁻¹
  have dc := (cd_χ.differentiable (by decide) _).hasDerivAt.comp 0 dρ
  rw [← y0] at hf hd
  have d := dc.smul (hf.hasFDerivAt.comp_hasDerivAt 0 dp)
  have eq := (hd.hasFDerivAt.comp_hasDerivAt 0 dy).unique d
  simpa only [R, Function.comp_apply, y0, map_smul] using eq

lemma pd0 (f : GaugeFn) (ht : t x ≠ 0) :
    pd 0 f x = (t x)⁻¹ • Z 0 f x - R f x := by
  rw [pd, Z, field_zero, R, ← map_smul, ← map_sub]
  congr 1
  funext i
  cases i using Fin.cases with
  | zero =>
    rw [Pi.single_eq_same]
    exact ((sub_zero _).trans (inv_mul_cancel₀ ht)).symm
  | succ i =>
    rw [Pi.single_eq_of_ne (Fin.succ_ne_zero i)]
    exact (sub_self _).symm

/-! ## Conormal geometry of freezing -/

lemma ρ_eq (hx : Inside x) : ρ x = rad (n x) := by
  rw [n, rad_smul, abs_of_pos (inv_pos.mpr hx.t_pos)]
  rfl

lemma Q_eq (ht : t x ≠ 0) :
    Q x = (α x + 2) * (1 + ρ x) := by
  apply mul_left_cancel₀ ht
  rw [t_mul_Q ht, α, ρ]
  field_simp
  ring

lemma Q_Φ (ht : 5 < t x) (hx : sp x ≠ 0) :
    Q (Φ x) = (c (α x) + 2) * (2 - (t x)⁻¹ * (c (α x) + 2)) := by
  have hz : t x ≠ 0 := by linarith
  have he := α_Φ hx ht
  rw [Q_eq (show t (Φ x) ≠ 0 from hz), he, ρ]
  congr 1
  rw [α] at he
  change t x - _ - _ = _ at he
  change 1 + (t x)⁻¹ * _ = _
  rw [← he]
  field_simp
  ring

structure Late (p : Hy (V 4)) : Prop where
  time : Near atTop (t p)
  low : Ev (-1 ≤ α p)

lemma Late.good (h : Late p) : Good p := h.low.mono fun ha => inside ha

lemma Late.large (h : Late p) : Ev (20 ≤ t p) := near_atTop.mp h.time _

lemma Late.bQ (h : Late p) : 1 ≲ Q p :=
  .of_le (.of_forall zero_le_one) (h.low.mono fun h => one_le_Q h)

lemma Q_bdd (hx : Inside x) (ha : α x ≤ 1) : |Q x| ≤ 6 := by
  rw [abs_of_pos hx.Q_pos]
  unfold α at ha
  linarith [hx.Q_le_twice]

lemma Late.bt (h : Late p) : 1 ≲ t p := h.bQ.trans h.good.Q_bound

structure RingPoint (p : Hy (V 4)) : Prop extends Late p where
  high : Ev (1/2 ≤ ρ p)

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

namespace RingPoint

lemma rng (h : RingPoint p) : Ev (ρ p ∈ Icc (1/2) 1) :=
  (h.high.and h.good.ev).mono fun h => ⟨h.1, (ρ_eq h.2).trans_le h.2.rad_n.le⟩

lemma nz (h : RingPoint p) : Ev (sp p ≠ 0) :=
  h.high.mono fun h => neρ (lt_of_lt_of_le (by norm_num) h)

lemma collar (h : RingPoint p) : Ev (|α (Φ p)| ≤ 1) := by
  filter_upwards [h.nz, h.large, h.low] with i n t l
  rw [α_Φ n (by linarith)]
  exact abs_le.mpr ⟨c_lower l, c_upper _⟩

lemma image (h : RingPoint p) : Late (Φ p) :=
  ⟨h.time, h.collar.mono fun h => (abs_le.mp h).1⟩

lemma map_n (h : RingPoint p) {f : V 3 → A}
    (hf : ∀ y, y ≠ 0 → ContDiffAt ℝ 61 f y) : J 61 1 (fun x => f (n x)) p := by
  refine J.map_jet h.good h.good.j_n (.of_compact
    ((isCompact_rad_le 1).inter_right (isClosed_le (continuous_const (y := 1/2))
      continuous_rad)) (fun y hy => hf y (rad_pos_iff.mp ?_)) ?_)
  · exact lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) hy.2
  · exact (h.high.and h.good.ev).mono fun h => ⟨h.2.rad_n.le, h.1.trans_eq (ρ_eq h.2)⟩

lemma jdir (h : RingPoint p) : J 61 1 (fun x => dir (sp x)) p :=
  (h.map_n (fun _ => contDiffAt_dir)).congr_inside h.good fun _ hx =>
    (dir_smul (inv_pos.mpr hx.t_pos) _).symm

lemma jρ (h : RingPoint p) : J 61 1 ρ p :=
  (h.map_n (fun _ => contDiffAt_rad)).congr_inside h.good fun _ => ρ_eq

lemma map_ρ (h : RingPoint p) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    J 61 1 (fun x => f (ρ x)) p :=
  J.map_jet h.good h.jρ (.of_compact isCompact_Icc (fun _ _ =>
    hf.contDiffAt.of_le (by decide)) h.rng)

lemma jα (h : RingPoint p) (ha : Ev (α p ≤ 1)) : J 61 1 α p := by
  have ji : J 61 1 (fun x => (1 + ρ x)⁻¹) p :=
    J.map_jet (g := fun y => (1+y)⁻¹) h.good h.jρ (.of_compact isCompact_Icc
      (fun y hy => (contDiffAt_const.add contDiffAt_id).inv (by
        change 1 + y ≠ 0; linarith [hy.1])) h.rng)
  have bq : Q p ≲ 1 :=
    bound_one_iff.mpr ⟨6, (h.good.ev.and ha).mono fun h => Q_bdd h.1 h.2⟩
  refine (((h.good.j_Q.mono bq).smul_one_right ji).sub (.std 2)).congr_inside h.good
    fun x hx => ?_
  have hn : 1 + ρ x ≠ 0 := by rw [ρ_eq hx]; linarith [rad_nonneg (n x)]
  rw [smul_eq_mul, Q_eq hx.t_pos.ne', mul_inv_cancel_right₀ hn, add_sub_cancel_right]

lemma map_α (h : RingPoint p) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (ha : Ev (α p ≤ 1)) : J 61 1 (fun x => f (α x)) p :=
  J.map_jet h.good (h.jα ha) (.of_compact isCompact_Icc
    (fun _ _ => hf.contDiffAt.of_le (by decide)) (h.low.and ha))

lemma jc (h : RingPoint p) : J 61 1 (fun x => c (α x)) p := by
  by_cases ha : Ev (α p ≤ 1)
  · exact h.map_α cd_c ha
  refine J.zero.congr h.good ((ev_not.mpr ha).mono fun h => ?_)
  exact (continuous_α.continuousAt.eventually (le_mem_nhds
    (lt_trans (by norm_num : (1:ℝ)/2 < 1) (lt_of_not_ge h)))).mono fun _ => c_zero

lemma jΦ (h : RingPoint p) : J 61 (t (Φ p)) Φ p :=
  (j_t _).tx ((((j_t _).sub ((J.std 2).mono h.bt)).sub (h.jc.mono h.bt)).smul_one_right h.jdir)

lemma jqΦ (h : RingPoint p) : J 61 (Q (Φ p)) (fun x => Q (Φ x)) p := by
  have jc2 := h.jc.add (.std 2)
  have bt : (t p)⁻¹ ≲ 1 :=
    (h.bt.inv_rev (.of_forall one_ne_zero)).trans (.of_ev_eq (.of_forall inv_one))
  refine J.mono ((jc2.smul_one_right ((J.std 2).sub
    ((h.good.j_t_inv.mono bt).smul_one_right jc2))).congr h.good ?_) h.image.bQ
  exact (h.large.and h.nz).mono fun h =>
    ((ct_t.continuousAt.eventually (lt_mem_nhds (lt_of_lt_of_le
      (by norm_num : (5:ℝ)<20) h.1))).and (continuous_sp.continuousAt.eventually_ne h.2)).mono
        fun _ h => Q_Φ h.1 h.2

lemma pull (h : RingPoint p) {k : ℕ} (hk : k ≤ 61) {w : Hy ℝ} {f : Hy (V 4 → A)}
    (hf : J k w f (Φ p)) : J k w (fun x => f (Φ x)) p :=
  hf.comp h.image.good h.good (.of_forall rfl) (h.jΦ.of_le hk) (h.jqΦ.of_le hk)

end RingPoint

/-! ## Gauge estimates -/

def W (x : V 4) := (t x) ^ (-1.25 : ℝ)
def B (x : V 4) := (t x) ^ (-2 : ℝ) * (Q x) ^ (-0.2 : ℝ)

lemma Late.gain (h : Late p) : (t p)⁻¹ * W p ≲ B p := by
  refine Bound.of_le ?_ ?_
  · exact h.good.t_pos.mono fun ht => mul_nonneg (inv_nonneg.mpr ht.le)
      (Real.rpow_nonneg ht.le _)
  filter_upwards [h.large, h.good.ev] with i ht hp
  rw [W, ← Real.rpow_neg_one, ← Real.rpow_add hp.t_pos]
  refine le_trans (Real.rpow_le_rpow_of_exponent_le (by linarith)
    (by norm_num : (-1:ℝ) + -1.25 ≤ -2 + -0.2)) ?_
  rw [Real.rpow_add hp.t_pos]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hp.Q_pos hp.Q_le (by norm_num))
    (Real.rpow_nonneg hp.t_pos.le _)

lemma RingPoint.BΦ (h : RingPoint p) (ha : Ev (α p ≤ 1)) : B (Φ p) ≲ B p := by
  unfold B
  refine Bound.mul .rfl ?_
  let k := (6 : ℝ) ^ (-0.2 : ℝ)
  have hk : 0 < k := Real.rpow_pos_of_pos (by norm_num) _
  refine Bound.of_at k⁻¹ ?_
  filter_upwards [h.image.low, ha, h.good.ev] with i hi a hp
  rw [abs_of_pos (Real.rpow_pos_of_pos (inside hi).Q_pos _),
    abs_of_pos (Real.rpow_pos_of_pos hp.Q_pos _)]
  refine le_trans (Real.rpow_le_one_of_one_le_of_nonpos (one_le_Q hi) (by norm_num)) ?_
  rw [le_inv_mul_iff₀ hk, mul_one]
  exact Real.rpow_le_rpow_of_nonpos hp.Q_pos (le_trans (le_abs_self _) (Q_bdd hp a)) (by norm_num)

structure Strong (F : Hy GaugeFn) (p : Hy (V 4)) : Prop where
  valJ : J 61 (W p) F p
  gradJ : J 60 (B p) (grad F) p

variable {F : Hy GaugeFn}

/-- It's enough to control one radial derivative of the gauge.
The other derivatives then follow using scaling and boosts. -/
lemma Late.of_R (h : Late p) (hf : J 61 (W p) F p) (hr : J 60 (B p) (R F) p) :
    Strong F p := by
  have ht : J 60 (B p) (pd 0 F) p :=
    (((h.good.j_t_inv.smul (hf.Z h.good 0)).mono h.gain).sub hr).congr_inside h.good
      fun x hx => pd0 _ hx.t_pos.ne'
  refine ⟨hf, J.pi (fun i => ?_)⟩
  cases i using Fin.cases with
  | zero => exact ht
  | succ i =>
    exact (((hf.X h.good i).mono h.gain).sub
      ((h.good.j_n.apply i).smul_one_left ht)).congr_all fun _ => pd_succ ..

lemma c'_zero (h : 1/2 < s) : deriv c s = 0 := by
  have e : c =ᶠ[𝓝 s] fun _ => 0 :=
    (eventually_ge_nhds h).mono fun _ => c_zero
  rw [e.deriv_eq, deriv_const]

lemma RingPoint.clipped (h : RingPoint p) (hf : Strong F (Φ p)) :
    J 60 (B p) (fun x => deriv c (α x) • (fderiv ℝ F (Φ x) (N x))) p := by
  by_cases ha : Ev (α p ≤ 1)
  · refine ((h.map_α cd_c.deriv' ha).of_le (by decide)).smul_one_left ?_
    have hj := (h.pull (by decide) hf.gradJ).mono (h.BΦ ha)
    have jN : J 60 1 N p := (J.std 0).tx h.good.j_n
    have js : J 60 (B p) (fun x => ∑ i, N x i • grad F (Φ x) i) p :=
      J.sum (f := fun i x => N x i • grad F (Φ x) i)
        fun i => (jN.apply i).smul_one_left (hj.apply i)
    exact js.congr_all fun x => (sum_smul_grad ..).symm
  · refine J.zero.congr h.good ((ev_not.mpr ha).mono fun ha => ?_)
    have hl := lt_trans (by norm_num : (1:ℝ)/2 < 1) (lt_of_not_ge ha)
    filter_upwards [continuous_α.continuousAt.eventually (lt_mem_nhds hl)] with x hx
    rw [c'_zero hx, zero_smul]

lemma RingPoint.strong_corr (h : RingPoint p) (hf : Strong F (Φ p)) :
    Strong (corr F) p := by
  have jf : J 61 (W p) (fun x => F (Φ x)) p := h.pull le_rfl hf.valJ
  have jχ := h.map_ρ cd_χ
  have j : J 61 (W p) (corr F) p := jχ.smul_one_left jf
  have j₁ := (jχ.of_le (by decide)).smul_one_left (h.clipped hf)
  have j₂ := (((h.map_ρ cd_χ.deriv').smul_one_left
    (h.good.j_t_inv.smul_one_right h.jρ)).smul jf).mono h.gain
  refine h.toLate.of_R j ((j₁.add (j₂.of_le (by decide))).congr h.good ?_)
  filter_upwards [(j.reg h.good).diff (by decide),
    (hf.valJ.reg h.image.good).diff (by decide), h.nz] with i d f n
  exact (d.and ((cd_Φ n).continuousAt.eventually f)).mono fun _ h => R_corr h.1 h.2

/-! ### Combining gauge terms -/

lemma grad_germ {f g : V 4 → A} (h : f =ᶠ[𝓝 x] g) : grad f =ᶠ[𝓝 x] grad g := by
  filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
  funext i
  simp only [grad, pd, hy]

lemma strong_of_gauge (h : Gauge E p) : Strong (H E) p := ⟨h.1, h.2⟩

lemma Strong.congr {F' : Hy GaugeFn} (hf : Strong F p) (hp : Good p)
    (he : Ev (F' =ᶠ[𝓝 p] F)) : Strong F' p :=
  ⟨hf.valJ.congr hp he, hf.gradJ.congr hp (he.mono fun h => grad_germ h)⟩

lemma Strong.combine {F₁ F₂ : Hy GaugeFn} (hf : Strong F p) (hp : Good p)
    (h₁ : Strong F₁ p) (h₂ : Strong F₂ p) :
    Strong (fun x => F x + (F₁ x - F₂ x)) p := by
  refine ⟨hf.valJ.add (h₁.valJ.sub h₂.valJ),
    (hf.gradJ.add (h₁.gradJ.sub h₂.gradJ)).congr hp ?_⟩
  filter_upwards [(hf.valJ.reg hp).diff (by decide), (h₁.valJ.reg hp).diff (by decide),
    (h₂.valJ.reg hp).diff (by decide)] with i d d₁ d₂
  filter_upwards [d, d₁, d₂] with x d d₁ d₂
  refine (grad_add d (d₁.sub d₂)).trans ?_
  exact congrArg _ (funext fun _ => pd_sub d₁ d₂)

lemma strong_b (h : Input T g D E) (hp : Late p) : Strong (b g E) p := by
  have hg := strong_of_gauge (h.ref.decay hp.time hp.low).1
  by_cases hr : Ev (1/2 ≤ ρ p)
  · have r : RingPoint p := ⟨hp, hr⟩
    exact hg.combine hp.good
      (r.strong_corr (strong_of_gauge (h.collar r.image.time r.collar).1))
      (r.strong_corr (strong_of_gauge (h.ref.decay r.image.time r.image.low).1))
  refine hg.congr hp.good ?_
  filter_upwards [hp.large, ev_not.mpr hr] with i t a
  filter_upwards [corr_zero t (lt_of_not_ge a) (H E), corr_zero t (lt_of_not_ge a) (H g)]
    with x hE hg
  rw [b, hE, hg, sub_self, add_zero]

end Freeze

/-! ## From interior evolution to decay on its domain -/

namespace Finish
open Freeze

variable {p : Hy (V 4)} {x : V 4}

lemma cd_chart (h : Inside x) :
    ContDiffAt ℝ 60 (fun y => chart y.1 y.2) (x, 0) := by
  have j₁ : ContDiffAt ℝ 60 Prod.fst (x, (0 : V 4)) := contDiffAt_id.fst
  have j₂ : ContDiffAt ℝ 60 Prod.snd (x, (0 : V 4)) := contDiffAt_id.snd
  have jv := (h.cd_n.comp _ j₁).add (contDiff_sp.contDiffAt.comp _ j₂)
  have jθ := h.cd_θ.comp _ j₁
  have jd := (jθ.add (jv.dotProduct jv)).sqrt (h.den_arg _).ne'
  have jt := (cd_t.comp _ j₁).mul ((contDiffAt_const (c := (1:ℝ))).add (cd_t.comp _ j₂))
  exact jt.tx ((jt.div jd (h.den_pos _).ne').smul jv)

section

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

def Close (w : ℝ) (f g : V 4 → A) (x : V 4) :=
  let δ := fun z => f (chart x z) - g (chart x z)
  ContDiffAt ℝ 60 δ 0 ∧ jnorm 60 δ 0 ≤ w

variable {f : Hy (V 4 → A)} {g : V 4 → A} {w : Hy ℝ} {w₀ : ℝ}

lemma close (hx : Inside x) (hp : Good p) (jf : NearJet 60 f g p x)
    (hw : Near (𝓝 w₀) w) (hpos : 0 < w₀) : Ev (Close w f g p) := by
  have jδ : NearJet 60 (fun y => f y - g y) (fun _ => 0) p x :=
    (jf.sub (jf.cd₀.nearJet jf.point)).congr (.of_forall .rfl)
      (.of_forall fun y => sub_self _)
  have jc : NearJet 60 (chart p) (chart x) 0 0 :=
    ((NearJet.const jf.point (.const 0)).prodMk (.id (.const 0))).post (cd_chart hx)
  have j := jc.andThen (jδ.congr_point (hp.ev.mono fun h => h.chart_zero.symm) hx.chart_zero.symm)
  have hp' : jnorm 60 (fun _ : V 4 => (0 : A)) 0 < w₀ :=
    lt_of_eq_of_lt jnorm_zero_fun hpos
  exact j.cd.and ((j.jnorm.ev_lt hw hp').mono fun h => h.le)

lemma close_J (h : Ev (Close w f g p)) (jg : J 60 w g p) : J 60 w f p := by
  have j : J 60 w (fun y => f y - g y) p := JetAt.of_bound .rfl h
  exact (j.add jg).congr_all fun _ => (sub_add_cancel ..).symm

end

structure Path (T : ℝ) (g : MetricFn) (D : Hy Data) (E : Hy MetricFn)
    (I : Hy (Set ℝ)) (u : Hy MetricFn) : Prop where
  input : Input T g D E
  slab : Ev (Slab T D E (b g E) I u)
  tends {p : Hy (V 4)} {x : V 4} : Near (𝓝 x) p → T < t x →
    Ev (t p ∈ I) ∧ NearJet 63 u g p x

variable {T : ℝ} {g : MetricFn} {D : Hy Data} {E u : Hy MetricFn} {I : Hy (Set ℝ)}

def Ready (a : ℝ) (u g : MetricFn) : Prop :=
  ∀ x, t x = a → rad (sp x) ≤ t x - 1 →
    Close (t x)⁻¹ (dev u) (dev g) x ∧ Close (t x * Q x)⁻¹ (grad u) (grad g) x

namespace Path

lemma ready_fixed (h : Path T g D E I u) (a : ℝ) (ha : T < a) : Ev (Ready a u g) := by
  refine ev_forall.mpr fun p => ev_imp.mpr fun ht => ev_imp.mpr fun hp => ?_
  obtain ⟨y, hy, hn⟩ := (isCompact_rad_le (a-1)).exists_near (x := sp p)
    ((hp.and ht).mono fun h => h.2 ▸ h.1)
  let x := tx a y
  have hx : Inside x := by
    unfold Inside x; rw [sp_tx, t_tx]
    exact lt_of_le_of_lt hy (by linarith)
  have np : Near (𝓝 x) p :=
    (hn.map (continuous_const.tx continuous_id).continuousAt).congr (ht.mono fun ht => by
      rw [← ht]; exact tx_sp _)
  have gp : Good p := np.ev hx.eventually
  have j := (h.tends np ha).2
  have nt := np.map ct_t.continuousAt
  have nq := np.map (hx.cd_Q (m := 0)).continuousAt
  have pos := mul_pos hx.t_pos hx.Q_pos
  exact (close hx gp ((j.of_le (by decide)).sub (.fixed np))
    (nt.inv hx.t_pos.ne') (inv_pos.mpr hx.t_pos)).and
      (close hx gp (j.grad (by decide)) ((nt.mul nq).inv pos.ne') (inv_pos.mpr pos))

variable {a r : Hy ℝ}

lemma ready (h : Path T g D E I u) (hr : Near atTop r) :
    ∃ a : Hy ℝ, Near atTop a ∧ Ev (a ≤ r ∧ Ready a u g) := by
  obtain ⟨k, hk, hs⟩ := overspill (fun k => ∃ a : ℝ, (k:ℝ) ≤ a ∧ a ≤ r ∧ Ready a u g)
    (fun k => by
      obtain ⟨s, hs⟩ := exists_gt (max T (k:ℝ))
      obtain ⟨ht, hk⟩ := max_lt_iff.mp hs
      exact ((near_atTop.mp hr s).and (h.ready_fixed s ht)).mono fun h => ⟨s, hk.le, h⟩)
  obtain ⟨a, ha⟩ := ev_exists.mp hs
  exact ⟨a, tendsto_atTop_mono' _ ha.left (hk.map tendsto_natCast_atTop_atTop),
    ha.right⟩

lemma gauge (h : Path T g D E I u) (hp : Late p) (hm : Ev (t p ∈ Ici T ∩ I)) :
    GaugeBounds u p := by
  have hb := (strong_b h.input hp).congr hp.good
    ((h.slab.and hm).mono fun h => h.1.gauge _ h.2)
  exact ⟨hb.valJ.of_le (by decide), hb.gradJ⟩

lemma collar (h : Path T g D E I u) (hp : Late p) (hm : Ev (t p ∈ Ici T ∩ I))
    (ha : Ev (α p ≤ 0)) : CollarBounds u p := by
  have he : Ev (u =ᶠ[𝓝 p] E) :=
    (h.slab.and (hm.and ha)).mono fun h => h.1.agree _ h.2.1 h.2.2
  have hc := (h.input.collar hp.time ((hp.low.and ha).mono fun h =>
    abs_le.mpr ⟨h.1, h.2.trans zero_le_one⟩)).2
  exact ⟨hc.field.congr hp.good (he.mono fun h => h.mono fun _ e => by rw [dev, dev, e]),
    hc.der.congr hp.good (he.mono fun h => grad_germ h),
    hc.long.congr hp.good (he.mono fun h => h.mono fun _ e => by rw [κ, κ, e])⟩

lemma late_of_region (ha : Near atTop a) (hp : Ev (LR.region a r p)) : Late p :=
  ⟨tendsto_atTop_mono' _ (hp.mono fun h => h.1.1) ha,
    hp.mono fun h => by unfold α; linarith [h.2]⟩

lemma solution (h : Path T g D E I u) (hr : Ev (r ∈ I))
    (ha : Near atTop a) (hd : Ev (Ready a u g)) : Solution a r u := by
  have mem {p : Hy (V 4)} (hp : Ev (LR.region a r p)) : Ev (t p ∈ Ici T ∩ I) := by
    filter_upwards [h.slab, hp, hr, near_atTop.mp ha T] with i s p r t
    exact ⟨t.trans p.1.1, s.connected.out s.mem r ⟨t.trans p.1.1, p.1.2⟩⟩
  refine ⟨ha, ?_, fun hp => h.gauge (late_of_region ha hp) (mem hp), ?_,
    fun hp hb => h.collar (late_of_region ha hp) (mem hp)
      (hb.mono fun hb => by unfold α; linarith)⟩
  · refine ev_forall.mpr fun p => ev_imp.mpr fun hp => ?_
    filter_upwards [h.slab, mem hp] with i s p
    have v := s.vacuum _ p
    exact ⟨⟨v.cd, v.sliced.mono fun _ h => h.isSymm, v.sliced.self_of_nhds.det_ne⟩, v.ricci⟩
  · intro p hp ht
    have hl := late_of_region ha hp
    have hg := (h.input.ref.decay hl.time hl.low).2
    have hc := (hd.and (ht.and hp)).mono fun h => h.1 _ h.2.1 h.2.2.2
    exact ⟨close_J hc.left hg.field, close_J hc.right hg.der⟩

lemma decay [Estimate] (h : Path T g D E I u) (hp : Late p) (hm : Ev (t p ∈ I)) :
    Decay u p := by
  obtain ⟨a, ha, hd⟩ := h.ready hp.time
  exact Estimate.decay (h.solution hm ha hd.right) p
    ((hd.left.and hp.low).mono fun h => ⟨⟨h.1, le_rfl⟩, by
      have hl := h.2; unfold α at hl; linarith⟩)

/-! ## Continuation -/

lemma smallU (hp : Late p) : Near (𝓝 0) (U p) := by
  refine near_bound ?_ (hp.time.map (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<0.14)))
  refine Bound.of_le (hp.good.ev.mono fun h => mul_nonneg (Real.rpow_nonneg h.t_pos.le _)
    (Real.rpow_nonneg h.Q_pos.le _)) (hp.good.ev.mono fun h => ?_)
  rw [show (-0.14:ℝ) = -0.44 + 0.3 by norm_num, Real.rpow_add h.t_pos]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow h.Q_pos.le h.Q_le (by norm_num)) (Real.rpow_nonneg h.t_pos.le _)

lemma smallP (hp : Late p) : Near (𝓝 0) (P p) := by
  refine near_bound ?_ (hp.time.map (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<0.95)))
  exact Bound.of_le (hp.good.ev.mono fun h => mul_nonneg (Real.rpow_nonneg h.t_pos.le _)
    (Real.rpow_nonneg h.Q_pos.le _)) (hp.low.mono fun h =>
      mul_le_of_le_one_right (Real.rpow_nonneg (inside h).t_pos.le _)
        (Real.rpow_le_one_of_one_le_of_nonpos (one_le_Q h) (by norm_num)))

abbrev State := Mat 4 4 × (Fin 4 → Mat 4 4)

lemma all_times {I : Set ℝ} {d : Data} {e u : MetricFn} {b : GaugeFn}
    (s : Slab T d e b I u) {a : ℝ} (ha : a ∈ I) {K : Set State} (hc : IsCompact K)
    (hs : ∀ z ∈ K, Sliced z.1)
    (hk : ∀ x, a ≤ t x → t x ∈ Ici T ∩ I → 0 ≤ α x → (u x, grad u x) ∈ K) :
    Ici T ⊆ I := by
  let z : V 4 → State := fun x => (u x, grad u x)
  have v {x} (hx : x ∈ region T a) :=
    s.vacuum x ⟨hx.1.1, s.connected.out s.mem ha hx.1⟩
  have hz : ContinuousOn z (region T a) := fun x hx =>
    ((v hx).cd.continuousAt.prodMk
      ((v hx).cd.grad (k := 0) (by decide)).continuousAt).continuousWithinAt
  intro r hr
  refine s.through hr (hc.union ((compact_region T a).image_of_continuousOn hz)) ?_ ?_
  · rintro z (h|⟨x,hx,rfl⟩)
    · exact hs z h
    · exact (v hx).sliced.self_of_nhds
  · intro x hx hα
    rcases le_total a (t x) with h|h
    · exact .inl (hk x h ⟨hx.2.1, hx.1⟩ hα)
    · exact .inr ⟨x, ⟨⟨hx.2.1, h⟩, hα⟩, rfl⟩

variable [Estimate]

lemma late_K (h : Path T g D E I u) :
    ∃ K : Set State, IsCompact K ∧ (∀ z ∈ K, Sliced z.1) ∧
      ∀ {p : Hy (V 4)}, Late p → Ev (t p ∈ Ici T ∩ I) → Ev ((u p, grad u p) ∈ K) := by
  let z : State := (eta 4, 0)
  have he : ∀ᶠ y in 𝓝 z, y.1.IsSymm → Sliced y.1 :=
    (continuous_fst.continuousAt (x := z)).eventually (sliced_eta 4).eventually_symm
  obtain ⟨ε, hε, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp he
  refine ⟨_, (isCompact_closedBall z ε).inter_right (isClosed_isSymm.preimage continuous_fst),
    fun y hy => hs hy.1 hy.2, fun hp hm => ?_⟩
  have hd := h.decay hp (hm.mono fun h => h.2)
  have ng := eta_of_J hp.good hd.field (smallU hp)
  have nd := tendsto_zero_iff_norm_tendsto_zero.mpr (near_bound (hd.der.val hp.good) (smallP hp))
  exact ((ng.prodMk nd).mem (Metric.closedBall_mem_nhds z hε)).and
    ((h.slab.and hm).mono fun h => (h.1.vacuum _ h.2).sliced.self_of_nhds.isSymm)

lemma continue_path (h : Path T g D E I u) : Ev (Ici T ⊆ I) := by
  obtain ⟨K, hc, hs, hk⟩ := h.late_K
  have cont (a : Hy ℝ) (ha : Near atTop a) : Ev (a ∈ I → Ici T ⊆ I) := by
    have hv : Ev (∀ x, a ≤ t x → t x ∈ Ici T ∩ I → 0 ≤ α x → (u x, grad u x) ∈ K) :=
      ev_forall.mpr fun p => ev_imp.mpr fun ht => ev_imp.mpr fun hm => ev_imp.mpr fun hp =>
        hk ⟨tendsto_atTop_mono' _ ht ha, hp.mono fun h => (by linarith)⟩ hm
    exact (h.slab.and hv).mono fun h ha => all_times h.1 ha hc hs h.2
  obtain ⟨s, hs, hcont⟩ := exists_set_of_near (fun a => a ∈ I → Ici T ⊆ I) cont
  obtain ⟨a, ha, hat⟩ := ((show ∀ᶠ a in atTop, a ∈ s from hs).and (eventually_gt_atTop T)).exists
  have hm : Ev (a ∈ I) := (h.tends (.const (tx a 0)) hat).1
  exact (hcont.and hm).mono fun h => h.1 _ ha h.2

lemma output (h : Path T g D E I u) : Output T D E u := by
  have hc := h.continue_path
  exact ⟨(h.slab.and hc).mono (fun h =>
    ⟨fun x hx => h.1.vacuum x ⟨hx, h.2 hx⟩, h.1.data, fun x hx => h.1.agree x ⟨hx, h.2 hx⟩⟩),
    fun ht ha => h.decay ⟨ht, ha⟩ ((hc.and (near_atTop.mp ht T)).mono fun h => h.1 h.2)⟩

end Path
end Finish

public theorem api [Estimate] [Ein.Reduction] [Ein.Evolution] [Ein.CauchyAPI]
    [FinitePropagation] [VarSymAPI] [GalerkinAPI] [Wave.ReductionAPI] [Gate.StressAPI] :
    API where
  solve h := by
    obtain ⟨I, u, s, j⟩ := Evo.solve h (Freeze.prepare h)
    exact ⟨u, Finish.Path.output ⟨h, s, j⟩⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Past.WP.api

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.WP
