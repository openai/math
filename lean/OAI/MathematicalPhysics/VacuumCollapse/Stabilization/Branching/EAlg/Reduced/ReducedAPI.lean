module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced.Reduced
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.QForm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein.ReduceLambda
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.GeometryAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SmoothAt
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorProjection
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced

/-!
# Reduced system identities

Cut-point for the differential identities of Ha2 and related uses
(e.g. Cg2 scale freedom, collinear identity of [V] K). We work with
local operators (`EAlg.Reduced`) on four-dimensional coordinate charts,
leaving nonlocal feedback to callers.

* Scale shifts and their derivative.
* Principal variation at null; pure-gauge amplitude `emit`.
* `qform`, wave form with quadratic nonlinearity.
* `ReducedAPI` gathers results, including:
  * Einstein interpretation and propagation operators,
  * identities also for the linearization,
  * covariance under changes of coordinates.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching SmoothBranching.EAlg

open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.SmoothAt

open Matrix SmoothBranching.WJ Filter
open SmoothBranching.PDE.Ein (Settings)
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "X" => V 4
local notation "G" => Ten ℝ
local notation "M" => Mat 4 4
local notation "N" => Mat 10 10
local notation "Z" => (Param × Jet1 G)
local notation "Z₂" => (Param × Jet2 G)
local notation "U" => (Ix → G)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {n : ℕ∞ω}

section Scale
open SmoothBranching.Extensions

/-! ## Scale redistribution

In the absence of the cosmological potential one can shift scale between the parameter
and the dependent variable. (More fundamentally, the equations are insensitive to this
split as long as `pot` is preserved.) `shift` is the jet increment corresponding to
`u ↦ u + f • scale`, `σ ↦ σ - 2 f`.
-/

def shift (f : Jet2 ℝ) : Z₂ :=
  ((0, (-2 : ℝ) • ((f.1.2, f.2) : Jet1 X), 0),
   (f.1.1 • scale, fun i => f.1.2 i • scale),
   fun i j => f.2 i j • scale)

def shift₁ (f : Jet2 ℝ) : Z := ((shift f).1, (shift f).2.1)

theorem shift_smul (r : ℝ) (f) : shift (r • f) = r • shift f := by
  unfold shift
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.smul_mk, Pi.smul_apply, smul_zero,
    smul_comm (-2 : ℝ) r]
  simp only [smul_eq_mul, mul_smul]
  rfl

theorem shift₁_smul (r : ℝ) (f) : shift₁ (r • f) = r • shift₁ f := by
  rw [shift₁, shift_smul]; rfl

theorem shift_j2 {f : X → ℝ} {p} (hf : ContDiffAt ℝ 2 f p) :
    shift (j2 f p) =
      ((0, (-2 : ℝ) • j1 (grad f) p, 0), j2 (fun y => f y • scale) p) := by
  have hd := hf.differentiableAt (by decide)
  refine Prod.ext ?_ (Prod.ext (Prod.ext rfl (funext fun i => (pd_smul_const hd _).symm)) ?_)
  · change ((0, (-2 : ℝ) • ((grad f p, hess f p) : Jet1 X), 0) : Param) = _
    rw [hess_grad hf]; rfl
  · funext i j
    symm
    have he : pd j (fun y => f y • scale) =ᶠ[𝓝 p] fun y => pd j f y • scale :=
      (hf.eventually (by decide)).mono fun _ h => pd_smul_const (h.differentiableAt (by decide)) _
    exact (congrFun (grad_congr he) i).trans
      (pd_smul_const ((hf.pd j (m := 1) le_rfl).differentiableAt (by decide)) _)

theorem rho_shift (z : Z) (f) : rho (z + shift₁ f) = rho z := by
  funext i
  simp only [rho, shift₁, shift, Prod.fst_add, Prod.snd_add, Pi.add_apply, Prod.smul_fst,
    Pi.smul_apply, size_add, size_smul, size_scale, smul_eq_mul]
  ring

theorem state_shift (z : Z) (f) : state (z + shift₁ f) = state z := by
  refine state_congr (body_shift ..) (fun i => ?_) (rho_shift ..)
  change dBody (z.2.1 + _ • scale) (z.2.2 i + _ • scale) = _
  rw [dBody_shift, map_add, map_smul, dBody_scale, smul_zero, add_zero]

theorem C_shift (z : Z) (f) : C (z + shift₁ f) = C z :=
  C_congr (add_zero _) (state_shift ..)

theorem corr_shift (z : Z) (f) (i j) :
    corr (z + shift₁ f) i j =
      corr z i j - (2 * f.2 i j) • body z.2.1 := by
  have hs (u v) : ddBody u scale v = 0 := by rw [ddBody_symm, ddBody_scale]
  simp only [corr, state_shift, rho_shift]
  simp only [shift₁, shift, Prod.fst_add, Prod.snd_add, Pi.add_apply, Prod.smul_snd,
    Pi.smul_apply, smul_eq_mul, body_shift, map_add, map_smul, dBody_scale, smul_zero, add_zero,
    add_smul, dBody_shift, ddBody_shift, _root_.add_apply,
    _root_.smul_apply, hs, ddBody_scale]
  rw [neg_mul, neg_smul]; abel

theorem m2_shift (z : Z) (d) (f) :
    m2 (z + shift₁ f) (d + (shift f).2.2) = m2 z d := by
  funext i j
  rw [m2, corr_shift, m2]
  simp only [shift₁, shift, Prod.fst_add, Prod.snd_add, Pi.add_apply]
  rw [lift_shift, mulVec_add, mulVec_smul, lift_scale]
  module

theorem pot_shift {z : Z} (h0 : z.1.2.2.2 = 0) (f) :
    pot (z + shift₁ f) = pot z := by
  have h : (z + shift₁ f).1.2.2.2 = z.1.2.2.2 := add_zero _
  simp only [pot, h, h0, zero_mul]

theorem resid_shift {z : Z₂} (h : Good z.2.1.1) (h0 : z.1.2.2.2 = 0) (f) :
    form.resid (z + shift f) = form.resid z :=
  (resid_congr (z := (z.1, z.2.1)) (z' := (z.1, z.2.1) + shift₁ f)
    (d := z.2.2) (d' := z.2.2 + (shift f).2.2)
    h (add_zero _).symm (add_zero _).symm (state_shift _ f).symm
    (m2_shift ..).symm (pot_shift (z := (z.1, z.2.1)) h0 f).symm).symm

theorem lc_ext {ι : Type*} [Fintype ι] {l m : LC ι ℝ}
    (ha : l.a = m.a) (he : ∀ j, l.resid j = m.resid j) : l = m := by
  have e (j) : l.lower j = m.lower j := by
    simpa only [LC.resid, ha, neg_inj, add_right_inj] using he (j, 0)
  have single (w : LC ι ℝ) i v : w.lower (0, Pi.single i v) = w.b i *ᵥ v := by
    simp [LC.lower, Pi.single_apply, apply_ite (mulVec _)]
  refine Prod.ext ha (Prod.ext ?_ ?_)
  · funext i
    apply mulVec_injective
    funext v
    exact (single l i v).symm.trans ((e _).trans (single m i v))
  · change l.c = m.c
    apply mulVec_injective
    funext v
    simpa [LC.lower] using e (v, 0)

theorem lin_resid {z : Z₂} (h : Good z.2.1.1) (j) :
    (form.lin z).resid j = fderiv ℝ form.resid z (0, j) :=
  Form.smoothAt.lin_resid (form_smoothAt h) j

theorem resid_diff {z : Z₂} (h : Good z.2.1.1) : DifferentiableAt ℝ form.resid z :=
  (form_resid_cd (n := 1) contDiffAt_id h).differentiableAt one_ne_zero

theorem lin_a (z : Z₂) : (form.lin z).a = psym z.2.1.1 := rfl

theorem lin_shift {z : Z₂} (h : Good z.2.1.1) (h0 : z.1.2.2.2 = 0) (f) :
    form.lin (z + shift f) = form.lin z := by
  have h' : Good (z + shift f).2.1.1 := (good_shift ..).mpr h
  apply lc_ext
  · exact psym_congr (body_shift ..)
  intro j
  rw [lin_resid h', lin_resid h]
  have hv := Varies.line z (0, j)
  refine ((Varies.line (z + shift f) (0, j)).map (resid_diff h')).unique
    ((hv.map (resid_diff h)).congr ?_)
  filter_upwards [(hv.snd.fst.fst.tendsto.eventually (isOpen_good.eventually_mem h))]
    with t ht
  rw [add_right_comm z (shift f), resid_shift ht]
  simp only [Prod.fst_add, Prod.smul_fst, smul_zero, add_zero, h0]

theorem fderiv_C_shift {z : Z} (h : Good z.2.1) (f) :
    fderiv ℝ C z (shift₁ f) = 0 := by
  have hd : ContDiffAt ℝ 1 C z := C_cd contDiffAt_id h
  refine fderiv_affine (hd.differentiableAt one_ne_zero) fun t => ?_
  rw [← shift₁_smul, C_shift, smul_zero, add_zero]

theorem fderiv_resid_shift {z : Z₂} (h : Good z.2.1.1) (h0 : z.1.2.2.2 = 0) (f) :
    fderiv ℝ form.resid z (shift f) = 0 := by
  refine fderiv_affine (resid_diff h) fun t => ?_
  rw [← shift_smul, resid_shift h h0, smul_zero, add_zero]

theorem lin_cd {z : Z₂} (h : Good z.2.1.1) : ContDiffAt ℝ ∞ form.lin z :=
  Form.smoothAt.lin (form_smoothAt h)

theorem fderiv_lin_shift {z : Z₂} (h : Good z.2.1.1) (h0 : z.1.2.2.2 = 0) (f) :
    fderiv ℝ form.lin z (shift f) = 0 := by
  refine fderiv_affine ((lin_cd h).differentiableAt (by decide)) fun t => ?_
  rw [← shift_smul, lin_shift h h0, smul_zero, add_zero]

end Scale

/-! ## Varying the principal symbol -/

section Principal

theorem invG_sym (u) : (invG u).IsSymm := (isSymm_mat _).inv

theorem psym_sym (u) : (psym u).IsSymm := (invG_sym u).smul _

theorem lin_a_sym (z : Z₂) : (form.lin z).a.IsSymm := psym_sym _

variable {u : G} {ζ : X}

theorem psym_diff (h : Good u) : DifferentiableAt ℝ psym u :=
  (psym_cd (n := 1) contDiffAt_id h).differentiableAt one_ne_zero

theorem fderiv_psym_sym (u k) : (fderiv ℝ psym u k).IsSymm :=
  SmoothBranching.fderiv_symm (.of_forall psym_sym) k

theorem fderiv_lin_a {z : Z₂} (h : Good z.2.1.1) (v) :
    (fderiv ℝ form.lin z v).a = fderiv ℝ psym z.2.1.1 v.2.1.1 := by
  have l := Varies.line z v
  exact (l.map ((lin_cd h).differentiableAt (by decide))).fst.unique
    (l.snd.fst.fst.map (psym_diff h))

theorem fderiv_psym_null (h : Good u) (hp : quadChar (body u) ζ = 0) (k) :
    bil (fderiv ℝ psym u k) ζ ζ =
      -(den u)⁻¹ * bil (mat (lift u *ᵥ k)) (invG u *ᵥ ζ) (invG u *ᵥ ζ) := by
  let w := invG u *ᵥ ζ
  have a : w ⬝ᵥ ζ = 0 := (dotProduct_comm ..).trans hp
  have b : mat (body u) *ᵥ w = ζ := mv_inv h.det_ne ζ
  have van {v} (hv : Good v) : w ⬝ᵥ mat (body v) *ᵥ psym v *ᵥ ζ = 0 := by
    rw [psym, smul_mulVec, mulVec_smul, invG, mv_inv hv.det_ne, dotProduct_smul, a, smul_zero]
  have l := Varies.line u k
  have v := (Varies.const w).dot (((l.map' (body_deriv u)).clm mat).mv
    ((l.map (psym_diff h)).mv (Varies.const ζ)))
  have hv := (v.congr
    ((l.tendsto.eventually (isOpen_good.eventually_mem h)).mono fun _ => van)).unique
    (Varies.const 0)
  rw [zero_dotProduct, zero_add, mulVec_zero, add_zero, dotProduct_add,
    dot_mv _ (mat (body u)), (isSymm_mat _).eq, b, psym, smul_mulVec,
    mulVec_smul, dotProduct_smul, smul_eq_mul] at hv
  change _ = _ * bil _ w w
  rw [lift_mulVec, map_add, map_smul, bil, bil, add_mulVec, smul_mulVec, b, dotProduct_add,
    dotProduct_smul, a, smul_zero, add_zero, neg_mul]
  exact eq_neg_of_add_eq_zero_right hv

theorem fderiv_psym_lorenz (h : Good u) (hp : quadChar (body u) ζ = 0)
    {k} (hk : sC u ζ *ᵥ k = 0) :
    bil (fderiv ℝ psym u k) ζ ζ = 0 := by
  rw [sC, ← mulVec_mulVec, lorenz_formula h.det_ne, sub_eq_zero] at hk
  rw [fderiv_psym_null h hp, bil, invG, hk, dotProduct_smul, dotProduct_comm, ← quadChar,
    hp, smul_zero, mul_zero]

/-- The residual source corresponding to stress `2 R (ζ ⊗ ζ)`. -/
def emit (u : G) (ζ : X) : G :=
  (2 / den u) • ((lift u)⁻¹ *ᵥ ten (vecMulVec ζ ζ))

theorem emit_lift (h : Good u) (ζ) :
    den u • (lift u *ᵥ emit u ζ) = (2 : ℝ) • ten (vecMulVec ζ ζ) := by
  rw [emit, mulVec_smul, mv_inv (lift_det h), smul_smul, mul_div_cancel₀ _ h.den_pos.ne']

theorem emit_norm (h : Good u) (ζ) :
    normE u *ᵥ emit u ζ = (2 : ℝ) • (dewitt (body u) *ᵥ ten (vecMulVec ζ ζ)) := by
  rw [normE, smul_mulVec, ← mulVec_mulVec, ← mulVec_smul, emit_lift h, mulVec_smul]

theorem symGauge_self (ζ : X) :
    symGauge ζ *ᵥ ζ = (2 : ℝ) • ten (vecMulVec ζ ζ) := by
  rw [symGauge_mulVec, ← map_smul]
  congr 1
  ext i j
  change 2 * ζ i * ζ j = 2 * (ζ i * ζ j)
  rw [mul_assoc]

theorem emit_eq (h : Good u) (ζ) :
    emit u ζ = sJ u ζ *ᵥ psym u *ᵥ ζ := by
  rw [sJ, ← mulVec_mulVec, ← mulVec_mulVec, psym, smul_mulVec, mulVec_smul, invG,
    mv_inv h.det_ne, mulVec_smul, symGauge_self, mulVec_smul, mulVec_smul,
    smul_smul, emit, div_eq_inv_mul]

theorem emit_lorenz (h : Good u) (hp : quadChar (body u) ζ = 0) :
    sC u ζ *ᵥ emit u ζ = 0 := by
  rw [emit_eq h, mulVec_mulVec, sC_sJ_zero h hp, zero_mulVec]

theorem emit_tt (h : Good u) {k} (hk : sC u ζ *ᵥ k = 0) :
    emit u ζ ⬝ᵥ tt u *ᵥ k = 0 := by
  rw [emit_eq h, mv_dot, mulVec_mulVec, sJ_tt h, hk, dotProduct_zero]

theorem emit_cd {u : E → G} {ζ : E → X}
    (hu : ContDiffAt ℝ n u x) (hζ : ContDiffAt ℝ n ζ x) (h : Good (u x)) :
    ContDiffAt ℝ n (fun y => emit (u y) (ζ y)) x := by
  have h' : ContDiffAt ℝ n
      (fun y => sJ (u y) (ζ y) *ᵥ psym (u y) *ᵥ ζ y) x := by
    smooth_at [sJ_cd, psym_cd]
    all_goals exact h
  exact h'.congr_of_eventuallyEq <|
    (hu.continuousAt.tendsto.eventually (isOpen_good.eventually_mem h)).mono
      fun _ h => emit_eq h _

end Principal

/-! ## Quadratic wave form

Coefficients extracted as derivatives to specify them canonically. All analytic
on `Good`. That the nonlinearity is exactly quadratic (with top degree
independent of parameters) is included in `ReducedAPI` below.
-/

section Quad

open scoped SmoothBranching.FastInstances.Normed

def low (z : Param × G) : U →L[ℝ] G :=
  fderiv ℝ (fun d => form.rhs (z.1, z.2, d)) 0

def quad (u : G) : U →L[ℝ] U →L[ℝ] G :=
  (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ (fun d => form.rhs (0, u, d))) 0

def qform : QForm Param SymIx where
  a := form.a
  c z := form.rhs (z.1, z.2, 0)
  b := low
  q z := quad z.2

theorem low_cd {z : Param × G} (h : Good z.2) : ContDiffAt ℝ n low z := by
  refine ContDiffAt.fderiv (f := fun (w : Param × G) d => form.rhs (w.1, w.2, d))
    (g := fun _ => 0) ?_ contDiffAt_const le_rfl
  exact form_rhs_cd (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.prodMk contDiffAt_snd)) h

private theorem cd_const_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (r : ℝ) (h : ContDiffAt ℝ n f x) :
    ContDiffAt ℝ n (fun v => r • f v) x :=
  h.const_smul _

theorem quad_cd {u} (h : Good u) : ContDiffAt ℝ n quad u := by
  unfold quad
  apply cd_const_smul
  refine ContDiffAt.fderiv (f := fun v => fderiv ℝ (fun d => form.rhs (0, v, d)))
    (g := fun _ => 0) ?_ contDiffAt_const le_rfl
  refine ContDiffAt.fderiv (f := fun (z : G × U) d => form.rhs (0, z.1, d))
    (g := Prod.snd) ?_ contDiffAt_snd le_rfl
  exact form_rhs_cd (contDiffAt_const.prodMk (contDiffAt_fst.fst.prodMk contDiffAt_snd)) h

theorem qform_smooth {z : Param × G} (h : Good z.2) : qform.Smooth z :=
  ⟨form_a_cd contDiffAt_id h,
    form_rhs_cd (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const)) h,
    low_cd h, (quad_cd h).fun_comp z contDiffAt_snd⟩

theorem qform_rhs (r) (z : Z) :
    (qform.form r).rhs z =
      r ^ 2 • form.rhs (z.1, z.2.1, 0) +
        r • low (z.1, z.2.1) z.2.2 + quad z.2.1 z.2.2 z.2.2 := rfl

end Quad

/-! ## Pulse

Parameter increment for variations of the target jet and stress.
-/

section Pulse

open SmoothBranching.PDE.Ein (target)

def pulse (b : Jet1 X) (t : LoadPair) : Param :=
  ((target b.1, fun i => target (b.2 i)), 0, t, 0)

theorem pulse_smul (r : ℝ) (b t) : r • pulse b t = pulse (r • b) (r • t) := by
  have e (x : X) : r • target x = target (r • x) := by
    simp only [target, Prod.smul_mk, smul_zero]
  simp only [pulse, Prod.smul_mk, smul_zero, e, Prod.smul_fst]
  have e' : r • (fun i => target (b.2 i)) = fun i => target ((r • b).2 i) :=
    funext fun _ => e _
  rw [e']

theorem B_pulse (p b t u) : B (p + pulse b t, u) = B (p, u) :=
  B_congr (add_zero _) rfl

theorem gaugeBase_add_target (s : Settings) (x : X) (g : M) :
    PDE.Ein.gaugeBase (s + target x) g = PDE.Ein.gaugeBase s g + x := by
  have he : (s + target x).2 = s.2 := add_zero _
  unfold PDE.Ein.gaugeBase PDE.Ein.background PDE.Ein.damping
  simp only [he, Prod.fst_add]
  exact add_sub_right_comm s.1 x _

theorem state_pulse (p b t j) : state (p + pulse b t, j) = state (p, j) :=
  state_basic rfl (add_zero _)

theorem C_pulse (p b t j) : C (p + pulse b t, j) = C (p, j) + b.1 := by
  simp only [C, m0, m1_congr (state_pulse ..), state_pulse, PDE.Ein.gauge]
  rw [show (p + pulse b t).1.1 = p.1.1 + target b.1 from rfl, gaugeBase_add_target,
    add_assoc]

theorem fderiv_C_pulse {z : Z} (h : Good z.2.1) (b t) :
    fderiv ℝ C z (pulse b t, 0) = b.1 := by
  have hd : ContDiffAt ℝ 1 C z := C_cd contDiffAt_id h
  refine fderiv_affine (hd.differentiableAt one_ne_zero) fun r => ?_
  have e : z + r • ((pulse b t, 0) : Z) = (z.1 + pulse (r • b) (r • t), z.2) :=
    Prod.ext (by simp only [Prod.fst_add, Prod.smul_fst, pulse_smul])
      (by simp only [Prod.snd_add, Prod.smul_snd, smul_zero, add_zero])
  rw [e, C_pulse]; rfl

end Pulse

section Metric

/-- Metric perturbation, mapping to physical variables at fixed scale splitting. -/
def vary (σ : ℝ) (u k : G) : G :=
  Real.exp (theta σ u) • (lift u *ᵥ k)

theorem vary_cd {σ : E → ℝ} {u k : E → G}
    (hσ : ContDiffAt ℝ n σ x) (hu : ContDiffAt ℝ n u x) (hk : ContDiffAt ℝ n k x) :
    ContDiffAt ℝ n (fun y => vary (σ y) (u y) (k y)) x := by
  unfold vary
  smooth_at [theta_cd, lift_cd]

theorem fderiv_phys (σ : ℝ) (u k : G) :
    fderiv ℝ (phys σ) u k = vary σ u k := by
  have h : HasFDerivAt size sizeL u := sizeL.hasFDerivAt
  have l := (((h.const_mul 2).const_add σ).exp).smul (body_deriv u)
  calc
    _ = Real.exp (theta σ u) • dBody u k + (Real.exp (theta σ u) * (2 * size k)) • body u :=
      DFunLike.congr_fun l.fderiv k
    _ = _ := by rw [vary, lift_mulVec, smul_add, mul_smul]

theorem Good.phys_det {u} (h : Good u) (σ) : (mat (phys σ u)).det ≠ 0 :=
  det_ne_smul (Real.exp_ne_zero _) h.det_ne

variable {u : X → G} {σ : X → ℝ} {x : X} {p : Param}

theorem j1_phys (hu : DifferentiableAt ℝ u x) (hσ : DifferentiableAt ℝ σ x)
    (hp : p.2.1.1 = grad σ x) :
    j1 (fun y => phys (σ y) (u y)) x =
      Real.exp (theta (σ x) (u x)) • state (p, j1 u x) := by
  refine Prod.ext rfl (funext fun i => ?_)
  have he :=
    (hσ.hasFDerivAt.add
      ((sizeL.hasFDerivAt.comp x hu.hasFDerivAt).const_mul 2)).exp
  have hl := he.smul ((body_deriv _).comp x hu.hasFDerivAt)
  let r := Real.exp (theta (σ x) (u x))
  calc
    _ = r • dBody (u x) (pd i u x) +
        (r * (pd i σ x + 2 * size (pd i u x))) • body (u x) :=
      DFunLike.congr_fun hl.fderiv (Pi.single i 1)
    _ = r • (dBody (u x) (pd i u x) +
        (p.2.1.1 i + 2 * size (pd i u x)) • body (u x)) := by
      rw [hp, mul_smul, ← smul_add]; rfl

theorem D_phys (hu : DifferentiableAt ℝ u x) (hσ : DifferentiableAt ℝ σ x)
    (hp : p.2.1.1 = grad σ x) (t) :
    D (p, j1 u x) t = dvg (j1 (fun y => phys (σ y) (u y)) x) t := by
  rw [D_apply, j1_phys hu hσ hp, dvg, dvg, chr_metric_smul (Real.exp_ne_zero _)]

theorem J_phys (hu : DifferentiableAt ℝ u x) (hσ : DifferentiableAt ℝ σ x)
    (hp : p.2.1.1 = grad σ x) (h : Good (u x)) (v) :
    vary (σ x) (u x) (J (p, j1 u x) v) =
      lie (j1 (fun y => phys (σ y) (u y)) x) v := by
  rw [vary, J_apply, j1_phys hu hσ hp, lie_smul_left]
  exact congrArg _ (mv_inv (lift_det h) _)

end Metric

section Pull

/-- Covariance matrix on reduced-system residuals. `v` on the pulling-back side,
`S` the Jacobian. -/
def residMap (S : M) (u v : G) : N :=
  (den u / den v) • ((lift v)⁻¹ * pullMat S * lift u)

theorem residMap_cd {S : E → M} {u v : E → G}
    (hS : ContDiffAt ℝ n S x) (hu : ContDiffAt ℝ n u x) (hv : ContDiffAt ℝ n v x)
    (h : Good (u x)) (h' : Good (v x)) :
    ContDiffAt ℝ n (fun y => residMap (S y) (u y) (v y)) x := by
  unfold residMap
  smooth_at [den_cd, lift_cd, pullMat_cd]
  · exact h
  · exact h'
  · exact h'.den_pos.ne'
  · exact lift_det h'

variable {S : M} {u v : G}

theorem residMap_det (hS : S.det ≠ 0) (h : Good u) (h' : Good v) :
    (residMap S u v).det ≠ 0 := by
  rw [residMap, det_smul, det_mul, det_mul, det_nonsing_inv, Ring.inverse_eq_inv]
  exact mul_ne_zero (pow_ne_zero _ (div_ne_zero h.den_pos.ne' h'.den_pos.ne'))
    (mul_ne_zero (mul_ne_zero (inv_ne_zero (lift_det h')) (pullMat_det hS)) (lift_det h))

theorem invG_phys (σ) (u) :
    invG u = Real.exp (theta σ u) • (mat (phys σ u))⁻¹ := by
  rw [phys, map_smul, mat_inv_real_smul, smul_inv_smul₀ (Real.exp_ne_zero _)]
  rfl

theorem psym_pull (hS : S.det ≠ 0) (h : Good u)
    {σ τ} (hp : mat (phys τ v) = pull (mat (phys σ u)) S) :
    S * psym v * Sᵀ =
      (Real.exp (theta τ v - theta σ u) * (den u / den v)) • psym u := by
  have ht : Sᵀ.det ≠ 0 := by rwa [det_transpose]
  rw [psym, psym, invG_phys τ v, hp, pull, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_assoc, mul_inv_mat hS,
    Matrix.one_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc, inv_mul_mat ht,
    Matrix.mul_one, invG_phys σ u, Real.exp_sub]
  simp only [smul_smul]
  congr 1
  field_simp [h.den_pos.ne']

def pullSettings (φ : X → X) (s : X → Settings) (x : X) : Settings :=
  pullS (jacmat φ x) (hess φ x) (s (φ x))

theorem pullS_one (s) : pullS 1 0 s = s := by
  have hz : (of (fun _ _ => 0) : M) = 0 := rfl
  simp [pullS, hz, Matrix.one_apply]

theorem pullS_zero (S : M) : pullS S 0 0 = 0 := by
  have hz : (of (fun _ _ => 0) : M) = 0 := rfl
  simp [pullS, hz]
  rfl

end Pull

/-! ## Contract -/

/-- Constraint evaluated on actual fields; also see `C_phys`. -/
def constraint (p : X → Param) (u : X → G) (x : X) : X :=
  C (p x, j1 u x)

def dConstraint (p : X → Param) (u : X → G) (q : X → Param) (v : X → G) (x : X) : X :=
  fderiv ℝ C (p x, j1 u x) (q x, j1 v x)

def IsAffine {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : U → F) : Prop :=
  ∀ d, f d = f 0 + fderiv ℝ f 0 d

open SmoothBranching.PDE.Ein (FΛ symGrad feed)

class ReducedAPI : Prop where
  /-- Global smooth clipping of the metric variable. -/
  exists_clip {K} (hc : IsCompact K) (hg : ∀ u ∈ K, Good u) :
    ∃ f : G → G, ContDiff ℝ ∞ f ∧
      (∀ u ∈ K, f =ᶠ[𝓝 u] id) ∧ IsCompact (Set.range f) ∧ ∀ v, Good (f v)

  -- Quadratic structure and collinear interactions.
  rhs_quad (p u d) :
    form.rhs (p, u, d) = form.rhs (p, u, 0) + low (p, u) d + quad u d d
  rhs_quad_zero (u d) :
    form.rhs (0, u, d) = quad u d d
  quad_sym (u d e) : quad u d e = quad u e d
  quad_null {u ζ k l} (h : Good u) (hp : quadChar (body u) ζ = 0)
      (hk : sC u ζ *ᵥ k = 0) (hl : sC u ζ *ᵥ l = 0) :
    quad u (modGrad ζ k) (modGrad ζ l) = (-(k ⬝ᵥ tt u *ᵥ l) / 2) • emit u ζ

  -- Dependencies.
  cw_affine {u} (h : Good u) (p) : IsAffine (fun d => cw (p, u, d))
  xw_affine {u} (h : Good u) (p) : IsAffine (fun d => xw (p, u, d))
  D_affine {u} (h : Good u) (p) : IsAffine (fun d => D (p, u, d))
  J_affine {u} (h : Good u) (p) : IsAffine (fun d => J (p, u, d))
  rhs_pulse {j : Jet1 G} (h : Good j.1) (p b t) :
    form.rhs (p + pulse b t, j) =
      form.rhs (p, j) + (normE j.1)⁻¹ *ᵥ (B (p, j.1) b - loadT j.1 t)
  cw_pulse {j : Jet1 G} (h : Good j.1) (p b t) :
    cw (p + pulse b t, j) = cw (p, j)
  xw_pulse {j : Jet1 G} (h : Good j.1) (p b t v) :
    (xw (p + pulse b t, j)).lower v =
      (xw (p, j)).lower v - psym j.1 *ᵥ (∑ i, v.1 i • b.2 i)

  -- Differential identities in actual fields. The stress is subtracted;
  -- in divergence formulas we always correct for this.
  C_phys {p : Param} {s : X → Settings} {σ : X → ℝ} {u : X → G} {x}
      (hs : p.1.1 = s x) (hd : p.2.1.1 = grad σ x)
      (hσ : DifferentiableAt ℝ σ x) (hu : DifferentiableAt ℝ u x) (h : Good (u x)) :
    C (p, j1 u x) = PDE.Ein.C s (fun y => mat (phys (σ y) (u y))) x

  resid_phys {p s σ t Λ} {u : X → G} {x} (hp : p = params s σ t Λ x)
      (hσ : ContDiffAt ℝ 2 σ x) (hu : ContDiffAt ℝ 2 u x) (h : Good (u x)) :
    normE (u x) *ᵥ form.resid (p, j2 u x) =
      -(dewitt (body (u x)) *ᵥ ten (FΛ Λ s (fun y => mat (phys (σ y) (u y))) x)) - loadT (u x) (t x)

  ward {p s σ t Λ} {u : X → G} {x} (hp : p =ᶠ[𝓝 x] params s σ t Λ)
      (hs : ContDiffAt ℝ 1 s x) (hσ : ContDiffAt ℝ 2 σ x)
      (hu : ContDiffAt ℝ 2 u x) (h : Good (u x)) :
    normE (u x) *ᵥ form.resid (p x, j2 u x) =
      ein Λ (j2 (fun y => phys (σ y) (u y)) x) +
        B (p x, u x) (j1 (constraint p u) x) - loadT (u x) (t x)

  /-- Linearization at fixed choice of scale splitting. -/
  dWard {p s σ t Λ q s' t'} {u v : X → G} {x}
      (hp : p =ᶠ[𝓝 x] params s σ t Λ)
      (hs : ContDiffAt ℝ 1 s x) (hσ : ContDiffAt ℝ 2 σ x)
      (hu : ContDiffAt ℝ 2 u x) (h : Good (u x))
      (hq : q =ᶠ[𝓝 x] params s' 0 t' 0)
      (hs' : ContDiffAt ℝ 1 s' x) (hv : ContDiffAt ℝ 2 v x) :
    fderiv ℝ normE (u x) (v x) *ᵥ form.resid (p x, j2 u x) +
        normE (u x) *ᵥ fderiv ℝ form.resid (p x, j2 u x) (q x, j2 v x) =
      fderiv ℝ (ein Λ) (j2 (fun y => phys (σ y) (u y)) x)
        (j2 (fun y => vary (σ y) (u y) (v y)) x) +
      (fderiv ℝ B (p x, u x) (q x, v x) (j1 (constraint p u) x) +
        B (p x, u x) (j1 (dConstraint p u q v) x)) -
          (fderiv ℝ loadT (u x) (v x) (t x) + loadT (u x) (t' x))

  DB {p s σ t Λ} {u : X → G} {x} (hp : p =ᶠ[𝓝 x] params s σ t Λ)
      (hs : ContDiffAt ℝ 1 s x) (hσ : ContDiffAt ℝ 1 σ x)
      (hu : ContDiffAt ℝ 1 u x) (h : Good (u x))
      {c} (hc : ContDiffAt ℝ 2 c x) :
    D (p x, j1 u x) (j1 (fun y => B (p y, u y) (j1 c y)) x) =
      normC (u x) *ᵥ (cw (p x, j1 u x)).resid (j2 c x)

  CJ {p s σ t Λ} {u : X → G} {x} (hp : p =ᶠ[𝓝 x] params s σ t Λ)
      (hs : ContDiffAt ℝ 1 s x) (hσ : ContDiffAt ℝ 2 σ x)
      (hu : ContDiffAt ℝ 2 u x) (h : Good (u x))
      {v} (hv : ContDiffAt ℝ 2 v x) :
    fderiv ℝ C (p x, j1 u x) (0, j1 (fun y => J (p y, j1 u y) (j1 v y)) x) =
      normX (u x) *ᵥ (xw (p x, j1 u x)).resid (j2 v x) +
        fderiv ℝ (constraint p u) x (v x)

  propagate {p s σ t Λ} {u : X → G} {x} (hp : p =ᶠ[𝓝 x] params s σ t Λ)
      (hs : ContDiffAt ℝ 2 s x) (hσ : ContDiffAt ℝ 3 σ x)
      (hu : ContDiffAt ℝ 3 u x) (h : Good (u x)) :
    normC (u x) *ᵥ (cw (p x, j1 u x)).resid (j2 (constraint p u) x) =
      D (p x, j1 u x) (j1 (fun y => normE (u y) *ᵥ form.resid (p y, j2 u y) + loadT (u y) (t y)) x)

  dPropagate {p s σ Λ q s' t'} {u v : X → G} {x} (hp : p =ᶠ[𝓝 x] params s σ 0 Λ)
      (hs : ContDiffAt ℝ 2 s x) (hσ : ContDiffAt ℝ 3 σ x)
      (hu : ContDiffAt ℝ 3 u x) (h : Good (u x))
      (hc : ∀ᶠ y in 𝓝 x, constraint p u y = 0)
      (hf : ∀ᶠ y in 𝓝 x, form.resid (p y, j2 u y) = 0)
      (hq : q =ᶠ[𝓝 x] params s' 0 t' 0)
      (hs' : ContDiffAt ℝ 2 s' x) (hv : ContDiffAt ℝ 3 v x) :
    normC (u x) *ᵥ (cw (p x, j1 u x)).resid (j2 (dConstraint p u q v) x) =
      D (p x, j1 u x)
        (j1 (fun y =>
          normE (u y) *ᵥ fderiv ℝ form.resid (p y, j2 u y) (q y, j2 v y) + loadT (u y) (t' y)) x)

  -- Covariance.
  pullSettings_comp {φ ψ : X → X} {x}
      (hf : ContDiffAt ℝ 2 φ x) (hg : ContDiffAt ℝ 2 ψ (φ x))
      (hd : (jacmat φ x).det ≠ 0) (hd' : (jacmat ψ (φ x)).det ≠ 0) (s) :
    pullSettings φ (pullSettings ψ s) x = pullSettings (ψ ∘ φ) s x

  C_pull {φ : X → X} {x} (hf : ContDiffAt ℝ 2 φ x)
      (hd : (jacmat φ x).det ≠ 0) {g} (hg : Coord.IsMetricAt 1 g (φ x)) (s) :
    PDE.Ein.C (pullSettings φ s) (Coord.pullback φ g) x =
      (jacmat φ x)ᵀ *ᵥ PDE.Ein.C s g (φ x)

  correction_pull {φ : X → X} {x} (hf : ContDiffAt ℝ 2 φ x)
      (hd : (jacmat φ x).det ≠ 0)
      {g : M} (hg : g.IsSymm) (hdg : g.det ≠ 0)
      {c : X → X} (hc : DifferentiableAt ℝ c (φ x)) (s) :
    let J := jacmat φ x
    let c' := fun y => (jacmat φ y)ᵀ *ᵥ c (φ y)
    symGrad (grad c' x) - feed (pullS J (hess φ x) s) (pull g J) (c' x)
      = pull (symGrad (grad c (φ x)) - feed s g (c (φ x))) J

  F_pull {φ : X → X} {x} (hf : ContDiffAt ℝ 3 φ x)
      (hd : (jacmat φ x).det ≠ 0) {g} (hg : Coord.IsMetricAt 2 g (φ x))
      {s} (hs : ContDiffAt ℝ 1 s (φ x)) (Λ) :
    FΛ Λ (pullSettings φ s) (Coord.pullback φ g) x =
      pull (FΛ Λ s g (φ x)) (jacmat φ x)

export ReducedAPI (exists_clip rhs_quad rhs_quad_zero quad_sym quad_null cw_affine xw_affine
  D_affine J_affine rhs_pulse cw_pulse xw_pulse C_phys resid_phys ward dWard DB CJ propagate
  dPropagate pullSettings_comp C_pull correction_pull F_pull)

section Consequences

variable [ReducedAPI]

theorem qform_one : qform.form 1 = form := by
  have e : (qform.form 1).rhs = form.rhs := by
    funext z
    rw [qform_rhs, one_pow, one_smul, one_smul]
    exact (rhs_quad ..).symm
  exact congrArg (Form.mk form.a) e

theorem qform_zero_rhs (p u d) :
    (qform.form 0).rhs (p, u, d) = form.rhs (0, u, d) := by
  rw [qform_rhs, rhs_quad_zero, pow_two, zero_mul, zero_smul, zero_smul, zero_add, zero_add]

theorem qform_zero_resid (p j) :
    (qform.form 0).resid (p, j) = form.resid (0, j) := by
  unfold Form.resid
  rw [show (qform.form 0).rhs (p, j.1) = _ from qform_zero_rhs p j.1.1 j.1.2]
  rfl

theorem fderiv_rhs_d (p) {u} (h : Good u) (d e) :
    fderiv ℝ form.rhs (p, u, d) (0, 0, e) =
      low (p, u) e + (2 : ℝ) • quad u d e := by
  have hcd : ContDiffAt ℝ 1 form.rhs (p, u, d) := form_rhs_cd contDiffAt_id h
  have l := Varies.line d e
  have hi := ((Varies.const p).prodMk ((Varies.const u).prodMk l)).map
    (hcd.differentiableAt one_ne_zero)
  have lo := ((Varies.const (form.rhs (p, u, 0))).add (l.clm (low (p, u)))).add
    ((l.clm (quad u)).clm_apply l)
  rw [hi.unique (lo.congr (.of_forall fun _ => (rhs_quad ..).symm)),
    zero_add, quad_sym _ e, two_smul ℝ]

theorem resid_pulse {j : Jet2 G} (h : Good j.1.1) (p b t) :
    form.resid (p + pulse b t, j) =
      form.resid (p, j) + (normE j.1.1)⁻¹ *ᵥ (B (p, j.1.1) b - loadT j.1.1 t) := by
  simp only [Form.resid, form_a]
  rw [rhs_pulse h]
  abel

theorem fderiv_resid_pulse {z : Z₂} (h : Good z.2.1.1) (b t) :
    fderiv ℝ form.resid z (pulse b t, 0) =
      (normE z.2.1.1)⁻¹ *ᵥ (B (z.1, z.2.1.1) b - loadT z.2.1.1 t) := by
  refine fderiv_affine (resid_diff h) fun r => ?_
  have e : z + r • ((pulse b t, 0) : Z₂) = (z.1 + pulse (r • b) (r • t), z.2) :=
    Prod.ext (by simp only [Prod.fst_add, Prod.smul_fst, pulse_smul])
      (by simp only [Prod.snd_add, Prod.smul_snd, smul_zero, add_zero])
  rw [e, resid_pulse h, map_smul, map_smul, ← smul_sub, mulVec_smul]

variable {s t : X → Settings} {σ τ : X → ℝ} {u v : X → G} {x : X}

theorem ten_FΛ {p Λ} (hp : p = params s σ 0 Λ x)
    (hσ : ContDiffAt ℝ 2 σ x) (hu : ContDiffAt ℝ 2 u x) (h : Good (u x)) :
    ten (FΛ Λ s (fun y => mat (phys (σ y) (u y))) x) =
      (-den (u x)) • (lift (u x) *ᵥ form.resid (p, j2 u x)) := by
  have e := resid_phys hp hσ hu h
  rw [Pi.zero_apply, map_zero, sub_zero] at e
  apply mv_inj (dewitt_det h.det_ne)
  rw [mulVec_smul, mulVec_mulVec, neg_smul, ← smul_mulVec, ← normE, e, neg_neg]

/-- Covariance in stress-free regions. -/
theorem resid_pull {φ : X → X} (hf : ContDiffAt ℝ 3 φ x) (hd : (jacmat φ x).det ≠ 0)
    (hs : ContDiffAt ℝ 1 s (φ x)) (ht : t =ᶠ[𝓝 x] pullSettings φ s)
    (hσ : ContDiffAt ℝ 2 σ (φ x)) (hu : ContDiffAt ℝ 2 u (φ x)) (h : Good (u (φ x)))
    (hτ : ContDiffAt ℝ 2 τ x) (hv : ContDiffAt ℝ 2 v x) (h' : Good (v x))
    (hm : (fun y => mat (phys (τ y) (v y))) =ᶠ[𝓝 x]
      Coord.pullback φ (fun y => mat (phys (σ y) (u y))))
    (Λ) :
    form.resid (params t τ 0 Λ x, j2 v x) =
      residMap (jacmat φ x) (u (φ x)) (v x) *ᵥ
        form.resid (params s σ 0 Λ (φ x), j2 u (φ x)) := by
  have hg := mat_isMetricAt (phys_cd hσ hu) (h.phys_det _)
  have pull (S : M) {m : M} (hs : m.IsSymm) :
      ten (pull m S) = pullMat S *ᵥ ten m := by
    rw [pullMat_mulVec, mat_ten_of_isSymm hs]; rfl
  apply mv_inj (lift_det h')
  apply smul_right_injective _ (neg_ne_zero.mpr h'.den_pos.ne')
  dsimp only
  rw [← ten_FΛ rfl hτ hv h', PDE.Ein.FΛ_congr Λ ht hm,
    F_pull hf hd hg hs, pull _ (PDE.Ein.FΛ_symm Λ s hg.eventually_isSymm),
    ten_FΛ rfl hσ hu h, mulVec_smul]
  rw [residMap, smul_mulVec, mulVec_smul, smul_smul, neg_mul,
    mul_div_cancel₀ _ h'.den_pos.ne', Matrix.mul_assoc, ← mulVec_mulVec,
    mv_inv (lift_det h'), ← mulVec_mulVec]

omit [ReducedAPI] in
theorem affine_of_line {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : U → F}
    (hf : DifferentiableAt ℝ f 0)
    (he : ∀ (r : ℝ) d, f (r • d) = f 0 + r • (f d - f 0)) :
    IsAffine f := by
  intro d
  have e : fderiv ℝ f 0 d = f d - f 0 :=
    fderiv_affine hf fun r => by rw [zero_add, he]
  rw [e, add_sub_cancel]

theorem linB_affine (p) {g} (h : Good g) :
    IsAffine (fun d => form.linB (p, g, d)) := by
  apply affine_of_line
  · have hd : ContDiffAt ℝ ∞ form.linB (p, g, 0) := Form.smoothAt.linB (form_smoothAt h)
    exact (hd.differentiableAt (by decide)).comp (f := fun d => (p, g, d)) 0 <|
      (differentiableAt_const _).prodMk ((differentiableAt_const _).prodMk differentiableAt_id)
  intro r d
  funext i
  refine ext_mulVec fun k => ?_
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, add_mulVec, smul_mulVec, sub_mulVec,
    Form.linB_mulVec, fderiv_rhs_d _ h, map_smul, map_zero, _root_.smul_apply, _root_.zero_apply]
  module

omit [ReducedAPI] in
theorem params_zero : params 0 0 0 0 = 0 := by
  have hs (x : X) : j1 (0 : X → Settings) x = 0 := Prod.ext rfl (funext fun _ => pd_zero)
  have hσ : grad (0 : X → ℝ) = 0 := funext fun x => funext fun _ => pd_zero
  have hx (x : X) : j1 (0 : X → X) x = 0 := Prod.ext rfl (funext fun _ => pd_zero)
  funext x
  rw [params, hs, hσ, hx, zero_mul]; rfl

theorem propagate_lin {p Λ} (hp : p =ᶠ[𝓝 x] params s σ 0 Λ)
    (hs : ContDiffAt ℝ 2 s x) (hσ : ContDiffAt ℝ 3 σ x)
    (hu : ContDiffAt ℝ 3 u x) (h : Good (u x))
    (hc : ∀ᶠ y in 𝓝 x, constraint p u y = 0)
    (hf : ∀ᶠ y in 𝓝 x, form.resid (p y, j2 u y) = 0)
    (hv : ContDiffAt ℝ 3 v x) :
    normC (u x) *ᵥ (cw (p x, j1 u x)).resid (j2 (dConstraint p u 0 v) x) =
      D (p x, j1 u x)
        (j1 (fun y => normE (u y) *ᵥ (form.lin (p y, j2 u y)).resid (j2 v y)) x) := by
  have hz : 0 =ᶠ[𝓝 x] params 0 0 0 0 := by rw [params_zero]
  rw [dPropagate hp hs hσ hu h hc hf hz contDiffAt_const hv]
  refine congrArg _ (j1_congr ?_)
  filter_upwards [hu.continuousAt.tendsto.eventually (isOpen_good.eventually_mem h)] with y hy
  simp only [lin_resid (z := (p y, j2 u y)) hy, Pi.zero_apply, map_zero, add_zero]

end Consequences

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced
