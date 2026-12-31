module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Sky.Flight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Beat.Core
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Gauge identities

Classical identities between chamber metric Lie variations, optical variations,
and dark solutions near a patch (Hi, Hj).

* `along_qdot`, `euler_qdot`, `dark_qdot` — optical transport,
  homogeneity, and vanishing of sky tests for pure gauges.
* `dark_flat` with `Fiber.repr` — local converse on momenta.
* `wav_basis` — pick a covector basis from any sky patch.
* `detect_src` — detect trace-free tensors with a sky patch.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Beat

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix TensorRing.Gen

open _root_.Filter _root_.Set Topology
open Ultra Generic Distr EAlg
open scoped _root_.Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

open Bichar
open scoped _root_.ContDiff

variable {g : Met} {X : V 4 → V 4} {z : Sky} {k : WithTop ℕ∞}

/-! ## Gauge variations -/

lemma cd_scale : ContDiff ℝ k scale := by unfold scale; fun_prop

lemma scale_pos (x : V 4) : 0 < scale x := Real.exp_pos _

variable {x : V 4}

lemma cd_phys (h : ContDiffAt ℝ k g x) : ContDiffAt ℝ k (phys g) x :=
  cd_scale.contDiffAt.smul (ten.contDiff.comp_contDiffAt _ h)

lemma mat_phys (h : Sliced (g x)) : mat (phys g x) = scale x • g x := by
  simp [phys, scaled, mat_ten_of_isSymm h.isSymm]

lemma det_phys (h : Sliced (g x)) : (mat (phys g x)).det ≠ 0 := by
  rw [mat_phys h, Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ (scale_pos x).ne') h.det_ne

lemma cd_gauge (hg : ContDiffAt ℝ (k+1) g x) (hX : ContDiffAt ℝ (k+1) X x) :
    ContDiffAt ℝ k (gauge g X) x :=
  (cd_scale.contDiffAt.inv (scale_pos x).ne').smul
    (lie_cd (WJ.j1_cd (cd_phys hg) le_rfl) (WJ.j1_cd hX le_rfl))

lemma scaled_gauge (g : Met) (X : V 4 → V 4) :
    scaled (gauge g X) = fun x => lie (WJ.j1 (phys g) x) (WJ.j1 X x) :=
  funext fun x => smul_inv_smul₀ (scale_pos x).ne' _

lemma cd_qdot (hg : ContDiffAt ℝ k g z.1) (hs : Sliced (g z.1)) (hn : z.2 ≠ 0)
    (hX : ContDiffAt ℝ k X z.1) : ContDiffAt ℝ k (qdot g X) z :=
  (Sky.cd_cov hs hn hg).dotProduct (hX.comp z contDiffAt_fst)

lemma diff_qdot (hz : Bichar.Regular g z.1) (hn : z.2 ≠ 0)
    (hX : DifferentiableAt ℝ X z.1) : DifferentiableAt ℝ (qdot g X) z :=
  ((Sky.cd_cov hz.sliced hn hz.cd).differentiableAt (by decide)).dotProduct
    (hX.comp z differentiableAt_fst)

lemma bil_lie (f : V 4 → Ten ℝ) (X : V 4 → V 4) (x v : V 4) :
    bil (mat (lie (WJ.j1 f x) (WJ.j1 X x))) v v =
      bil (mat (fderiv ℝ f x (X x))) v v + 2 * bil (mat (f x)) v (fderiv ℝ X x v) := by
  simp only [bil, dotProduct, Matrix.mulVec, mat_apply, lie_ix, WJ.j1, grad,
    fderiv_apply_eq_sum_pd, Finset.sum_apply, Pi.smul_apply]
  tensor_ring!

lemma mat_fderiv_phys (h : Bichar.Regular g x) (w : V 4) :
    mat (fderiv ℝ (phys g) x w) =
      scale x • fderiv ℝ g x w + fderiv ℝ scale x w • g x := by
  have e : mat ∘ phys g =ᶠ[𝓝 x] scale • g :=
    h.eventually.mono fun _ hu => mat_phys hu.sliced
  have a := e.fderiv_eq (𝕜 := ℝ)
  rw [mat.hasFDerivAt.comp x ((cd_phys h.cd).differentiableAt
    (by decide)).hasFDerivAt |>.fderiv,
    fderiv_smul (cd_scale (k:=1) |>.differentiable one_ne_zero _)
      (h.cd.differentiableAt (by decide))] at a
  exact DFunLike.congr_fun a w

lemma bil_gauge (h : Bichar.Regular g x) (X : V 4 → V 4) {v : V 4} (hv : bil (g x) v v = 0) :
    bil (mat (gauge g X x)) v v =
      bil (fderiv ℝ g x (X x)) v v + 2 * bil (g x) v (fderiv ℝ X x v) := by
  rw [gauge, map_smul, smul_bil, bil_lie, mat_phys h.sliced, mat_fderiv_phys h, add_bil,
      smul_bil, smul_bil, smul_bil, hv]
  field_simp [(scale_pos x).ne']
  ring

lemma src_eq (hs : Sliced (g z.1)) (hn : z.2 ≠ 0) (w : Ten ℝ) :
    z.src g ⬝ᵥ w = hamVar (g z.1) z.2 (mat w) := by
  have hw := z.nullVec_eq hs hn
  rw [Sky.fst_rayGen] at hw
  rw [Sky.src_dot, show z.nullVec g 0 = -aff (g z.1) z.2 from rfl, hw,
    bil_smul_left, bil_smul_right, show z.nullVec g 0 = -aff (g z.1) z.2 from rfl, hamVar]
  field_simp [(aff_neg hs hn).ne]

/-- Gauge solves optical transport. -/
lemma along_qdot (hz : Bichar.Regular g z.1) (hn : z.2 ≠ 0)
    (hX : DifferentiableAt ℝ X z.1) :
    along g (qdot g X) z = -(z.src g ⬝ᵥ gauge g X z.1) := by
  have hz0 := Sky.livesTo_self hz hn
  have hd := hz0.deriv
  rw [Sky.atTime_self] at hd
  have hq : HasDerivAt (fun t => (z.atTime g t).cov g) (pushCov g z.1 z.2) z.t := by
    have hh := hz0.raw.deriv_cov
    change HasDerivAt _ (pushCov g (z.atTime g z.t).1 (z.atTime g z.t).2) _ at hh
    rwa [Sky.atTime_self] at hh
  have hX' : HasFDerivAt X (fderiv ℝ X z.1) (z.atTime g z.t).1 := by
    simpa using hX.hasFDerivAt
  have hqX := hq.dotProduct (hX'.comp_hasDerivAt _ hd.fst)
  simp only [Sky.atTime_self, Function.comp_apply] at hqX
  have hqX' : HasFDerivAt (qdot g X) (fderiv ℝ (qdot g X) z) (z.atTime g z.t) := by
    simpa using (diff_qdot hz hn hX).hasFDerivAt
  refine ((hqX'.comp_hasDerivAt _ hd).unique hqX).trans ?_
  rw [pushCov_dot hz hn, Sky.fst_rayGen, Sky.cov, wav_dot hz.sliced hn, src_eq hz.sliced hn,
    hamVar, hamVar, bil_gauge hz X (tang_null hz.sliced hn)]
  ring

/-! ## Fiberwise derivatives -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : Sky → E} {p : V 3}

lemma cd_vertical (h : ContDiffAt ℝ (k+1) f z) (i : Fin 3) :
    ContDiffAt ℝ k (vertical i f) z :=
  (h.fderiv_right le_rfl).clm_apply contDiffAt_const

lemma fderiv_fiber (h : DifferentiableAt ℝ f (x,p)) (v : V 3) :
    fderiv ℝ (fun q => f (x,q)) p v = fderiv ℝ f (x,p) (0,v) :=
  DFunLike.congr_fun
    (h.hasFDerivAt.comp p ((hasFDerivAt_const x p).prodMk (hasFDerivAt_id _))).fderiv v

lemma vertical_fiber (h : DifferentiableAt ℝ f (x,p)) (i : Fin 3) :
    vertical i f (x,p) = pd i (fun q => f (x,q)) p :=
  (fderiv_fiber h _).symm

lemma vh_fiber (h : ContDiffAt ℝ 2 f (x,p)) (i j : Fin 3) :
    vh i j f (x,p) = pd i (pd j (fun q => f (x,q))) p := by
  rw [vh, vertical_fiber ((cd_vertical (k:=1) h j).differentiableAt one_ne_zero)]
  apply Filter.EventuallyEq.pd_eq
  exact ((continuousAt_const.prodMk continuousAt_id).eventually
    (h.eventually (by decide))).mono fun _ hq => vertical_fiber (hq.differentiableAt (by decide)) j
end

namespace Fiber

def lift (G : Mat 4 4) : V 3 → ℝ := -ham G

variable {G : Mat 4 4} {p : V 3}

lemma cd_lift (h : Sliced G) (hp : p ≠ 0) : ContDiffAt ℝ k (lift G) p :=
  ((cd_ham h hp).comp p (contDiffAt_const.prodMk contDiffAt_id)).neg

lemma diff_lift (h : Sliced G) (hp : p ≠ 0) : DifferentiableAt ℝ (lift G) p :=
  (cd_lift h hp).differentiableAt one_ne_zero

lemma grad_lift (h : Sliced G) (hp : p ≠ 0) : grad (lift G) p = -Bichar.vel G p := by
  funext i
  simp [grad, pd, lift, fderiv_neg, fderiv_ham h hp]

lemma grad_lift_ev (h : Sliced G) (hp : p ≠ 0) : grad (lift G) =ᶠ[𝓝 p] -Bichar.vel G :=
  (eventually_ne_nhds hp).mono fun _ hq => grad_lift h hq

lemma euler_lift (h : Sliced G) (hp : p ≠ 0) : grad (lift G) p ⬝ᵥ p = lift G p := by
  rw [grad_lift h hp, neg_dotProduct, dotProduct_comm, dot_vel h hp]; rfl

lemma wav_repr (G : Mat 4 4) (v : V 4) :
    (fun p => wav G p ⬝ᵥ v) = v 0 • lift G + (fun p => sp v ⬝ᵥ p) := by
  funext p
  rw [dotProduct_comm, wav, dot_tx]; rfl

lemma grad_wav (h : Sliced G) (hp : p ≠ 0) (v : V 4) :
    grad (fun q => wav G q ⬝ᵥ v) p = v 0 • grad (lift G) p + sp v := by
  let L := (dotProductBilin ℝ ℝ (sp v)).toContinuousLinearMap
  rw [wav_repr]
  refine (grad_add ((diff_lift h hp).const_smul (v 0)) L.differentiableAt).trans ?_
  congr 1
  · exact grad_const_smul _ _ _
  funext i
  rw [grad, pd, L.fderiv]
  change sp v ⬝ᵥ _ = _
  simp

lemma euler_wav (h : Sliced G) (hp : p ≠ 0) (v : V 4) :
    fderiv ℝ (fun q => wav G q ⬝ᵥ v) p p = wav G p ⬝ᵥ v := by
  rw [← grad_dot, grad_wav h hp, add_dotProduct, smul_dotProduct, euler_lift h hp]
  exact congrFun (wav_repr G v).symm p

lemma hess_wav (h : Sliced G) (hp : p ≠ 0) (v : V 4) (i j : Fin 3) :
    pd i (pd j (fun q => wav G q ⬝ᵥ v)) p = v 0 * pd i (pd j (lift G)) p := by
  have e : pd j (fun q => wav G q ⬝ᵥ v) =ᶠ[𝓝 p]
      fun q => (v 0 • pd j (lift G)) q + sp v j :=
    (eventually_ne_nhds hp).mono fun _ hq => congrFun (grad_wav h hq v) j
  rw [e.pd_eq, pd_add_const, pd_const_smul, smul_eq_mul]

end Fiber

lemma euler_qdot (hz : Bichar.Regular g z.1) (hn : z.2 ≠ 0)
    (hX : DifferentiableAt ℝ X z.1) : euler (qdot g X) z = qdot g X z := by
  rcases z with ⟨x,p⟩
  rw [euler, ← fderiv_fiber (diff_qdot hz hn hX)]
  exact Fiber.euler_wav hz.sliced hn (X x)

/-- Vertical Hessian q. -/
lemma vh_cov (hz : Bichar.Regular g z.1) (hn : z.2 ≠ 0) (i j : Fin 3) :
    vh i j (fun w => Sky.cov g w 0) z = pd i (pd j (Fiber.lift (g z.1))) z.2 :=
  vh_fiber (contDiffAt_pi.mp (Sky.cd_cov hz.sliced hn hz.cd) 0) i j

lemma dark_qdot (hz : Bichar.Regular g z.1) (hn : z.2 ≠ 0)
    (hX : ContDiffAt ℝ 2 X z.1) : DarkAt g (qdot g X) z := by
  rcases z with ⟨x,p⟩
  have hh (i j : Fin 3) : vh i j (qdot g X) (x,p) =
      X x 0 * pd i (pd j (Fiber.lift (g x))) p :=
    (vh_fiber (cd_qdot hz.cd hz.sliced hn hX) i j).trans (Fiber.hess_wav hz.sliced hn (X x) i j)
  intro i j k l
  simp only [testSky, vh_cov hz hn, hh, smul_eq_mul]
  ring

/-! ## Vanishing of the sky tests

Here is the converse, used on a central patch. On each fiber, Hessians
proportional to the Hessian of the distinguished coordinate `lift`
have to be *constantly* proportional: symmetry of third derivatives and
rank at least two. Then Euler recovers the function from its gradient.
-/

namespace Fiber

variable {G : Mat 4 4} {p : V 3} {f : V 3 → ℝ}

lemma exists_transverse (hp : p ≠ 0) (L : V 3 →ₗ[ℝ] ℝ) :
    ∃ v, L v = 0 ∧ ∀ c : ℝ, v ≠ c • p := by
  by_contra! h
  have ker : LinearMap.ker L ≤ ℝ ∙ p := by
    intro v hv
    obtain ⟨c,hc⟩ := h v hv
    exact Submodule.mem_span_singleton.mpr ⟨c,hc.symm⟩
  have hk := Submodule.finrank_mono ker
  rw [finrank_span_singleton hp] at hk
  have hr := (LinearMap.range L).finrank_le
  rw [Module.finrank_self] at hr
  have ht := L.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at ht
  omega

lemma transverse (h : Sliced G) (hp : p ≠ 0) {v : V 3} (hv : ∀ c : ℝ, v ≠ c • p) :
    fderiv ℝ (grad (lift G)) p v ≠ 0 := by
  rw [(grad_lift_ev h hp).fderiv_eq, fderiv_neg, neg_apply, neg_ne_zero]
  intro hv0
  simpa [hv0] using vert_twist h hp hv

def hess (i j : Fin 3) (f : V 3 → ℝ) : V 3 → ℝ := pd i (pd j f)

lemma hess_eq (hf : ContDiffAt ℝ 3 f p) (i j : Fin 3) :
    hess i j f p = pd i (grad f) p j :=
  pd_apply ((hf.grad (k:=2) le_rfl).differentiableAt (by decide)) j

lemma hess_diff (hf : ContDiffAt ℝ 3 f p) (i j : Fin 3) :
    DifferentiableAt ℝ (hess i j f) p :=
  ((hf.pd (m:=2) j le_rfl).pd i le_rfl).differentiableAt one_ne_zero

lemma hess_ne (h : Sliced G) (hp : p ≠ 0) : ∃ i j, hess i j (lift G) p ≠ 0 := by
  by_contra! h0
  obtain ⟨v, -, hv⟩ := exists_transverse hp 0
  have hall (i) : pd i (grad (lift G)) p = 0 :=
    funext fun j => (hess_eq (cd_lift h hp) i j).symm.trans (h0 i j)
  exact transverse h hp hv (by simp [fderiv_apply_eq_sum_pd, hall])

/-- Vanishing of tests in vertical variables. -/
structure Flat (G : Mat 4 4) (f : V 3 → ℝ) (p : V 3) : Prop where
  ne : p ≠ 0
  cd : ContDiffAt ℝ 3 f p
  euler : grad f p ⬝ᵥ p = f p
  test (i j k l : Fin 3) :
    hess i j (lift G) p * hess k l f p = hess k l (lift G) p * hess i j f p

def factor (G : Mat 4 4) (f : V 3 → ℝ) (p : V 3) : ℝ :=
  Classical.epsilon (fun c => ∀ i j, hess i j f p = c * hess i j (lift G) p)

lemma factor_spec (h : Sliced G) (hf : Flat G f p) :
    ∀ i j, hess i j f p = factor G f p * hess i j (lift G) p := by
  refine Classical.epsilon_spec (p := fun c => ∀ i j, hess i j f p = c * hess i j (lift G) p) ?_
  obtain ⟨i,j,hij⟩ := hess_ne h hf.ne
  refine ⟨hess i j f p / hess i j (lift G) p, fun k l => ?_⟩
  rw [div_mul_eq_mul_div, eq_div_iff hij, mul_comm, hf.test, mul_comm]

lemma diff_factor (h : Sliced G) (hf : ∀ᶠ q in 𝓝 p, Flat G f q) :
    DifferentiableAt ℝ (factor G f) p := by
  have hf0 := hf.self_of_nhds
  obtain ⟨i,j,hij⟩ := hess_ne h hf0.ne
  have dq := hess_diff (cd_lift h hf0.ne) i j
  refine ((hess_diff hf0.cd i j).mul (dq.inv hij)).congr_of_eventuallyEq ?_
  filter_upwards [hf, dq.continuousAt.eventually_ne hij] with q hq hn
  rw [Pi.mul_apply, Pi.inv_apply, ← div_eq_mul_inv]
  exact (eq_div_iff hn).mpr (factor_spec h hq i j).symm

lemma d_grad (h : Sliced G) (hf : Flat G f p) :
    fderiv ℝ (grad f) p = factor G f p • fderiv ℝ (grad (lift G)) p := by
  have hi (i) : pd i (grad f) p = factor G f p • pd i (grad (lift G)) p :=
    funext fun j => by simpa [hess_eq hf.cd, hess_eq (cd_lift h hf.ne)] using factor_spec h hf i j
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [smul_apply, fderiv_apply_eq_sum_pd, hi, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

lemma d_factor_zero (h : Sliced G) (hf : ∀ᶠ q in 𝓝 p, Flat G f q) :
    fderiv ℝ (factor G f) p = 0 := by
  have hp := hf.self_of_nhds.ne
  have hq : ContDiffAt ℝ 2 (grad (lift G)) p := (cd_lift (k:=3) h hp).grad le_rfl
  have he : fderiv ℝ (grad f) =ᶠ[𝓝 p] factor G f • fderiv ℝ (grad (lift G)) :=
    hf.mono fun _ => d_grad h
  refine ContinuousLinearMap.ext fun u => ?_
  obtain ⟨v,hv,hvp⟩ := exists_transverse hp (fderiv ℝ (factor G f) p).toLinearMap
  change fderiv ℝ (factor G f) p v = 0 at hv
  have he' := (hf.self_of_nhds.cd.grad (k:=2) le_rfl).isSymmSndFDerivAt (by simp) u v
  rw [he.fderiv_eq, fderiv_smul (diff_factor h hf)
    ((hq.fderiv_right le_rfl).differentiableAt one_ne_zero)] at he'
  simpa [hq.isSymmSndFDerivAt (by simp) u v, hv, transverse h hp hvp] using he'

lemma repr (h : Sliced G) {U : Set (V 3)} (ho : IsOpen U) (hc : IsConnected U)
    (hf : ∀ q ∈ U, Flat G f q) :
    ∃ w : V 4, ∀ q ∈ U, f q = wav G q ⬝ᵥ w := by
  obtain ⟨p,hp⟩ := hc.nonempty
  let c := factor G f p
  have hev {q} (hq : q ∈ U) : ∀ᶠ t in 𝓝 q, Flat G f t :=
    (ho.eventually_mem hq).mono hf
  have he {q} (hq : q ∈ U) : factor G f q = c :=
    ho.is_const_of_fderiv_eq_zero hc.isPreconnected
      (fun _ hq => (diff_factor h (hev hq)).differentiableWithinAt)
      (fun _ hq => d_factor_zero h (hev hq)) hq hp
  let b := grad f - c • grad (lift G)
  have hb {q} (hq : q ∈ U) : HasFDerivAt b (0 : _ →L[ℝ] _) q := by
    have df := ((hf q hq).cd.grad (k:=2) le_rfl).differentiableAt (by decide)
    have dq := ((cd_lift (k:=3) h (hf q hq).ne).grad (k:=2) le_rfl).differentiableAt (by decide)
    simpa only [d_grad h (hf q hq), he hq, sub_self] using!
      df.hasFDerivAt.sub (dq.hasFDerivAt.const_smul c)
  refine ⟨tx c (b p), fun q hq => ?_⟩
  have ep : b p = b q :=
    ho.is_const_of_fderiv_eq_zero hc.isPreconnected
      (fun _ hx => (hb hx).differentiableAt.differentiableWithinAt)
      (fun _ hx => (hb hx).fderiv) hp hq
  rw [ep, dot_tx, sp_wav, dotProduct_comm q]
  change _ = lift G q * c + (grad f q - c • grad (lift G) q) ⬝ᵥ q
  rw [sub_dotProduct, smul_dotProduct, euler_lift h (hf q hq).ne, (hf q hq).euler, smul_eq_mul]
  ring

end Fiber

lemma dark_flat (hz : Bichar.Regular g z.1) (hn : z.2 ≠ 0) {f : Sky → ℝ}
    (hf : ContDiffAt ℝ 3 f z) (he : euler f z = f z) (hd : DarkAt g f z) :
    Fiber.Flat (g z.1) (fun q => f (z.1,q)) z.2 := by
  rcases z with ⟨x,p⟩
  refine ⟨hn, hf.comp p (contDiffAt_const.prodMk contDiffAt_id), ?_, fun i j k l => ?_⟩
  · rw [grad_dot, fderiv_fiber (hf.differentiableAt (by decide))]
    exact he
  · have hf2 : ContDiffAt ℝ 2 f (x,p) := hf.of_le (by decide)
    simpa only [testSky, vh_cov hz hn, vh_fiber hf2, sub_eq_zero, smul_eq_mul] using! hd i j k l

/-! ## Determining vectors and quadratic forms

Null covectors on any sky patch form a determining set. We choose
finitely many, for use also with distribution coefficients.

For quadratic forms the conclusion is modulo trace. A quadratic form
vanishing on such a patch must take each null covector to a multiple
of the corresponding ray direction (differentiate!). By symmetry the
multiples are fixed at least locally.
-/

lemma selecting {α ι : Type} [DecidableEq ι] [Fintype ι] (f : α → ι → ℝ)
    (hf : ∀ v, (∀ i, f i ⬝ᵥ v = 0) → v = 0) :
    ∃ i : ι → α, (Matrix.of (f ∘ i)).det ≠ 0 := by
  have hspan : Submodule.span ℝ (range f) = ⊤ := by
    rw [← Submodule.dualAnnihilator_eq_bot_iff, eq_bot_iff]
    intro L hL
    obtain ⟨v,rfl⟩ := (dotProductEquiv ℝ ι).surjective L
    rw [Submodule.mem_dualAnnihilator] at hL
    have hv : v = 0 :=
      hf _ fun i => (dotProduct_comm _ _).trans
        (hL (f i) (Submodule.subset_span (mem_range_self i)))
    simp [hv]
  obtain ⟨κ,a,-,hκ,hli⟩ := exists_linearIndependent' ℝ f
  let e := (Pi.basisFun ℝ ι).indexEquiv (Module.Basis.mk hli (hκ.trans hspan).ge)
  refine ⟨a ∘ e, ?_⟩
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_rows_iff_isUnit]
  exact hli.comp e e.injective

variable {G : Mat 4 4} {p : V 3}

lemma wav_detect (h : Sliced G) (hp : p ≠ 0) {v : V 4}
    (hv : ∀ᶠ q in 𝓝 p, wav G q ⬝ᵥ v = 0) : v = 0 := by
  have e : (fun q => wav G q ⬝ᵥ v) =ᶠ[𝓝 p] 0 := hv
  obtain ⟨i,j,hij⟩ := Fiber.hess_ne h hp
  have z : pd j (0 : V 3 → ℝ) = 0 := funext fun _ => pd_zero
  have van := Fiber.hess_wav h hp v i j
  rw [(e.pd j).pd_eq, z, pd_zero] at van
  have v0 := (mul_eq_zero.mp van.symm).resolve_right hij
  have gr := Fiber.grad_wav h hp v
  have vs : sp v = 0 := by
    rw [v0, zero_smul, zero_add] at gr
    rw [← gr]
    exact funext fun _ => e.pd_eq.trans pd_zero
  rw [← tx_sp v, v0, vs, tx_zero_zero]

lemma wav_basis (h : Sliced G) {U : Set (V 3)} (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ p : Fin 4 → V 3, (∀ i, p i ∈ U) ∧ (Matrix.of (fun i => wav G (p i))).det ≠ 0 := by
  obtain ⟨q,hq,hne⟩ : ∃ q ∈ U, q ≠ 0 := by
    obtain ⟨q,hq⟩ := hne
    by_cases e : q = 0
    · subst q
      exact ((ho.eventually_mem hq).filter_mono nhdsWithin_le_nhds |>.and
        (show ∀ᶠ x in 𝓝[≠] (0:V 3), x ≠ 0 from self_mem_nhdsWithin)).exists
    exact ⟨_,hq,e⟩
  obtain ⟨p,hp⟩ := selecting (fun t : U => wav G t)
    (fun _ hv => wav_detect h hne ((ho.eventually_mem hq).mono fun t ht => hv ⟨t,ht⟩))
  exact ⟨fun i => p i, fun i => (p i).property, hp⟩

private lemma diff_defect {A : Mat 4 4} (h : Sliced G) (hp : p ≠ 0) (hs : A.IsSymm)
    (he : ∀ᶠ q in 𝓝 p, bil A (wav G q) (wav G q) = 0) (u : V 3) :
    fderiv ℝ (fun q => wav G q ⬝ᵥ (A *ᵥ wav G p)) p u = 0 := by
  obtain ⟨c,rfl,hc⟩ := exists_curve p u
  have hd : DifferentiableAt ℝ (wav G) (c 0) :=
    ((cd_wav h hp).comp _ (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt one_ne_zero
  have dv := hd.hasFDerivAt.comp_hasDerivAt 0 hc
  have hzero := ((hasDerivAt_const _ A).bil dv dv).unique
    ((hasDerivAt_const _ 0).congr_of_eventuallyEq (hc.continuousAt.eventually he))
  rw [zero_bil, zero_add, bil_comm hs ((wav G ∘ c) 0)] at hzero
  refine (((hd.dotProduct (differentiableAt_const (A *ᵥ wav G (c 0)))).hasFDerivAt.comp_hasDerivAt
    0 hc).unique (dv.dotProduct (hasDerivAt_const _ _))).trans ?_
  rw [dotProduct_zero, add_zero]
  change bil A _ ((wav G ∘ c) 0) = 0
  linarith

private lemma mulVec_wav {A : Mat 4 4} (h : Sliced G) (hp : p ≠ 0) (hs : A.IsSymm)
    (he : ∀ᶠ q in 𝓝 p, bil A (wav G q) (wav G q) = 0) :
    ∃ c : ℝ, A *ᵥ wav G p = c • (G⁻¹ *ᵥ wav G p) := by
  let v := A *ᵥ wav G p
  have hz : grad (fun q => wav G q ⬝ᵥ v) p = 0 :=
    funext fun _ => diff_defect h hp hs he _
  rw [Fiber.grad_wav h hp, Fiber.grad_lift h hp, smul_neg, neg_add_eq_zero] at hz
  refine ⟨v 0 / aff G p, ?_⟩
  rw [raise_wav h hp, smul_smul, div_mul_cancel₀ _ (aff_neg h hp).ne, tang, ← tx_smul,
    mul_one, hz, tx_sp]

lemma wav_detect_bil {A : Mat 4 4} (h : Sliced G) (hp : p ≠ 0) (hs : A.IsSymm)
    (he : ∀ᶠ q in 𝓝 p, bil A (wav G q) (wav G q) = 0) :
    ∃ c : ℝ, A = c • G⁻¹ := by
  let v := G⁻¹ *ᵥ wav G p
  have hfreq : ∃ᶠ q in 𝓝 p, wav G q ⬝ᵥ v ≠ 0 := by
    by_contra! hno
    have hz : v = 0 := wav_detect h hp hno
    exact (wav_spec h hp).neg.ne (congrFun hz 0)
  obtain ⟨q,hq,heq,hqn⟩ :=
    (hfreq.and_eventually (he.eventually_nhds.and (eventually_ne_nhds hp))).exists
  obtain ⟨c,hc⟩ := mulVec_wav h hp hs he
  have hd : ∀ᶠ t in 𝓝 q, wav G t ⬝ᵥ v ≠ 0 :=
    (((cd_wav (n:=0) h hqn).comp q (contDiffAt_const.prodMk contDiffAt_id)).dotProduct
      contDiffAt_const).continuousAt.eventually_ne hq
  have row : ∀ᶠ t in 𝓝 q, (A - c • G⁻¹) *ᵥ wav G t = 0 := by
    filter_upwards [hd, heq.eventually_nhds, eventually_ne_nhds hqn] with t ht het htn
    obtain ⟨d,hd⟩ := mulVec_wav h htn hs het
    have comm := bil_comm hs (wav G t) (wav G p)
    rw [bil, bil, hc, hd, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at comm
    have e : c = d := mul_right_cancel₀ ht
      (comm.trans (congrArg (d * ·) (bil_comm h.isSymm.inv _ _)))
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, hd, e, sub_self]
  refine ⟨c, sub_eq_zero.mp (Matrix.ext fun i j => ?_)⟩
  have hx : (A - c • G⁻¹) i = 0 :=
    wav_detect h hqn (row.mono fun _ ht => (dotProduct_comm ..).trans (congrFun ht i))
  exact congrFun hx j

lemma detect_src (h : Sliced (g x)) (hp : p ≠ 0) {w : Ten ℝ}
    (he : ∀ᶠ q in 𝓝 p, Sky.src g (x,q) ⬝ᵥ w = 0)
    (ht : tr (ten (g x)) w = 0) : w = 0 := by
  let A := (g x)⁻¹ * mat w * (g x)⁻¹
  have hs : A.IsSymm := by
    rw [Matrix.IsSymm]; unfold A
    rw [Matrix.transpose_mul, Matrix.transpose_mul, h.isSymm.inv.eq,
        (isSymm_mat w).eq, Matrix.mul_assoc]
  have van : ∀ᶠ q in 𝓝 p, bil A (wav (g x) q) (wav (g x) q) = 0 := by
    filter_upwards [he, eventually_ne_nhds hp] with q hq hn
    rw [Sky.src_dot, mul_eq_zero] at hq
    have van := hq.resolve_left (inv_ne_zero (mul_ne_zero two_ne_zero
      (Sky.nullVec_pos (z:=(x,q)) h hn).ne'))
    rw [Sky.nullVec, bil_neg_left, bil_neg_right, neg_neg, bil, mv_dot, h.isSymm.inv.eq] at van
    rw [bil]
    unfold A
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact van
  obtain ⟨c,hc⟩ := wav_detect_bil h hp hs van
  have eq : mat w = c • g x := by
    calc
      _ = g x * (A * g x) := by
        dsimp [A]
        rw [Matrix.mul_assoc _ (g x)⁻¹, inv_mul_mat h.det_ne, Matrix.mul_one,
            ← Matrix.mul_assoc, mul_inv_mat h.det_ne, Matrix.one_mul]
      _ = _ := by rw [hc, Matrix.smul_mul, inv_mul_mat h.det_ne, Matrix.mul_smul, Matrix.mul_one]
  rw [tr_trace, mat_ten_of_isSymm h.isSymm, eq, Matrix.mul_smul, inv_mul_mat h.det_ne,
      Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, mul_eq_zero] at ht
  rw [← ten_mat w, eq, ht.resolve_right (by norm_num), zero_smul, map_zero]

lemma src_metric (h : Sliced (g z.1)) (hn : z.2 ≠ 0) :
    z.src g ⬝ᵥ ten (g z.1) = 0 := by
  rw [src_eq h hn, hamVar, mat_ten_of_isSymm h.isSymm, tang_null h hn, mul_zero]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Beat
