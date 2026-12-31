module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.DifferentialBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F.Second
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RF.Fixed

/-!
# Two symbols for differential operators

The second-symbol WKB action (at zero spatial phase Hessian) is
simply the ordinary differential operator applied to the amplitude.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction

set_option autoImplicit false
noncomputable section

open scoped Extensions.Matrix

open SmoothBranching.CEFE SmoothBranching.Micro SmoothBranching.Ultra SmoothBranching.Stat SmoothBranching.Stat.Rf
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

local notation "ii" => Complex.I

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [Axis E] [Axis G]

public lemma realMatrix_mtx (f : E → G) : RealMatrix (mtx f) :=
  fun i j => congrArg (fun M => M i j) (mtx_real f)

namespace FirstOrder
open SmoothBranching

private lemma second_mult {g : ℝ → V 3 → E → G}
    (hc : ContDiff ℝ ∞ (fun z : V 4 × E => g (z.1 0) (sp z.1) z.2))
    (hp : ∀ t, TPer (g t)) (ht : ∀ t, 2 < |t| → g t = g 3) :
    F.Second 0 (fun t => vmulOp (fun x => mtx (g t x)))
      (fun t z => mtx (g t z.1)) (fun _ _ => 0) := by
  refine F.Second.vmul (RF.macro_of_fixed ?_ ?_ 2 ?_) (.of_forall ?_)
  · exact cd_mtx_of_cd fun _ => cd_uncurry hc contDiff_fst contDiff_snd contDiff_const
  · intro t x k; exact congrArg _ (hp t x k)
  · intro t u h h' _; rw [ht t h, ht u h']
  · exact fun _ _ => realMatrix_mtx _

private lemma gradSym_smul (r : ℝ) (η : V 3) :
    gradSym E (r • η) = r • gradSym E η := by
  unfold gradSym
  rw [show long3 (E := E) (r • η) = fun u => r • long3 η u from
    funext fun u => (lin_long_freq u).map_smul .., mtx_smul, smul_comm]

private lemma gradSym_map (η : V 3) :
    (gradSym E (-η)).map conj = gradSym E η := by
  rw [show -η = (-1 : ℝ) • η by simp, gradSym_smul, neg_one_smul]
  ext i j
  simp [gradSym, realMatrix_mtx _ i j]

private lemma cd_gradSym : ContDiff ℝ ∞ (gradSym E) := by
  unfold gradSym
  apply ContDiff.fun_smul contDiff_const
  apply cd_mtx_of_cd; intro u
  exact contDiff_pi.mpr fun i =>
    (contDiff_pi.mp contDiff_id i).fun_smul contDiff_const

private lemma second_grad (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [Axis E] :
    F.Second 1 (fun _ => gradOp E)
      (fun _ z => gradSym E z.2) (fun _ _ => 0) := by
  refine F.Second.mmul _ _ (RF.homGood_of_fixed ?_ ?_ ?_ 0 ?_) (.mmul ?_) (fun _ _ => rfl)
  · exact fun _ _ => (cd_gradSym.comp (contDiff_snd.comp contDiff_snd)).contDiffAt
  · intro _ _ _ _ _; rfl
  · intro _ _ _ _ _ _; rw [Real.rpow_one, gradSym_smul]
  · intros; rfl
  · intro k; rw [freq_neg, gradSym_map]

private lemma px_grad (i z) : px i (fun z => gradSym E z.2) z = 0 := by
  have h := (cd_gradSym (E := E)).differentiable (by simp) z.2
  rw [px, fderiv_fun_comp z h differentiableAt_snd]
  simp [fderiv_snd]

variable {D : FirstOrder E G}

public lemma Regular.second_raw [QTAPI] (h : D.Regular) :
    F.Second 1 D.raw D.principal D.next := by
  have hK := second_mult h.cd_K h.per_K (fun _ => h.tail_K)
  have hL := second_mult h.cd_L h.per_L (fun _ => h.tail_L)
  refine ((hK.raise.add (hL.comp (second_grad E))).order (zero_add 1)).congr
    (.of_forall rfl) (.of_forall ?_) (.of_forall ?_)
  · intro; funext t z; rw [zero_add, h.principal_eq]
  · intro; funext t z; simp [FirstOrder.next, F.behind, F.cross, px_grad]

public lemma Regular.pξ_principal (h : D.Regular) (t i z) :
    pξ i (D.principal t) z = D.principal t (z.1, Pi.single i 1) := by
  have hl : IsLinearMap ℝ (fun η => D.principal t (z.1,η)) := by
    constructor
    · intro η θ
      simp only [principal, funext (fun u => (h.lin_top_freq t z.1 u).map_add η θ),
        mtx_add, smul_add]
    · intro r η
      simp only [principal, funext (fun u => (h.lin_top_freq t z.1 u).map_smul r η),
        mtx_smul, smul_comm r ii]
  have hd := ((h.cd_principal t).differentiable (by simp)) z
  let L := (hl.mk' _).toContinuousLinearMap
  exact DFunLike.congr_fun
    ((hd.hasFDerivAt.comp (f := fun x => (z.1,x)) z.2 (hasFDerivAt_prodMk_right z.1 z.2)).unique L.hasFDerivAt)
    (Pi.single i 1)

public lemma Regular.act_principal (h : D.Regular) (t) {z : PS 3} {f : PS 3 → E}
    (hf : DifferentiableAt ℝ f z) (c : ℂ) :
    F.act (D.principal t) (D.next t) (fun w => c • enc (f w)) z =
      c • enc (D.eval t (fun x => f (x,z.2)) z.1) := by
  have hpx (i) :
      px i (fun w => c • enc (f w)) z =
      c • enc (parts3 (fun x => f (x,z.2)) z.1 i) := by
    rw [px, parts3, pd]
    change fderiv ℝ ((c • enc : E →L[ℝ] CV E) ∘ f) _ _ = _
    rw [((c • enc : E →L[ℝ] CV E).hasFDerivAt.comp _ hf.hasFDerivAt).fderiv]
    rw [show (fun x => f (x,z.2)) = f ∘ (fun x => (x,z.2)) by rfl,
      (hf.hasFDerivAt.comp (f := fun x => (x,z.2)) z.1 (hasFDerivAt_prodMk_left _ _)).fderiv]
    rfl
  simp only [F.act, hpx, h.pξ_principal, FirstOrder.next, principal,
    Matrix.mulVec_smul, Matrix.smul_mulVec, mtx_enc (h.lin_K ..),
    mtx_enc (h.lin_top ..)]
  have hsum (w : Sp3 E) :
      ∑ i, D.top t z.1 (Pi.single i 1) (w i) = D.L t z.1 w := by
    let L := (h.lin_L t z.1).mk' _
    change ∑ i, L (long3 (Pi.single i 1) (w i)) = L w
    rw [← map_sum]
    congr 1
    funext j; simp [long3, Pi.single_apply]
  rw [← Finset.smul_sum, ← Finset.smul_sum, smul_comm ii⁻¹ c, inv_smul_smul₀ Complex.I_ne_zero,
    ← map_sum, hsum, eval, map_add, smul_add]

public lemma Regular.parity (h : D.Regular) (t x η) :
    D.principal t (x,-η) = (D.principal t (x,η)).map conj := by
  rw [h.principal_eq, h.principal_eq, Matrix.map_mul, mtx_real]
  dsimp
  rw [← gradSym_map (E := E) (-η), neg_neg]

end FirstOrder

end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction
