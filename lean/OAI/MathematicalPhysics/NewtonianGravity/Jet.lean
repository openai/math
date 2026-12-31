module

public import OAI.MathematicalPhysics.NewtonianGravity.Polynomial
public import OAI.MathematicalPhysics.NewtonianGravity.Convergence
import OAI.MathematicalPhysics.NewtonianGravity.Bound
import OAI.MathematicalPhysics.NewtonianGravity.Taylor
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Jets

The normed space `Jet k E F` of k-jets, represented as polynomial maps of
degree at most k; `jet k f x` the Taylor polynomial, a function of the increment.

* The norm is the maximum over derivative orders through k. Evaluation,
  differentiation, truncation are continuous linear maps.
* Jet composition `Jet.comp` and chain rule `jet_comp`.
* Taking jets loses k orders (`contDiffAt_jet`), commutes with directional
  differentiation (`fderiv_jet`) and respects convergence (`CConv.jet`).
* Finite dimensions: homogeneous polynomials are spanned by powers of
  linear forms (polarization); the linear forms can even be constrained
  to a dense set. As a consequence we can take polynomial antiderivatives
  in a direction.
-/

public section
noncomputable section

open Set Filter Metric
open scoped ContDiff Topology

namespace OAI.MathematicalPhysics.NewtonianGravity

open scoped FastNormed

variable {E F G ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {k j : ℕ} {f f' : E → F} {x : E}

/-- k-jet at a point (function of the increment). -/
@[expose] def jet (k : ℕ) (f : E → F) (x : E) : Jet k E F :=
  ⟨taylor k f x, taylor_isPoly k f x⟩

namespace Jet

@[ext] theorem ext {p q : Jet k E F} (h : ∀ x, p x = q x) : p = q :=
  DFunLike.ext _ _ h

/-! ### Normed space -/

@[expose] section

instance : Zero (Jet k E F) := ⟨⟨_, .zero⟩⟩
instance : Add (Jet k E F) := ⟨fun p q => ⟨_, p.poly.add q.poly⟩⟩
instance : Neg (Jet k E F) := ⟨fun p => ⟨_, p.poly.neg⟩⟩
instance : Sub (Jet k E F) := ⟨fun p q => ⟨_, p.poly.sub q.poly⟩⟩
instance : SMul ℝ (Jet k E F) := ⟨fun c p => ⟨_, p.poly.const_smul c⟩⟩
instance : SMul ℕ (Jet k E F) :=
  ⟨fun n p => ⟨fun x => n • p x, by simpa only [Nat.cast_smul_eq_nsmul] using p.poly.const_smul n⟩⟩
instance : SMul ℤ (Jet k E F) :=
  ⟨fun n p => ⟨fun x => n • p x, by simpa only [Int.cast_smul_eq_zsmul] using p.poly.const_smul n⟩⟩

instance : AddCommGroup (Jet k E F) :=
  fast_instance% Function.Injective.addCommGroup (fun p => (p : E → F)) DFunLike.coe_injective
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

@[simp] theorem zero_apply (x : E) : (0 : Jet k E F) x = 0 := rfl
@[simp] theorem add_apply (p q : Jet k E F) (x : E) : (p + q) x = p x + q x := rfl
@[simp] theorem neg_apply (p : Jet k E F) (x : E) : (-p) x = -p x := rfl
@[simp] theorem sub_apply (p q : Jet k E F) (x : E) : (p - q) x = p x - q x := rfl
@[simp] theorem smul_apply (c : ℝ) (p : Jet k E F) (x : E) : (c • p) x = c • p x := rfl

instance : Module ℝ (Jet k E F) where
  one_smul _ := ext fun _ => one_smul _ _
  mul_smul _ _ _ := ext fun _ => mul_smul _ _ _
  smul_zero _ := ext fun _ => smul_zero _
  smul_add _ _ _ := ext fun _ => smul_add ..
  add_smul _ _ _ := ext fun _ => add_smul ..
  zero_smul _ := ext fun _ => zero_smul ..

end

theorem ext_iterated {p q : Jet k E F}
    (h : ∀ j ≤ k, iteratedFDeriv ℝ j p x = iteratedFDeriv ℝ j q x) : p = q :=
  DFunLike.coe_injective (p.poly.ext q.poly h)

theorem smooth (p : Jet k E F) {m : ℕ∞ω} : ContDiffAt ℝ m p x :=
  p.poly.contDiff.contDiffAt

theorem bound (p : Jet k E F) (j : ℕ) : CBound j p 0 (jNorm k p 0) :=
  p.poly.cBound_any (cBound_jNorm p.smooth) j

private theorem neg_le (p : Jet k E F) : jNorm k (-p : Jet k E F) 0 ≤ jNorm k p 0 :=
  (p.bound k).neg.jNorm_le

/-- Norm given by the maximum of derivatives at zero. -/
def jetNorm : AddGroupNorm (Jet k E F) where
  toFun p := jNorm k p 0
  map_zero' := le_antisymm CBound.zero.jNorm_le jNorm_nonneg
  neg' p := le_antisymm p.neg_le (by simpa only [neg_neg] using (-p).neg_le)
  add_le' p q := ((p.bound k).add (q.bound k)).jNorm_le
  eq_zero_of_map_eq_zero' p hp := by
    apply ext_iterated (x := 0)
    intro j hj
    change _ = iteratedFDeriv ℝ j (fun _ : E => (0 : F)) 0
    rw [iteratedFDeriv_fun_zero, Pi.zero_apply]
    exact norm_le_zero_iff.mp (((p.bound k).bound j hj).trans_eq hp)

instance : NormedAddCommGroup (Jet k E F) :=
  { jetNorm.toNormedAddCommGroup with toAddCommGroup := instAddCommGroup }

theorem smul_le (c : ℝ) (p : Jet k E F) : ‖c • p‖ ≤ ‖c‖ * ‖p‖ :=
  ((p.bound k).const_smul c).jNorm_le

instance : NormedSpace ℝ (Jet k E F) where
  norm_smul_le := smul_le

theorem norm_eq (p : Jet k E F) : ‖p‖ = jNorm k p 0 := by rfl

theorem iteratedFDeriv_le (p : Jet k E F) (j : ℕ) :
    ‖iteratedFDeriv ℝ j p 0‖ ≤ ‖p‖ :=
  (p.bound j).bound j le_rfl

theorem eval_le (p : Jet k E F) (x : E) :
    ‖p x‖ ≤ (k+1) * max 1 ‖x‖ ^ k * ‖p‖ := by
  let r := max 1 ‖x‖
  have hr : 1 ≤ r := le_max_left ..
  have hr' : 0 ≤ r := zero_le_one.trans hr
  have hs : CScaled k r p 0 (‖p‖ * r ^ k) := by
    refine ⟨p.smooth, fun j hj => ?_⟩
    rw [abs_of_nonneg hr']
    exact mul_le_mul (p.iteratedFDeriv_le j) (pow_le_pow_right₀ hr hj)
      (pow_nonneg hr' _) (norm_nonneg _)
  rw [mul_assoc, mul_comm (_^k)]
  exact (p.poly.cScaled_shift hs (by rw [sub_zero]; exact le_max_right ..) k).norm_le

@[expose] def evalL (x : E) : Jet k E F →L[ℝ] F :=
  LinearMap.mkContinuous
    { toFun := fun p => p x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } _
    (fun p => p.eval_le x)

theorem evalL_apply (x : E) (p : Jet k E F) : evalL x p = p x := rfl

theorem sum_apply (S : Finset ι) (p : ι → Jet k E F) (x : E) :
    (∑ i ∈ S, p i) x = ∑ i ∈ S, p i x :=
  map_sum (evalL x) p S

/-! ## Operations on jets -/

@[expose] section

/-- Truncate or include. -/
def trunc (j : ℕ) (p : Jet k E F) : Jet j E F := jet j p 0

/-- Derivative; leaves index unchanged. -/
protected def fderiv (p : Jet k E F) : Jet k E (E →L[ℝ] F) :=
  ⟨fderiv ℝ p, p.poly.fderiv.mono (Nat.sub_le ..)⟩

def clm (A : F →L[ℝ] G) (p : Jet k E F) : Jet k E G :=
  ⟨_, p.poly.clm A⟩

/-- Jet chain rule composition (centered; drops the inner constant). -/
def comp (q : Jet k F G) (p : Jet k E F) : Jet k E G :=
  jet k (fun x => q (p x - p 0)) 0

end

theorem trunc_apply (p : Jet k E F) (j : ℕ) (x : E) :
    p.trunc j x = taylor j p 0 x := rfl

theorem fderiv_apply (p : Jet k E F) (x : E) : p.fderiv x = fderiv ℝ p x := rfl

@[simp] theorem clm_apply (A : F →L[ℝ] G) (p : Jet k E F) (x : E) :
    p.clm A x = A (p x) := rfl

end Jet

/-! ## Taking jets -/

theorem jet_apply (k : ℕ) (f : E → F) (x v : E) :
    jet k f x v = taylor k f x v := rfl

@[simp] theorem jet_at_zero (k : ℕ) (f : E → F) (x : E) : jet k f x 0 = f x :=
  taylor_at_zero ..

theorem jet_congr (k : ℕ) (h : f =ᶠ[𝓝 x] f') : jet k f x = jet k f' x :=
  DFunLike.coe_injective (taylor_congr k h)

theorem Jet.jet_zero (p : Jet k E F) : jet k p 0 = p :=
  DFunLike.coe_injective p.poly.taylor_at_zero

theorem jet_translate (k : ℕ) (f : E → F) (a x : E) :
    jet k (fun y => f (a + y)) x = jet k f (a + x) :=
  DFunLike.coe_injective (taylor_translate ..)

theorem jet_add (hf : ContDiffAt ℝ k f x) (hf' : ContDiffAt ℝ k f' x) :
    jet k (fun y => f y + f' y) x = jet k f x + jet k f' x :=
  Jet.ext (taylor_add hf hf')

theorem jet_sub (hf : ContDiffAt ℝ k f x) (hf' : ContDiffAt ℝ k f' x) :
    jet k (fun y => f y - f' y) x = jet k f x - jet k f' x := by
  rw [eq_sub_iff_add_eq, ← jet_add (hf.sub hf') hf']
  simp only [sub_add_cancel]

theorem jet_clm (A : F →L[ℝ] G) (hf : ContDiffAt ℝ k f x) :
    jet k (fun y => A (f y)) x = (jet k f x).clm A :=
  Jet.ext (taylor_clm A hf)

theorem jet_const_smul (c : ℝ) (hf : ContDiffAt ℝ k f x) :
    jet k (fun y => c • f y) x = c • jet k f x :=
  jet_clm (c • ContinuousLinearMap.id ℝ F) hf

theorem jet_eq_iff (hf : ContDiffAt ℝ k f x) (p : Jet k E F) :
    jet k f x = p ↔
    (fun v => f (x + v) - p v) =o[𝓝 0] (fun v => ‖v‖ ^ k) :=
  DFunLike.coe_injective.eq_iff.symm.trans (taylor_eq_iff hf p.poly)

theorem iterated_jet (hf : ContDiffAt ℝ k f x) (hj : j ≤ k) :
    iteratedFDeriv ℝ j (jet k f x) 0 = iteratedFDeriv ℝ j f x :=
  iteratedFDeriv_taylor hf hj

theorem norm_jet (hf : ContDiffAt ℝ k f x) : ‖jet k f x‖ = jNorm k f x := by
  rw [Jet.norm_eq, jNorm, jNorm]
  exact Finset.sup'_congr _ rfl fun j hj =>
    congrArg norm (iterated_jet hf (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))

theorem jet_eq_iff_iteratedFDeriv {x' : E} (hf : ContDiffAt ℝ k f x)
    (hf' : ContDiffAt ℝ k f' x') :
    jet k f x = jet k f' x' ↔
      ∀ j ≤ k, iteratedFDeriv ℝ j f x = iteratedFDeriv ℝ j f' x' := by
  constructor
  · intro h j hj
    rw [← iterated_jet hf hj, ← iterated_jet hf' hj, h]
  · intro h
    exact Jet.ext_iterated (x := 0) fun j hj => by rw [iterated_jet hf hj, iterated_jet hf' hj, h j hj]

theorem jet_trunc (hf : ContDiffAt ℝ k f x) (hj : j ≤ k) :
    (jet k f x).trunc j = jet j f x :=
  (jet_eq_iff_iteratedFDeriv (jet k f x).smooth (hf.of_le (Nat.cast_le.mpr hj))).mpr
    (fun _ hi => iterated_jet hf (hi.trans hj))

theorem jet_fderiv (hf : ContDiffAt ℝ k f x) (hj : j + 1 ≤ k) :
    (jet k f x).fderiv.trunc j = jet j (fderiv ℝ f) x := by
  cases k with
  | zero => exact (Nat.not_succ_le_zero _ hj).elim
  | succ k =>
    change jet j (fderiv ℝ (taylor (k+1) f x)) 0 = _
    rw [fderiv_taylor hf]
    exact jet_trunc (hf.fderiv_right (Nat.cast_succ k).ge) (Nat.le_of_succ_le_succ hj)

/-! ### Composition

Compare two compositions at the level of iterated derivatives, using
Faà di Bruno. Then specialize to Taylor polynomial representatives.
-/

private theorem taylorComp_congr {p p' : FormalMultilinearSeries ℝ E F}
    {q q' : FormalMultilinearSeries ℝ F G}
    (hp : ∀ i ≤ k, p i = p' i) (hq : ∀ i ≤ k, q i = q' i) (hj : j ≤ k) :
    q.taylorComp p j = q'.taylorComp p' j := by
  apply Finset.sum_congr rfl
  intro c _
  unfold FormalMultilinearSeries.compAlongOrderedFinpartition
  rw [hq _ (c.length_le.trans hj),
    funext fun i => hp _ ((c.partSize_le i).trans hj)]

theorem jet_comp_eq {g g' : F → G} {x' : E}
    (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g (f x))
    (hf' : ContDiffAt ℝ k f' x') (hg' : ContDiffAt ℝ k g' (f' x'))
    (hi : jet k f x = jet k f' x') (ho : jet k g (f x) = jet k g' (f' x')) :
    jet k (g ∘ f) x = jet k (g' ∘ f') x' := by
  refine (jet_eq_iff_iteratedFDeriv (hg.comp x hf) (hg'.comp x' hf')).mpr fun j hj => ?_
  rw [iteratedFDeriv_comp hg hf (Nat.cast_le.mpr hj),
    iteratedFDeriv_comp hg' hf' (Nat.cast_le.mpr hj)]
  exact taylorComp_congr ((jet_eq_iff_iteratedFDeriv hf hf').mp hi)
    ((jet_eq_iff_iteratedFDeriv hg hg').mp ho) hj

private theorem recenter (p : Jet k E F) (x : E) : jet k (fun y => p (y - x)) x = p := by
  rw [show (fun y => p (y - x)) = fun y => p (-x + y) from
    funext fun y => by rw [add_comm, ← sub_eq_add_neg]]
  rw [jet_translate, neg_add_cancel, p.jet_zero]

theorem jet_comp {g : F → G} (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g (f x)) :
    jet k (fun y => g (f y)) x = (jet k g (f x)).comp (jet k f x) :=
  let p := jet k f x
  let q := jet k g (f x)
  jet_comp_eq (g' := fun y => q (y - p 0)) hf hg p.smooth
    (q.smooth.comp _ (contDiffAt_id.sub contDiffAt_const))
    p.jet_zero.symm (recenter q _).symm

/-! ## Continuous linear maps -/

namespace Jet

theorem trunc_self (p : Jet k E F) : p.trunc k = p := p.jet_zero

theorem trunc_of_le (p : Jet k E F) (hj : k ≤ j) (x : E) : p.trunc j x = p x :=
  congrFun (p.poly.mono hj).taylor_at_zero x

theorem norm_trunc_le (p : Jet k E F) (j : ℕ) : ‖p.trunc j‖ ≤ ‖p‖ :=
  (p.bound j).taylor_le.jNorm_le

@[expose] def truncL (j : ℕ) : Jet k E F →L[ℝ] Jet j E F :=
  LinearMap.mkContinuous
    { toFun := trunc j
      map_add' := fun p q => jet_add p.smooth q.smooth
      map_smul' := fun c p => jet_const_smul c p.smooth } 1
    (fun p => (p.norm_trunc_le j).trans_eq (one_mul _).symm)

theorem truncL_apply (j : ℕ) (p : Jet k E F) : truncL j p = p.trunc j := rfl

theorem norm_clm_le (A : F →L[ℝ] G) (p : Jet k E F) : ‖p.clm A‖ ≤ ‖A‖ * ‖p‖ :=
  ((p.bound k).clm A).jNorm_le

@[expose] def clmL (A : F →L[ℝ] G) : Jet k E F →L[ℝ] Jet k E G :=
  LinearMap.mkContinuous
    { toFun := clm A
      map_add' := fun _ _ => ext fun _ => map_add A _ _
      map_smul' := fun _ _ => ext fun _ => map_smul A _ _ }
    ‖A‖ (norm_clm_le A)

theorem clmL_apply (A : F →L[ℝ] G) (p : Jet k E F) : clmL A p = p.clm A := rfl

theorem norm_fderiv_le (p : Jet k E F) : ‖p.fderiv‖ ≤ ‖p‖ :=
  (p.bound _).fderiv.jNorm_le

theorem diff (p : Jet k E F) : DifferentiableAt ℝ p x :=
  p.smooth.differentiableAt one_ne_zero

@[expose] def fderivL : Jet k E F →L[ℝ] Jet k E (E →L[ℝ] F) :=
  LinearMap.mkContinuous
    { toFun := Jet.fderiv
      map_add' := fun p q => ext fun _ => fderiv_add p.diff q.diff
      map_smul' := fun c p => ext fun _ => fderiv_const_smul p.diff c } 1
    (fun p => p.norm_fderiv_le.trans_eq (one_mul _).symm)

theorem fderivL_apply (p : Jet k E F) : fderivL p = p.fderiv := rfl

def iteratedFDerivL (j : ℕ) : Jet k E F →L[ℝ] (E [×j]→L[ℝ] F) :=
  LinearMap.mkContinuous
    { toFun := fun p => iteratedFDeriv ℝ j p 0
      map_add' := fun p q => iteratedFDeriv_add_apply p.smooth q.smooth
      map_smul' := fun _ p => iteratedFDeriv_const_smul_apply p.smooth } 1
    (fun p => (p.iteratedFDeriv_le j).trans_eq (one_mul _).symm)

theorem iteratedFDerivL_apply (j : ℕ) (p : Jet k E F) :
    iteratedFDerivL j p = iteratedFDeriv ℝ j p 0 := by rfl

/-! ## Smooth dependence -/

-- To build jets from coefficients we need continuity of the diagonal
-- operation. A unit-ball bound suffices, by interpolation.
private theorem norm_le_of_unit {M : ℝ} (p : Jet k E F)
    (h : ∀ x, ‖x‖ ≤ 1 → ‖p x‖ ≤ M) :
    ‖p‖ ≤ Interpolation.cost (k + 1) * M := by
  have hm := (norm_nonneg _).trans (h 0 ((norm_zero).trans_le zero_le_one))
  rw [norm_eq]
  refine jNorm_le_iff.mpr (fun j hj => ?_)
  rw [← mul_one ‖_‖, ← one_pow j]
  exact Interpolation.deriv_le zero_lt_one (fun _ _ => p.smooth)
    (fun x hx => h x (mem_closedBall_zero_iff.mp hx))
    (fun _ _ => by rw [p.poly.vanishes, norm_zero, zero_mul]; exact hm)
    (Nat.le_succ_of_le hj)

private def diagL (hj : j ≤ k) : (E [×j]→L[ℝ] F) →L[ℝ] Jet k E F :=
  LinearMap.mkContinuous
    { toFun := fun B => ⟨_, (IsPoly.multilinear B (fun _ => IsPoly.id)).mono
        (by simpa using hj)⟩
      map_add' := fun _ _ => ext fun _ => rfl
      map_smul' := fun _ _ => ext fun _ => rfl } _
    (fun B => norm_le_of_unit _ (fun x hx => (B.le_opNorm_mul_prod_of_le
      (b := fun _ => 1) (fun _ => hx)).trans_eq (by rw [Finset.prod_const_one, mul_one])))

private def term (i : Fin (k+1)) : (E [×i.val]→L[ℝ] F) →L[ℝ] Jet k E F :=
  (i.val.factorial : ℝ)⁻¹ • diagL (Nat.le_of_lt_succ i.isLt)

private theorem expansion (k : ℕ) (f : E → F) :
    jet k f = fun x => ∑ i : Fin (k+1), term i (iteratedFDeriv ℝ i f x) := by
  funext x
  apply ext
  intro v
  rw [sum_apply]
  exact (Fin.sum_univ_eq_sum_range (fun j => hom j f x v) (k+1)).symm

end Jet

variable {m : ℕ∞ω}

theorem contDiffAt_jet (hf : ContDiffAt ℝ (m + k) f x) :
    ContDiffAt ℝ m (jet k f) x := by
  rw [Jet.expansion]
  exact ContDiffAt.sum fun i _ => (Jet.term (E := E) (F := F) i).contDiff.contDiffAt.comp x
    (hf.iteratedFDeriv_right (add_le_add_right
      (Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)) _))

protected theorem CConv.jet {l : Filter ι} {g : ι → E → F}
    (h : CConv (m + k) l x g f) :
    CConv m l x (fun i => jet k (g i)) (jet k f) := by
  simp only [Jet.expansion]
  exact CConv.sum fun i _ => (h.iteratedFDeriv i (add_le_add_right
    (Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)) _)).clm (Jet.term (E := E) (F := F) i)

theorem CConv.tendsto_jet {l : Filter ι} {g : ι → E → F}
    (h : CConv k l x g f) :
    Tendsto (fun z => jet k (g z.1) z.2) (l ×ˢ 𝓝 x) (𝓝 (jet k f x)) :=
  (CConv.jet (m := 0) (by rwa [zero_add])).tendsto

/-! ### Differentiation commutes with taking jets -/

/-- Symmetry in class C^k follows from the analytic case by applying it
to the Taylor polynomial, which has the same k-th derivative. -/
theorem iterated_symmetry (hf : ContDiffAt ℝ k f x) (u : Fin k → E)
    (σ : Equiv.Perm (Fin k)) :
    iteratedFDeriv ℝ k f x (u ∘ σ) = iteratedFDeriv ℝ k f x u := by
  rw [← iterated_jet hf le_rfl]
  exact (jet k f x).smooth.iteratedFDeriv_comp_perm u σ

theorem fderiv_iterated_comm (hf : ContDiffAt ℝ ↑(k+1) f x) (v : E) :
    fderiv ℝ (iteratedFDeriv ℝ k f) x v =
      iteratedFDeriv ℝ k (fun y => fderiv ℝ f y v) x := by
  change _ = iteratedFDeriv ℝ k (ContinuousLinearMap.apply ℝ F v ∘ fderiv ℝ f) x
  rw [ContinuousLinearMap.iteratedFDeriv_comp_left _
    (hf.fderiv_right (Nat.cast_succ k).ge) le_rfl]
  refine ContinuousMultilinearMap.ext fun u => ?_
  have hs : iteratedFDeriv ℝ (k+1) f x (Fin.cons v u) =
      iteratedFDeriv ℝ (k+1) f x (Fin.snoc u v) := by
    rw [Fin.snoc_eq_cons_rotate]
    exact (iterated_symmetry hf _ (finRotate _)).symm
  rw [iteratedFDeriv_succ_apply_left, iteratedFDeriv_succ_apply_right, Fin.cons_zero,
    Fin.tail_cons, Fin.snoc_last, Fin.init_snoc] at hs
  exact hs

private theorem fderiv_under (A : F →L[ℝ] G) (hf : DifferentiableAt ℝ f x)
    {g : E → G} (h : A ∘ f =ᶠ[𝓝 x] g) (v : E) :
    A (fderiv ℝ f x v) = fderiv ℝ g x v := by
  rw [← h.fderiv_eq, fderiv_comp x A.differentiableAt hf, A.fderiv]
  rfl

/-- Differentiation in the base point commutes with taking jets, by symmetry
of higher derivatives. Compare each coefficient. -/
theorem fderiv_jet (hf : ContDiffAt ℝ ((k+1 : ℕ) : ℕ∞ω) f x) (v : E) :
    fderiv ℝ (jet k f) x v = jet k (fun y => fderiv ℝ f y v) x := by
  have hd : ContDiffAt ℝ k (fun y => fderiv ℝ f y v) x :=
    (ContinuousLinearMap.apply ℝ F v).contDiff.contDiffAt.comp x
      (hf.fderiv_right (Nat.cast_succ k).ge)
  have h₁ : ContDiffAt ℝ 1 (jet k f) x :=
    contDiffAt_jet (by rwa [add_comm, ← Nat.cast_succ])
  refine Jet.ext_iterated (x := 0) fun j hj => ?_
  rw [iterated_jet hd hj,
    ← fderiv_iterated_comm (hf.of_le (Nat.cast_le.mpr (Nat.succ_le_succ hj))),
    ← Jet.iteratedFDerivL_apply]
  apply fderiv_under _ (h₁.differentiableAt one_ne_zero)
  have hc := hf.of_le (Nat.cast_le.mpr (Nat.le_succ k))
  exact (hc.eventually (by simp)).mono fun y hy => by
    rw [Function.comp_apply, Jet.iteratedFDerivL_apply, iterated_jet hy hj]

/-! ## Finite dimensions -/

section
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

namespace Jet

private theorem finite_multi (j : ℕ) : FiniteDimensional ℝ (E [×j]→L[ℝ] F) := by
  induction j with
  | zero => exact (continuousMultilinearCurryFin0 ℝ E F).toLinearEquiv.symm.finiteDimensional
  | succ j ih =>
    exact (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (j+1) => E) F).toLinearEquiv.symm.finiteDimensional

instance : FiniteDimensional ℝ (Jet k E F) := by
  let : ∀ j, FiniteDimensional ℝ (E [×j]→L[ℝ] F) := finite_multi
  apply FiniteDimensional.of_injective
    (LinearMap.pi fun j : Fin (k + 1) => (iteratedFDerivL (k := k) (E := E) (F := F) j).toLinearMap)
  intro p q h
  refine ext_iterated (x := 0) (fun j hj => ?_)
  rw [← iteratedFDerivL_apply, ← iteratedFDerivL_apply]
  exact congrFun h ⟨j, Nat.lt_succ_of_le hj⟩

private theorem finite_intersection (V : ι → Submodule ℝ E) :
    ∃ n : ℕ, ∃ s : Fin n → ι, ∀ i, ⨅ j, V (s j) ≤ V i := by
  let W {n : ℕ} (s : Fin n → ι) := ⨅ j, V (s j)
  let P := {m | ∃ n : ℕ, ∃ s : Fin n → ι, Module.finrank ℝ (W s) = m}
  obtain ⟨_, ⟨n,s,rfl⟩, hmin⟩ :=
    wellFounded_lt.has_min P ⟨_, 0, Fin.elim0, rfl⟩
  refine ⟨n, s, fun i => ?_⟩
  let t : Fin (n+1) → ι := Fin.cons i s
  have ht (j) : W t ≤ V (t j) := iInf_le _ j
  have he : W t = W s :=
    Submodule.eq_of_le_of_finrank_le (le_iInf (fun j => ht j.succ))
      (le_of_not_gt (hmin _ ⟨_, t, rfl⟩))
  exact he.ge.trans (ht 0)

/-- Finitely many evaluations suffice to identify a jet, on any open ball. -/
theorem exists_samples (k : ℕ) {r : ℝ} (hr : 0 < r) (x : E) :
    ∃ n : ℕ, ∃ s : Fin n → E, (∀ i, s i ∈ ball x r) ∧
      ∃ A : (Fin n → F) →L[ℝ] Jet k E F, ∀ p : Jet k E F, A (fun i => p (s i)) = p := by
  let B (y : ball x r) : Jet k E F →ₗ[ℝ] F := (evalL y.val).toLinearMap
  obtain ⟨n, s, hs⟩ := finite_intersection (fun y => LinearMap.ker (B y))
  have hk : LinearMap.ker (LinearMap.pi fun j => B (s j)) = ⊥ := by
    rw [LinearMap.ker_pi, Submodule.eq_bot_iff]
    intro p hp
    have he : p =ᶠ[𝓝 x] (0 : Jet k E F) :=
      mem_of_superset (ball_mem_nhds x hr) (fun y hy => hs ⟨y,hy⟩ hp)
    exact ext_iterated (x := x) fun j _ => (he.iteratedFDeriv ℝ j).self_of_nhds
  obtain ⟨A, hA⟩ := LinearMap.exists_leftInverse_of_injective _ hk
  exact ⟨n, fun i => (s i).val, fun i => (s i).property, A.toContinuousLinearMap,
    fun p => DFunLike.congr_fun hA p⟩

end Jet

end

/-! ## Polarization

To obtain products of linear forms in the span of powers, we can
differentiate powers: the span is finite-dimensional, hence pointwise
closed. We work directly with an arbitrary pointwise closed subspace
for most of the proof.
-/

private theorem power_hom (k : ℕ) (a : E →L[ℝ] ℝ) (b : F) :
    IsHom k (fun x => a x ^ k • b) := by
  simpa only [one_mul] using ((IsHom.linear a).pow k).smul_const b

private theorem power_deriv (k : ℕ) (a : E →L[ℝ] ℝ) (b : F) (x v : E) :
    fderiv ℝ (fun y => a y ^ (k+1) • b) x v =
      (↑(k+1) : ℝ) • a v • a x ^ k • b := by
  rw [((a.hasFDerivAt.pow _).smul_const b).fderiv,
    ContinuousLinearMap.smulRight_apply, smul_apply, nsmul_eq_mul,
    smul_eq_mul, Nat.add_sub_cancel, mul_assoc, mul_comm _ (a v), smul_smul (a v),
    smul_smul]

local notation "L" => E →L[ℝ] ℝ

private theorem cast_pos (k : ℕ) : (↑(k+1) : ℝ) ≠ 0 :=
  (Nat.cast_pos.mpr (Nat.succ_pos k)).ne'

-- Differentiate in the linear form, in direction c.
private theorem mixed (S : Submodule ℝ (E → F)) (hc : IsClosed (S : Set (E → F)))
    (hp : ∀ (l : L) (b : F), (fun x => l x ^ (k+1) • b) ∈ S)
    (c a : L) (b : F) :
    (fun x => c x • a x ^ k • b) ∈ S := by
  apply (S.smul_mem_iff (cast_pos k)).mp
  let P (l : L) (x) := l x ^ (k+1) • b
  let u (t : ℝ) := t • (P (a + t⁻¹ • c) - P a)
  refine hc.mem_of_tendsto (f := u) (b := atTop) (tendsto_pi_nhds.mpr fun x => ?_)
    (Eventually.of_forall fun _ => S.smul_mem _ (S.sub_mem (hp _ _) (hp _ _)))
  let A := ContinuousLinearMap.apply ℝ ℝ x
  change Tendsto _ _ (𝓝 ((↑(k+1) : ℝ) • A c • A a ^ k • b))
  rw [← power_deriv]
  exact ((power_hom (k+1) A b).smooth.differentiable (by simp) a).hasFDerivAt.lim
    c tendsto_norm_atTop_atTop

variable [FiniteDimensional ℝ E]

private theorem polarization (h : IsHom k f)
    (S : Submodule ℝ (E → F)) (hc : IsClosed (S : Set (E → F)))
    (hp : ∀ (l : L) (b : F), (fun x => l x ^ k • b) ∈ S) :
    f ∈ S := by
  induction k generalizing S f with
  | zero =>
    rw [funext h.degree_zero]
    simpa only [pow_zero, one_smul] using hp 0 (f 0)
  | succ k ih =>
    -- Euler writes (k+1) f as a sum of products of linear forms
    -- by homogeneous polynomials one degree lower.
    let e := Module.finBasis ℝ E
    let c i : L := (e.coord i).toContinuousLinearMap
    have he : (↑(k+1) : ℝ) • f = ∑ i, fun x => c i x • fderiv ℝ f x (e i) := by
      funext x
      rw [Pi.smul_apply, Finset.sum_apply, ← h.euler]
      simp only [← map_smul, ← map_sum]
      exact congrArg (fderiv ℝ f x) (e.sum_repr x).symm
    apply (S.smul_mem_iff (cast_pos k)).mp
    rw [he]
    refine S.sum_mem (fun i _ => ?_)
    -- Apply induction in the subspace {g | cᵢ g ∈ S}.
    let T : (E → F) →ₗ[ℝ] (E → F) :=
      { toFun := fun g x => c i x • g x
        map_add' := fun _ _ => funext fun _ => smul_add ..
        map_smul' := fun _ _ => funext fun _ => smul_comm .. }
    exact ih (h.fderiv.clm (ContinuousLinearMap.apply ℝ F (e i))) (S.comap T)
      (hc.preimage (continuous_pi fun x => continuous_const.smul (continuous_apply x)))
      (mixed S hc hp (c i))

variable [FiniteDimensional ℝ F]

/-- Pure powers span the homogeneous polynomials. Any dense family of
linear forms suffices. -/
theorem IsHom.mem_span_pow_dense {s : Set (E →L[ℝ] ℝ)}
    (h : IsHom k f) (hs : Dense s) :
    f ∈ Submodule.span ℝ {g | ∃ a ∈ s, ∃ b : F, g = fun x => a x ^ k • b} := by
  let S := Submodule.span ℝ {g | ∃ a ∈ s, ∃ b : F, g = fun x => a x ^ k • b}
  let A : Jet k E F →ₗ[ℝ] (E → F) :=
    ⟨⟨DFunLike.coe, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have le : S ≤ LinearMap.range A := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, _, b, rfl⟩
    exact ⟨⟨_, (power_hom k a b).poly⟩, rfl⟩
  have := Submodule.finiteDimensional_of_le le
  have hc := S.closed_of_finiteDimensional
  refine polarization h S hc fun a b => ?_
  have cont : Continuous (fun (l : L) x => l x ^ k • b) :=
    continuous_pi fun x =>
      ((ContinuousLinearMap.apply ℝ ℝ x).continuous.pow k).smul continuous_const
  refine closure_minimal ?_ (hc.preimage cont) (hs a)
  intro l hl
  change _ ∈ S
  exact Submodule.subset_span ⟨l, hl, b, rfl⟩

theorem IsHom.mem_span_scalar_dense {f : E → ℝ} {s : Set (E →L[ℝ] ℝ)}
    (h : IsHom k f) (hs : Dense s) :
    f ∈ Submodule.span ℝ {g | ∃ a ∈ s, g = fun x => a x ^ k} := by
  refine (Submodule.span_le.mpr ?_) (h.mem_span_pow_dense hs)
  rintro _ ⟨a, ha, b, rfl⟩
  rw [show (fun x => a x ^ k • b) = b • fun x => a x ^ k from funext fun _ => mul_comm ..]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, ha, rfl⟩)

theorem IsPoly.mem_span_pow_dense {s : Set (E →L[ℝ] ℝ)}
    (h : IsPoly k f) (hs : Dense s) :
    f ∈ Submodule.span ℝ {g | ∃ j ≤ k, ∃ a ∈ s, ∃ b : F, g = fun x => a x ^ j • b} := by
  refine h.induction (add := fun ha hb => Submodule.add_mem _ ha hb) ?_
  intro p j hp hj
  refine Submodule.span_mono ?_ (hp.mem_span_pow_dense hs)
  exact fun _ h => ⟨j, hj, h⟩

/-! ## Polynomial antiderivatives -/

private theorem dense_dual {v : E} (hv : v ≠ 0) : Dense {a : L | a v ≠ 0} := by
  let S := LinearMap.ker (ContinuousLinearMap.apply ℝ ℝ v).toLinearMap
  change Dense (S : Set (L))ᶜ
  rw [← interior_eq_empty_iff_dense_compl, ← not_nonempty_iff_eq_empty]
  intro h
  apply hv
  refine (Module.forall_dual_apply_eq_zero_iff ℝ _).mp fun a => ?_
  change a.toContinuousLinearMap ∈ S
  rw [S.eq_top_of_nonempty_interior' h]
  trivial

theorem IsHom.antideriv {v : E} (h : IsHom k f) (hv : v ≠ 0) :
    ∃ g : E → F, IsHom (k+1) g ∧ ∀ x, fderiv ℝ g x v = f x := by
  refine Submodule.span_induction (p := fun f _ =>
    ∃ g, IsHom (k+1) g ∧ ∀ x, fderiv ℝ g x v = f x)
    ?_ ?_ ?_ ?_ (h.mem_span_pow_dense (dense_dual hv))
  · -- Integrate each pure power, using that the linear form
    -- doesn't vanish on the direction.
    rintro _ ⟨a, ha, b, rfl⟩
    refine ⟨_, power_hom (k+1) a (((↑(k+1) : ℝ) * a v)⁻¹ • b), fun x => ?_⟩
    rw [power_deriv, smul_smul, smul_comm _ (a x ^ k),
      smul_inv_smul₀ (mul_ne_zero (cast_pos k) ha)]
  · exact ⟨_, .zero, fun _ => by rw [fderiv_fun_const]; rfl⟩
  · rintro _ _ _ _ ⟨p, hp, he⟩ ⟨q, hq, he'⟩
    refine ⟨_, hp.add hq, fun x => ?_⟩
    rw [fderiv_fun_add (hp.contDiff.differentiable one_ne_zero x)
      (hq.contDiff.differentiable one_ne_zero x), add_apply, he, he']
    rfl
  · rintro c _ _ ⟨p, hp, he⟩
    refine ⟨_, hp.const_smul c, fun x => ?_⟩
    rw [fderiv_fun_const_smul (hp.contDiff.differentiable one_ne_zero x),
      smul_apply, he]
    rfl

theorem IsPoly.antideriv {v : E} (h : IsPoly k f) (hv : v ≠ 0) :
    ∃ g : E → F, IsPoly (k+1) g ∧ ∀ x, fderiv ℝ g x v = f x := by
  refine h.induction (P := fun f => ∃ g, IsPoly (k+1) g ∧ ∀ x, fderiv ℝ g x v = f x) ?_ ?_
  · rintro _ _ ⟨p, hp, he⟩ ⟨q, hq, he'⟩
    refine ⟨_, hp.add hq, fun x => ?_⟩
    rw [fderiv_fun_add (hp.contDiff.differentiable one_ne_zero x)
      (hq.contDiff.differentiable one_ne_zero x), add_apply, he, he']
  · intro _ j hf hj
    obtain ⟨g, hg, he⟩ := hf.antideriv hv
    exact ⟨_, hg.poly.mono (Nat.succ_le_succ hj), he⟩

end OAI.MathematicalPhysics.NewtonianGravity
