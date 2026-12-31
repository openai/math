module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPullDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts

/-!
# Pullback algebra (V E1)

Symmetric-tensor pullback packaged as a linear map, useful in the wave
equations. Also pullbacks of covectors, vectors, connections. Prove
compositionality for connections by testing the operation on covectors.

Works directly with packed tensors (in particular for the gauge correction
`B`); compare unpacked geometry in `Geo.Tensor`. Packing in `pullConn` doesn't
lose information in the case of interest: C² change of coordinates, hence
symmetric Hessian.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER

open scoped Accelerate FastAdditive
set_option autoImplicit false

public section
noncomputable section

open Filter Topology

variable {A : Mat 4}

/-- Pullback of symmetric tensors as a linear map. -/
def pullSym (A : Mat 4) : Ten ℝ →ₗ[ℝ] Ten ℝ where
  toFun t := pack (Mat.pull (unpack t) A)
  map_add' _ _ := by rw [unpack_add, Mat.add_pull, pack_add]
  map_smul' c _ := by rw [unpack_smul, Mat.smul_pull, pack_smul]; rfl

lemma pullTen_eq (φ : VecF) (g : TenF) (x : X 4) :
    pullTen φ g x = pullSym (jac φ x) (g (φ x)) := by rfl

lemma unpack_pullSym (A : Mat 4) (t : Ten ℝ) :
    unpack (pullSym A t) = Mat.pull (unpack t) A :=
  unpack_pack_eq ((unpack_symm t).pull A)

lemma pullSym_pack (A g : Mat 4) :
    pullSym A (pack g) = pack (g.pull A) := by
  apply unpack_injective
  rw [unpack_pullSym, unpack_pack_mat, unpack_pack_mat,
      Mat.smul_pull, Mat.add_pull, Mat.tp_pull]

lemma pullSym_one (t : Ten ℝ) : pullSym (Mat.one 4) t = t :=
  unpack_injective (by rw [unpack_pullSym, Mat.pull_one])

lemma pullSym_mm (A B : Mat 4) (t : Ten ℝ) :
    pullSym (A.mm B) t = pullSym B (pullSym A t) :=
  unpack_injective (by rw [unpack_pullSym, unpack_pullSym, unpack_pullSym, Mat.pull_mm])

lemma pullSym_inv (hA : A.det ≠ 0) (t : Ten ℝ) :
    pullSym A.inv (pullSym A t) = t := by
  rw [← pullSym_mm, Mat.mm_inv hA, pullSym_one]

lemma pullSym_injective (hA : A.det ≠ 0) :
    Function.Injective (pullSym A) :=
  Function.LeftInverse.injective (pullSym_inv hA)

lemma pullSym_apply (A : Mat 4) (t : Ten ℝ) :
    pullSym A t = pack (Mat.pull (unpack t) A) := by rfl

variable {φ ψ v w : VecF} {g h : TenF} {Γ Γ' : ConnF} {x : X 4}

/-! ## Congruence -/

lemma pullCov_congr (hφ : φ =ᶠ[𝓝 x] ψ) (hv : v (φ x) = w (φ x)) :
    pullCov φ v x = pullCov ψ w x := by
  rw [pullCov, pullCov, hv, jac_congr hφ, hφ.self_of_nhds]

lemma pullVec_congr (hφ : φ =ᶠ[𝓝 x] ψ) (hv : v (φ x) = w (φ x)) :
    pullVec φ v x = pullVec ψ w x := by
  rw [pullVec, pullVec, hv, jac_congr hφ, hφ.self_of_nhds]

lemma pullTen_congr (hφ : φ =ᶠ[𝓝 x] ψ) (hg : g (φ x) = h (φ x)) :
    pullTen φ g x = pullTen ψ h x := by
  rw [pullTen_eq, pullTen_eq, hg, jac_congr hφ, hφ.self_of_nhds]

lemma pullConn_congr (hφ : φ =ᶠ[𝓝 x] ψ) (hΓ : Γ (φ x) = Γ' (φ x)) :
    pullConn φ Γ x = pullConn ψ Γ' x := by
  have hes : hes4 φ x = hes4 ψ x := funext fun i => funext fun j => pds_congr [i, j] hφ
  funext k
  rw [pullConn, pullConn, hΓ, jac_congr hφ, hes, hφ.self_of_nhds]

lemma tensor_pullTen (φ : VecF) (g : TenF) (x : X 4) :
    tensor (pullTen φ g) x = (tensor g (φ x)).pull (jac φ x) := by
  rw [tensor, pullTen_eq, unpack_pullSym]; rfl

/-! ## Composition (tensor pullbacks) -/

lemma pullCov_comp (hψ : DifferentiableAt ℝ ψ (φ x)) (hφ : DifferentiableAt ℝ φ x)
    (v : VecF) :
    pullCov (ψ ∘ φ) v x = pullCov φ (pullCov ψ v) x := by
  rw [pullCov, jac_comp hψ hφ, Mat.tp_mm, Mat.mm_mv]
  rfl

lemma pullVec_comp (hψ : DifferentiableAt ℝ ψ (φ x)) (hφ : DifferentiableAt ℝ φ x)
    (v : VecF) :
    pullVec (ψ ∘ φ) v x = pullVec φ (pullVec ψ v) x := by
  rw [pullVec, jac_comp hψ hφ, Mat.inv_mm, Mat.mm_mv]
  rfl

lemma pullTen_comp (hψ : DifferentiableAt ℝ ψ (φ x)) (hφ : DifferentiableAt ℝ φ x)
    (g : TenF) :
    pullTen (ψ ∘ φ) g x = pullTen φ (pullTen ψ g) x := by
  rw [pullTen_eq, jac_comp hψ hφ, pullSym_mm, pullTen_eq, pullTen_eq]; rfl

/-! ## The connection as acting on covectors -/

lemma pullConn_eq (φ : VecF) (Γ : ConnF) (x : X 4) (k : Fin 4) :
    pullConn φ Γ x k = ∑ a, (jac φ x).inv k a •
      (pullSym (jac φ x) (Γ (φ x) a) + pack (fun i j => hes4 φ x i j a)) := by
  simp_rw [pullSym_apply, ← pack_add, ← pack_smul, ← pack_sum, pullConn]
  refine congrArg pack (funext fun i => funext fun j => ?_)
  rw [Finset.sum_apply, Finset.sum_apply]
  rfl

private lemma weight_inv (hA : A.det ≠ 0) (v : X 4) (a : Fin 4) :
    ∑ k, A.tp.mv v k * A.inv k a = v a := by
  simp_rw [mul_comm _ (A.inv _ _)]
  change A.inv.tp.mv (A.tp.mv v) a = _
  rw [← Mat.mm_mv, ← Mat.tp_mm, Mat.mm_inv hA, Mat.tp_one, Mat.one_mv]

private lemma conn_action_aux (hA : A.det ≠ 0) (v : X 4) (f : Fin 4 → Ten ℝ) :
    ∑ k, A.tp.mv v k • (∑ a, A.inv k a • f a) = ∑ a, v a • f a := by
  simp_rw [Finset.smul_sum, ← mul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, weight_inv hA]

@[expose] def connAction (c : Four (Ten ℝ)) (v : X 4) : Ten ℝ := ∑ k, v k • c k

lemma connAction_pullConn (hφ : (jac φ x).det ≠ 0) (Γ : ConnF) (w : X 4) :
    connAction (pullConn φ Γ x) ((jac φ x).tp.mv w) =
      pullSym (jac φ x) (connAction (Γ (φ x)) w) +
        ∑ a, w a • pack (fun i j => hes4 φ x i j a) := by
  unfold connAction
  simp_rw [pullConn_eq]
  rw [conn_action_aux hφ]
  simp only [map_sum, map_smul, smul_add, Finset.sum_add_distrib]

lemma connAction_axis (c : Four (Ten ℝ)) (i : Fin 4) :
    connAction c (axis (X 4) i) = c i := by
  change ∑ k, (Pi.single i 1 : X 4) k • c k = _
  simp only [Pi.single_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Symmetric gradient with respect to a connection. -/
@[expose] def symGrad (Γ : ConnF) (v : VecF) (x : X 4) : Ten ℝ :=
  pack (grad4 v x) - connAction (Γ x) (v x)

/-! ## Derivative of a pulled covector -/

lemma pullCov_apply (φ v : VecF) (x : X 4) (j : Fin 4) :
    pullCov φ v x j = ∑ a, pd j φ x a * v (φ x) a := rfl

lemma cAt_pullCov {k : ℕ∞} (hφ : CAt (k + 1) φ x) (hv : CAt k v (φ x)) :
    CAt k (pullCov φ v) x := by
  have hy := hv.chain (hφ.lower le_self_add)
  refine CAt.pi_iff.mpr fun j => ?_
  simp_rw [pullCov_apply]
  exact ContDiffAt.sum fun a _ =>
    (CAt.pi_iff.mp (hφ.pd j le_rfl) a).mul (CAt.pi_iff.mp hy a)

lemma pd_pullCov (hφ : CAt 2 φ x) (hv : CAt 1 v (φ x)) (i j : Fin 4) :
    pd i (pullCov φ v) x j =
      (Mat.pull (grad4 v (φ x)) (jac φ x)) i j + ∑ a, v (φ x) a * hes4 φ x i j a := by
  have hdφ := hφ.diff (by decide)
  have hvφ : DifferentiableAt ℝ (fun y => v (φ y)) x := hv.diff1.comp _ hdφ
  have hj : DifferentiableAt ℝ (pd j φ) x := (hφ.pd j le_rfl).diff1
  rw [← pd_apply i (cAt_pullCov hφ hv).diff1 j]
  simp_rw [pullCov_apply]
  rw [pd_sum _ (f := fun a y => pd j φ y a * v (φ y) a)
    (fun a _ => (differentiableAt_pi.mp hj a).mul (differentiableAt_pi.mp hvφ a))]
  simp_rw [pd_mul _ (differentiableAt_pi.mp hj _) (differentiableAt_pi.mp hvφ _),
    pd_apply i hj, pd_apply i hvφ]
  rw [Finset.sum_add_distrib, add_comm]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun a _ => mul_comm _ _)
  change ((jac φ x).tp.mm (jac (v ∘ φ) x)).tp i j =
    ((jac v (φ x)).tp.pull (jac φ x)) i j
  rw [jac_comp hv.diff1 hdφ, ← Mat.tp_pull]
  rfl

lemma symGrad_pull (hφ : CAt 2 φ x) (hdet : (jac φ x).det ≠ 0)
    (hv : CAt 1 v (φ x)) (Γ : ConnF) :
    symGrad (pullConn φ Γ) (pullCov φ v) x = pullSym (jac φ x) (symGrad Γ v (φ x)) := by
  have h : pack (grad4 (pullCov φ v) x) =
      pullSym (jac φ x) (pack (grad4 v (φ x))) +
        ∑ a, v (φ x) a • pack (fun i j => hes4 φ x i j a) := by
    simp_rw [pullSym_pack, ← pack_smul, ← pack_sum, ← pack_add]
    refine congrArg pack (funext fun i => funext fun j => ?_)
    rw [grad4, pd_pullCov hφ hv, Pi.add_apply, Pi.add_apply, Finset.sum_apply,
      Finset.sum_apply]
    rfl
  rw [symGrad, h, pullCov, connAction_pullConn hdet, add_sub_add_right_eq_sub,
    symGrad, map_sub]

lemma symGrad_congr (hΓ : Γ x = Γ' x) (hv : v =ᶠ[𝓝 x] w) :
    symGrad Γ v x = symGrad Γ' w x := by
  have hg : grad4 v x = grad4 w x := funext fun i => pd_congr i hv
  rw [symGrad, symGrad, hg, hΓ, hv.self_of_nhds]

/-! ## Functoriality of the connection pullback -/

lemma pullConn_comp (hψ : CAt 2 ψ (φ x)) (hφ : CAt 2 φ x)
    (hψ' : (jac ψ (φ x)).det ≠ 0) (hφ' : (jac φ x).det ≠ 0) (Γ : ConnF) :
    pullConn (ψ ∘ φ) Γ x = pullConn φ (pullConn ψ Γ) x := by
  have hcomp : CAt 2 (ψ ∘ φ) x := hψ.chain hφ
  have hj := jac_comp (hψ.diff (by decide)) (hφ.diff (by decide))
  have hdet : (jac (ψ ∘ φ) x).det ≠ 0 := by
    rw [hj, Mat.det_mm]; exact mul_ne_zero hψ' hφ'
  have hdet' : (jac (ψ ∘ φ) x).tp.det ≠ 0 := by rw [Mat.det_tp]; exact hdet
  funext k
  obtain ⟨p, hp⟩ := Mat.mv_surjective hdet' (axis (X 4) k)
  let v : VecF := fun _ => p
  have hv : CAt 1 v ((ψ ∘ φ) x) := CAt.const _
  have hvp : pullCov (ψ ∘ φ) v x = axis (X 4) k := hp
  have heq : pullCov (ψ ∘ φ) v =ᶠ[𝓝 x] pullCov φ (pullCov ψ v) := by
    filter_upwards [hφ.ev (by decide), hφ.continuousAt.eventually (hψ.ev (by decide))]
      with y hφ hψ
    exact pullCov_comp (hψ.diff (by decide)) (hφ.diff (by decide)) v
  have h : symGrad (pullConn (ψ ∘ φ) Γ) (pullCov (ψ ∘ φ) v) x =
      symGrad (pullConn φ (pullConn ψ Γ)) (pullCov (ψ ∘ φ) v) x := by
    rw [symGrad_pull hcomp hdet hv, symGrad_congr rfl heq]
    change CAt 1 v (ψ (φ x)) at hv
    rw [symGrad_pull hφ hφ' (cAt_pullCov hψ hv), symGrad_pull hψ hψ' hv, hj, pullSym_mm]
    rfl
  rw [symGrad, symGrad, hvp, connAction_axis, connAction_axis] at h
  exact sub_right_inj.mp h

/-! ## Identity two-jets -/

lemma pullCov_one (hφ : jac φ x = Mat.one 4) (v : VecF) :
    pullCov φ v x = v (φ x) := by rw [pullCov, hφ, Mat.tp_one, Mat.one_mv]

lemma pullVec_one (hφ : jac φ x = Mat.one 4) (v : VecF) :
    pullVec φ v x = v (φ x) := by rw [pullVec, hφ, Mat.inv_one, Mat.one_mv]

lemma pullTen_one (hφ : jac φ x = Mat.one 4) (g : TenF) :
    pullTen φ g x = g (φ x) := by rw [pullTen_eq, hφ, pullSym_one]

lemma pullConn_one (hφ : jac φ x = Mat.one 4) (hφ' : hes4 φ x = 0) (Γ : ConnF) :
    pullConn φ Γ x = Γ (φ x) := by
  have h0 (a : Fin 4) : pack (fun i j => hes4 φ x i j a) = 0 := by rw [hφ']; exact pack_zero
  funext k
  simp only [pullConn_eq, h0, hφ, Mat.inv_one, Mat.one_apply, pullSym_one,
    add_zero, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

lemma pullCov_id (v : VecF) : pullCov id v = v := funext fun x => pullCov_one (jac_id x) v

lemma pullVec_id (v : VecF) : pullVec id v = v := funext fun x => pullVec_one (jac_id x) v

lemma pullTen_id (g : TenF) : pullTen id g = g := funext fun x => pullTen_one (jac_id x) g

lemma pullConn_id (Γ : ConnF) : pullConn id Γ = Γ := by
  funext x
  refine pullConn_one (jac_id x) ?_ Γ
  funext i j
  have hj : pd j (id : VecF) = fun _ => axis (X 4) j := funext fun _ => pd_id j
  rw [hes4, hj, pd_const]
  rfl

/-! ## Linearity -/

lemma pullCov_zero (φ : VecF) : pullCov φ 0 = 0 :=
  funext fun _ => Mat.mv_zero _

lemma pullCov_add (φ v w : VecF) : pullCov φ (v + w) = pullCov φ v + pullCov φ w :=
  funext fun _ => Mat.mv_add _ _ _

lemma pullCov_smul (φ : VecF) (a : ℝ) (v : VecF) : pullCov φ (a • v) = a • pullCov φ v :=
  funext fun _ => Mat.mv_smul _ _ _

lemma pullVec_zero (φ : VecF) : pullVec φ 0 = 0 :=
  funext fun _ => Mat.mv_zero _

lemma pullVec_add (φ v w : VecF) : pullVec φ (v + w) = pullVec φ v + pullVec φ w :=
  funext fun _ => Mat.mv_add _ _ _

lemma pullVec_smul (φ : VecF) (a : ℝ) (v : VecF) : pullVec φ (a • v) = a • pullVec φ v :=
  funext fun _ => Mat.mv_smul _ _ _

lemma pullTen_zero (φ : VecF) : pullTen φ 0 = 0 :=
  funext fun x => map_zero (pullSym (jac φ x))

lemma pullTen_add (φ : VecF) (g h : TenF) : pullTen φ (g + h) = pullTen φ g + pullTen φ h :=
  funext fun x => map_add (pullSym (jac φ x)) (g _) (h _)

lemma pullTen_sub (φ : VecF) (g h : TenF) : pullTen φ (g - h) = pullTen φ g - pullTen φ h :=
  funext fun x => map_sub (pullSym (jac φ x)) (g _) (h _)

lemma pullTen_smul (φ : VecF) (a : ℝ) (g : TenF) : pullTen φ (a • g) = a • pullTen φ g :=
  funext fun x => map_smul (pullSym (jac φ x)) a (g _)

/-! ## Other tensorial operations -/

lemma pull_cov_grad {f : ScalF} (hφ : DifferentiableAt ℝ φ x)
    (hf : DifferentiableAt ℝ f (φ x)) :
    grad4 (f ∘ φ) x = pullCov φ (grad4 f) x :=
  funext fun i => pd_comp i hf hφ

lemma pullVec_flat (hA : A.det ≠ 0) (g : Ten ℝ) (v : X 4) :
    Raw.mv (pullSym A g) (A.inv.mv v) = A.tp.mv (Raw.mv g v) := by
  change Mat.mv (unpack (pullSym A g)) _ = A.tp.mv (Mat.mv (unpack g) v)
  rw [unpack_pullSym, Mat.pull, Mat.mm_mv, Mat.mm_mv, Mat.mv_inv_mv hA]

lemma pullSym_symMul (A : Mat 4) (v w : X 4) :
    pullSym A (Raw.symMul v w) = Raw.symMul (A.tp.mv v) (A.tp.mv w) := by
  rw [Raw.symMul, Raw.symMul, pullSym_pack]
  refine congrArg pack (funext fun i => funext fun j => ?_)
  simp only [Mat.pull, Mat.mm_apply, Mat.tp_apply, Mat.mv_apply]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [mul_assoc, mul_assoc, mul_comm (w b)]

private lemma unpack_invTen' (g : Ten ℝ) :
    unpack (invTen g) = Mat.inv (unpack g) :=
  unpack_pack_eq (unpack_symm g).inv

lemma invTen_pullSym (A : Mat 4) (g : Ten ℝ) :
    invTen (pullSym A g) = pullSym A.inv.tp (invTen g) :=
  unpack_injective (by rw [unpack_invTen', unpack_pullSym, Mat.inv_pull, unpack_pullSym,
    unpack_invTen'])

private lemma tr_mm (A B : Mat 4) : (A.mm B).tr = (B.mm A).tr :=
  Matrix.trace_mul_comm A.toMatrix B.toMatrix

private lemma tr_conj (hA : A.det ≠ 0) (g h : Mat 4) :
    ((g.pull A.inv.tp).mm (h.pull A)).tr = (g.mm h).tr := by
  have htp : A.inv.tp.mm A.tp = Mat.one 4 := by
    rw [← Mat.tp_mm, Mat.mm_inv hA, Mat.tp_one]
  rw [Mat.pull, Mat.pull, Mat.tp_tp, Mat.mm_assoc, Mat.mm_assoc,
      ← Mat.mm_assoc A.inv.tp, htp, Mat.one_mm, tr_mm A.inv,
      Mat.mm_assoc, Mat.mm_assoc, Mat.mm_inv hA, Mat.mm_one]

private lemma raw_tr (u h : Ten ℝ) :
    Raw.tr u h = (Mat.mm (unpack u) (unpack h)).tr :=
  Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    congrArg _ (unpack_swap h i j)

lemma pullSym_tr (hA : A.det ≠ 0) (u h : Ten ℝ) :
    Raw.tr (pullSym A.inv.tp u) (pullSym A h) = Raw.tr u h := by
  rw [raw_tr, unpack_pullSym, unpack_pullSym, tr_conj hA, raw_tr]

lemma pullSym_rev (hA : A.det ≠ 0) (g u h : Ten ℝ) :
    pullSym A (Raw.rev g u h) =
      Raw.rev (pullSym A g) (pullSym A.inv.tp u) (pullSym A h) := by
  rw [Raw.rev, Raw.rev, pullSym_tr hA, map_sub, map_smul]

/-! ## Gauge correction -/

private lemma b_formula (s : Frozen) (g : TenF) (v : VecF) (x : X 4) :
    s.B g v x = Raw.symMul (Raw.mv (g x) (Raw.T (s.a x))) (v x) -
      Raw.rev (g x) (invTen (g x)) (symGrad (Raw.conn ∘ s.a) v x) := rfl

lemma B_pull (hφ : CAt 2 φ x) (hdet : (jac φ x).det ≠ 0)
    (hv : CAt 1 v (φ x)) (s : Frozen) (g : TenF) :
    (pullFrozen φ s).B (pullTen φ g) (pullCov φ v) x = pullTen φ (s.B g v) x := by
  have hT : Raw.T ((pullFrozen φ s).a x) =
      (jac φ x).inv.mv (Raw.T (s.a (φ x))) := rfl
  have hc : Raw.conn ∘ (pullFrozen φ s).a = pullConn φ (Raw.conn ∘ s.a) := rfl
  rw [b_formula, hT, hc, symGrad_pull hφ hdet hv, pullCov, pullTen_eq, invTen_pullSym,
    pullVec_flat hdet, pullTen_eq, b_formula, map_sub, pullSym_rev hdet, pullSym_symMul]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER
