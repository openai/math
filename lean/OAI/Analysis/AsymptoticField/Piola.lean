module

public import OAI.Analysis.AsymptoticField.VectorIdentities
public import OAI.LinearAlgebra.CrossProduct.Adjugate
public import OAI.Analysis.AsymptoticField.MatrixCD
import OAI.Analysis.AsymptoticField.MatrixNorm


open OAI.LinearAlgebra.CrossProduct
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section

namespace AsymptoticField

open Matrix Set
open scoped FastCol FastMatrix Matrix.Norms.Elementwise

/-! ## Cross products and axial vectors -/

-- Also available directly in NSA:
export CrossMatrix (
  cross_product_apply crossHat crossHat_mulVec crossHat_apply crossHat_zero crossHat_sub
  crossHat_cycle crossHat_injective crossHat_block axial axial_apply axial_linear
  axial_vecMulVec crossHat_axial axial_eq_zero axial_zero axial_add axial_sub axial_smul
  cross_axial axial_surjective transpose_crossHat dot_cross_axial adjugate_eq_cross cross_mulVec
  axial_pull exists_smul_of_cross_zero triple_tangent exists_crossHat exists_crossHat_smul
  crossHatLinear axial_mul_eq)

lemma norm_crossHat {R : Type*} [NormedCommRing R] (w : Fin 3 → R) :
    ‖crossHat w‖ = ‖w‖ := by
  apply le_antisymm
  · rw [norm_le_iff (norm_nonneg _)]
    intro i j
    rw [crossHat, of_apply]
    split
    · exact (norm_zero.trans_le (norm_nonneg _))
    split
    · rw [norm_neg]; exact norm_le_pi_norm ..
    exact norm_le_pi_norm ..
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    rw [← crossHat_cycle w]
    exact norm_entry_le_entrywise_sup_norm ..

variable [Scale]

lemma cofactor_col (F : AsymptoticMatrix3) (i : Fin 3) :
    F.adjugateᵀ *ᵥ asymptoticUnitVec i = (F *ᵥ asymptoticUnitVec (i + 1)) ⨯₃
      (F *ᵥ asymptoticUnitVec (i + 2)) := by
  simp only [mulVec_asymptoticUnitVec]
  exact adjugate_eq_cross F i

theorem cross_asymptoticUnitVec (i : Fin 3) : asymptoticUnitVec
    (i + 1) ⨯₃ asymptoticUnitVec (i + 2) = asymptoticUnitVec i := by
  simpa using (cofactor_col 1 i).symm

lemma upright_col {F : AsymptoticMatrix3} (hd : F.det = 1) :
    F⁻¹ᵀ *ᵥ asymptoticUnitVec 2 = (F *ᵥ asymptoticUnitVec 0) ⨯₃ (F *ᵥ asymptoticUnitVec 1) := by
  rw [inv_of_det_one hd]
  exact cofactor_col F 2

lemma norm_axial_eq (A : AsymptoticMatrix3) : ‖axial A‖ = ‖Aᵀ - A‖ := by
  rw [← norm_crossHat, crossHat_axial, norm_sub_rev]

lemma norm_axial_le (A : AsymptoticMatrix3) : ‖axial A‖ ≤ ‖A‖ := by
  rw [norm_axial_eq, sub_eq_add_neg]
  simpa only [norm_neg, norm_transpose, max_self] using
    IsUltrametricDist.norm_add_le_max Aᵀ (-A)

/-! ## Application to curl -/

lemma RegularOn.axial {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] {S : Set X}
    {A : X → AsymptoticMatrix3} (h : RegularOn A S) : RegularOn (fun x => axial (A x)) S := by
  apply RegularOn.pi
  intro i
  simp_rw [axial_apply]
  exact (h.entry _ _).sub (h.entry _ _)

theorem ccurl_eq_axial (S : Set AsymptoticVector3) (Y : AsymptoticVector3 → AsymptoticVector3) (x) :
    ccurl S Y x = axial (jacobianWithin S Y x) := rfl

theorem cross_ccurl (S : Set AsymptoticVector3) (Y : AsymptoticVector3 → AsymptoticVector3) (x v) :
    ccurl S Y x ⨯₃ v = (jacobianWithin S Y x -
      (jacobianWithin S Y x)ᵀ) *ᵥ v := by rw [ccurl_eq_axial, cross_axial]

variable {Y u v : AsymptoticVector3 → AsymptoticVector3} {x : AsymptoticVector3}

-- Allow v merely differentiable: still use the regular CD calculus
-- to evaluate the outer differential in this product rule.
private lemma product_rule {A : AsymptoticVector3 → AsymptoticMatrix3} (hA : DifferentiableAt 𝓡 A x)
    (hv : DifferentiableAt 𝓡 v x) (u : AsymptoticVector3) :
    dirDerivWithin univ u (fun z => A z *ᵥ v z) x =
      dirDerivWithin univ u A x *ᵥ v x + A x *ᵥ dirDerivWithin univ u v x := by
  let p z := (A z, v z)
  have H : HasRegularDerivAlongAt (p x) (dirDerivWithin univ u A x, dirDerivWithin univ u v x)
      (fun y => y.1 *ᵥ y.2) (dirDerivWithin univ u A x *ᵥ v x + A x *ᵥ dirDerivWithin univ u v x) :=
    HasRegularDerivAlongAt.id.fst.mulVec HasRegularDerivAlongAt.id.snd
  rw [← H.eqn]
  change dirDerivWithin _ u ((fun y : AsymptoticMatrix3 × AsymptoticVector3 => y.1 *ᵥ y.2) ∘ p) x = _
  simp only [dirDerivWithin_univ]
  rw [(H.reg.diff.hasFDerivAt.comp x (hA.hasFDerivAt.prodMk hv.hasFDerivAt)).fderiv]
  rfl

/-- Curl of a label pullback, before plugging in an Eulerian velocity.
Notice Hessian terms disappear. -/
theorem ccurl_jacobianWithin_transpose_diff (hY : RegularAt Y x) (hv : DifferentiableAt 𝓡 v x) :
    ccurl univ (fun z => (jacobianWithin univ Y z)ᵀ *ᵥ v z) x =
      axial ((jacobianWithin univ Y x)ᵀ * jacobianWithin univ v x) := by
  have aux i j :
      jacobianWithin univ (fun z => (jacobianWithin univ Y z)ᵀ *ᵥ v z) x i j =
      dirDerivWithin univ (asymptoticUnitVec j) (dirDerivWithin univ (asymptoticUnitVec i) Y)
        x ⬝ᵥ v x + ((jacobianWithin univ Y x)ᵀ * jacobianWithin univ v x) i j := by
    rw [jacobianWithin_apply, product_rule hY.cjac.transpose.diff hv,
      hY.cjac.cdr.dirDerivWithin_transpose, ← hY.dirDerivWithin_of_jacobianWithin,
        mulVec_asymptoticUnitVec]
    rfl
  funext i
  rw [ccurl_eq_axial, axial_apply, axial_apply, aux, aux,
    hY.dirDerivWithin_comm, add_sub_add_left_eq_sub]

/-- Curl of the pullback of a one-form is the adjugate applied to
physical curl. -/
theorem ccurl_pull_diff (hY : RegularAt Y x) (hv : DifferentiableAt 𝓡 v (Y x)) :
    ccurl univ (fun z => (jacobianWithin univ Y z)ᵀ *ᵥ v (Y z)) x =
      (jacobianWithin univ Y x).adjugate *ᵥ ccurl univ v (Y x) := by
  have hv' : DifferentiableAt 𝓡 (v ∘ Y) x := hv.comp x hY.diff
  refine (ccurl_jacobianWithin_transpose_diff hY hv').trans ?_
  rw [jacobianWithin_comp hv hY.diff, ← Matrix.mul_assoc, axial_pull, ccurl_eq_axial]

theorem ccurl_jacobianWithin_transpose (hY : RegularAt Y x) (hv : RegularAt v x) :
    ccurl univ (fun z => (jacobianWithin univ Y z)ᵀ *ᵥ v z) x =
      axial ((jacobianWithin univ Y x)ᵀ * jacobianWithin univ v x) :=
  ccurl_jacobianWithin_transpose_diff hY hv.diff

theorem ccurl_pull (hY : RegularAt Y x) (hv : RegularAt v (Y x)) :
    ccurl univ (fun z => (jacobianWithin univ Y z)ᵀ *ᵥ v (Y z)) x =
      (jacobianWithin univ Y x).adjugate *ᵥ ccurl univ v (Y x) :=
  ccurl_pull_diff hY hv.diff

/-! ## Divergence -/

theorem cdiv_piola_const (hY : RegularAt Y x) (w : AsymptoticVector3) :
    cdiv univ (fun z => (jacobianWithin univ Y z).adjugate *ᵥ w) x = 0 := by
  obtain ⟨A, rfl⟩ := axial_surjective w
  have ha (b) : RegularAt (fun z => A *ᵥ z) b := .mulVec (.const A) .id
  refine (cdiv_congr ?_).trans (hY.cjac.transpose.mulVec ((ha _).comp hY)).cdiv_ccurl
  filter_upwards [hY.eventually] with z hz
  simpa only [ccurl_eq_axial, jacobianWithin_mulVec_id] using (ccurl_pull hz (ha _)).symm

theorem cdiv_piola_col (hY : RegularAt Y x) (i) :
    cdiv univ (fun z => (jacobianWithin univ Y z).adjugate.col i) x = 0 := by
  simpa only [mulVec_single_one] using cdiv_piola_const hY (Pi.single i 1)

theorem cdiv_mulVec {d e : ℕ} {A : AsymptoticVector d → Matrix (Fin d) (Fin e) 𝓡}
    {v : AsymptoticVector d → AsymptoticVector e} {x} (hA : RegularAt A x) (hv : RegularAt v x) :
    cdiv univ (fun z => A z *ᵥ v z) x =
      cdiv univ (fun z => A z *ᵥ v x) x + (A x * jacobianWithin univ v x).trace := by
  simp only [cdiv, trace, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [hA.cdr.dirDerivWithin_mulVec hv.cdr, hA.dirDerivWithin_mulVec_const]
  rfl

/-- Piola identity before plugging in an Eulerian velocity. -/
theorem cdiv_piola (hY : RegularAt Y x) (hu : RegularAt u x) :
    cdiv univ (fun z => (jacobianWithin univ Y z).adjugate *ᵥ u z) x =
      ((jacobianWithin univ Y x).adjugate * jacobianWithin univ u x).trace := by
  rw [cdiv_mulVec hY.cjac.adjugate hu, cdiv_piola_const hY, zero_add]

theorem trace_adjugate_mul_jacobianWithin_comp {d : ℕ}
    {f g : AsymptoticVector d → AsymptoticVector d} {z}
    (hf : RegularAt f z) (hg : RegularAt g (f z)) :
    ((jacobianWithin univ f z).adjugate * jacobianWithin univ (g ∘ f) z).trace =
      (jacobianWithin univ f z).det * cdiv univ g (f z) := by
  rw [jacobianWithin_comp hg.diff hf.diff, trace_adj_mul_right, trace_jacobianWithin]

/-- Divergence of the pullback two-form. -/
theorem cdiv_pull (hY : RegularAt Y x) (hu : RegularAt u (Y x)) :
    cdiv univ (fun z => (jacobianWithin univ Y z).adjugate *ᵥ u (Y z)) x =
      (jacobianWithin univ Y x).det * cdiv univ u (Y x) :=
  (cdiv_piola hY (hu.comp hY)).trans (trace_adjugate_mul_jacobianWithin_comp hY hu)

end AsymptoticField

end

end OAI.Analysis
