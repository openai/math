module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Field
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.TransportAverage
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Geometry

/-!
# Divergence under orthogonal changes of frame

Covariance for the divergence of a contravariant density, in the case
of a constant orthogonal Jacobian (including either orientation).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false

public section

section
namespace EE.Spot
open Filter Cal
open scoped Matrix

variable {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]

variable [LinearOrder F] [IsStrictOrderedRing F] [Spots F F] [Streets F] [City F]
  [Laws F F] [Theory] [Algebra ℚ F]

theorem divDen_orthogonal
    {φ : (ι → F) → ι → F} {x : ι → F} {A : Matrix ι ι F}
    (hf : niceV φ x) (hj : ∀ y, Jac φ y = A) (ha : A * Aᵀ = 1)
    {g g' S S' : (ι → F) → Matrix ι ι F}
    (hg : IsMetricAt g' (φ x))
    (hs : niceM S' (φ x))
    (eg : ∀ᶠ y in hood x, g' (φ y) = A * g y * Aᵀ)
    (es : ∀ᶠ y in hood x, S' (φ y) = A * S y * Aᵀ) :
    divDen g' S' (φ x) = A *ᵥ divDen g S x := by
  have hj' : jac F φ = fun _ => A := funext fun y => (jac_self φ y).trans (hj y)
  have hd : A.det ≠ 0 := by
    have h := congrArg Matrix.det ha
    rw [Matrix.det_mul, Matrix.det_one] at h
    exact left_ne_zero_of_mul (ne_zero_of_eq_one h)
  have chart : IsChartAt φ x := ⟨hf, by rwa [hj]⟩
  have hai : Aᵀ * A = 1 := mul_eq_one_comm.mpr ha
  have ep (M : Matrix ι ι F) : Aᵀ * (A * M * Aᵀ) * A = M := by
    rw [← mul_assoc, ← mul_assoc, hai, one_mul, mul_assoc, hai, mul_one]
  have pe : pull φ g' =ᶠ[hood x] g := by
    filter_upwards [eg] with y he
    rw [pull, hj', he]
    exact ep _
  have ce : christ (pull φ g') x = christ g x := by
    rw [christ, christ, dm_congr (hg.pull chart).nice pe, hood_self pe]
  have ss : niceM S x := by
    apply (((niceM.const Aᵀ).mul (hs.comp hf)).mul (niceM.const A)).congr
    filter_upwards [es] with y he
    rw [he]
    exact ep _
  have es' : pullDen φ S' =ᶠ[hood x] (fun y => A.det • S y) := by
    filter_upwards [es] with y he
    rw [pullDen, hj', he, Matrix.inv_eq_left_inv hai, Matrix.transpose_transpose, ep]
  have d : divDen (pull φ g') (pullDen φ S') x = divDen g (pullDen φ S') x := by
    rw [divDen, divDen, ce]
  have h := chart.divDen_push hg hs
  rw [hj', d, (divDen_linear g).congr (nice_pullDen chart hs) es',
    (divDen_linear g).smul _ ss, Matrix.mulVec_smul] at h
  exact smul_right_injective _ hd h.symm

omit [Theory] in
theorem divDen_of_vanish {x : ι → F} (g : (ι → F) → Matrix ι ι F)
    {S : (ι → F) → Matrix ι ι F} (h : ∀ᶠ y in hood x, S y = 0) :
    divDen g S x = 0 := by
  rw [← (divDen_linear g).congr (.const 0) (EventuallyEq.symm h), (divDen_linear g).zero]

omit [Theory] [Algebra ℚ F] in
theorem affine_jac {φ : (ι → F) → ι → F} {A : Matrix ι ι F} (v : ι → F)
    (e : ∀ y, φ y = A *ᵥ y + v) (x : ι → F) :
    niceV φ x ∧ Jac φ x = A := by
  have hi : niceV (fun y => y) x := fun i => nice_proj i
  have hm := (niceM.const A).mulVec hi
  rw [funext e]
  refine ⟨hm.add (.const _), ?_⟩
  ext j i
  have hi' : dv (fun y => y) x i = Pi.single i 1 := by
    funext k
    simpa [dv, Pi.single_apply, eq_comm] using (D_proj (x := x) i k)
  change dv (fun y => A *ᵥ y + v) x i j = _
  rw [dv_add hm (.const _), dv_const, add_zero, dv_mulVec (.const _) hi, dm_const, hi']
  simp [Matrix.mulVec_single]

end EE.Spot
end

noncomputable section
namespace Ell
open scoped Extensions.Matrix

open Ax AxMean EE.Spot Cal Filter
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise Topology ContDiff
sb_fix_matrix

namespace Transport

theorem R_point_false (z : ℝ) (x : V 4) :
    R false z *ᵥ x = rot z x := rotM_mulVec ..

theorem R_point_true (z : ℝ) (x : V 4) :
    R true z *ᵥ x = rot z (rev x) := by
  rw [R_true, ← Matrix.mulVec_mulVec, revM_mulVec, rotM_mulVec]

theorem srad_R (b : Bool) (z : ℝ) (x : V 4) :
    srad (R b z *ᵥ x) = srad x := by
  cases b
  · rw [R_point_false, srad_rot]
  · rw [R_point_true, srad_rot, srad_rev]

/-- Symmetry hypotheses needed for transport on the source annulus. -/
structure Body (g : FieldM) : Prop where
  metric : ∀ x ∈ belt, IsMetricAt g x
  toric : ∀ x ∈ belt, ToricAt g x
  rev : ∀ x ∈ belt, ReversibleAt g x

variable {x : V 4}

theorem near_belt (hx : x ∈ sourceAnn) : ∀ᶠ y in 𝓝 x, y ∈ belt :=
  continuous_srad.continuousAt.eventually
    (Icc_mem_nhds ((by norm_num : (2.35:ℝ) < 2.5).trans_le hx.1)
      (hx.2.trans_lt (by norm_num)))

theorem ann_belt (hx : x ∈ sourceAnn) : x ∈ belt := (near_belt hx).self_of_nhds

theorem ann_R (b : Bool) (z : ℝ) : R b z *ᵥ x ∈ sourceAnn ↔ x ∈ sourceAnn := by
  simp only [sourceAnn, Set.mem_ofPred_eq, srad_R]

theorem ann_shift (t : ℝ) : shiftT t x ∈ sourceAnn ↔ x ∈ sourceAnn := by
  simp only [sourceAnn, Set.mem_ofPred_eq, srad_shiftT]

theorem toric_rev_R {S : FieldM} (h : ReversibleAt S x) (hx : ToricAt S x)
    (hr : ToricAt S (rev x)) (b : Bool) (z : ℝ) :
    S (R b z *ᵥ x) = R b z * S x * (R b z)ᵀ := by
  cases b
  · rw [R_point_false]
    exact hx.axial _
  · rw [R_point_true, hr.axial, h, R_true, Matrix.transpose_mul, transpose_revM]
    simp only [mul_assoc]

theorem sym_R {S : FieldM} (hs : SymM S) (b : Bool) (z : ℝ) :
    S (R b z *ᵥ x) = R b z * S x * (R b z)ᵀ :=
  toric_rev_R (hs.rev _) (hs.toric _) (hs.toric _) b z

variable {g S S' : FieldM}

theorem Body.eq_R (hg : Body g) (hx : x ∈ belt) (b : Bool) (z : ℝ) :
    g (R b z *ᵥ x) = R b z * g x * (R b z)ᵀ := by
  have hr : Ax.rev x ∈ belt := by
    simpa only [belt, Set.mem_ofPred_eq, srad_rev] using hx
  exact toric_rev_R (hg.rev _ hx) (hg.toric _ hx) (hg.toric _ hr) b z

variable [EE.Theory]

theorem Body.div_R (hg : Body g) (hx : x ∈ sourceAnn) {b : Bool} {z : ℝ}
    (hn : niceM S' (R b z *ᵥ x))
    (h : ∀ᶠ y in 𝓝 x, S' (R b z *ᵥ y) = R b z * S y * (R b z)ᵀ) :
    divDen g S' (R b z *ᵥ x) = R b z *ᵥ divDen g S x := by
  have j := affine_jac (φ := fun y => R b z *ᵥ y) (A := R b z) 0 (fun _ => (add_zero _).symm)
  exact divDen_orthogonal (j x).1 (fun y => (j y).2) (R_mul_transpose b z)
    (hg.metric _ (ann_belt ((ann_R b z).mpr hx))) hn
    ((near_belt hx).mono fun _ hy => hg.eq_R hy b z) h

theorem Body.div_shift (hg : Body g) (hx : x ∈ sourceAnn) {t : ℝ}
    (hn : niceM S (shiftT t x))
    (h : ∀ᶠ y in 𝓝 x, S (shiftT t y) = S y) :
    divDen g S (shiftT t x) = divDen g S x := by
  have j := affine_jac (φ := shiftT t) (A := 1) (t • dt)
    (fun y => by rw [Matrix.one_mulVec, shiftT_eq_add_smul])
  conv_rhs => rw [← Matrix.one_mulVec (divDen g S x)]
  apply divDen_orthogonal (j x).1 (fun y => (j y).2) (by simp)
    (hg.metric _ (ann_belt ((ann_shift t).mpr hx))) hn
  · exact (near_belt hx).mono fun y hy => by simpa using (hg.toric y hy).time t
  · simp only [Matrix.transpose_one, one_mul, mul_one]
    exact h

omit [EE.Theory] in
theorem off_ann (hs : Function.support S ⊆ sourceAnn)
    (g : FieldM) (hx : x ∉ sourceAnn) :
    ∀ᶠ y in 𝓝 x, divDen g S y = 0 := by
  have hc : IsClosed sourceAnn := isClosed_Icc.preimage continuous_srad
  apply (hc.isOpen_compl.eventually_mem hx).mono
  intro y hy
  exact divDen_of_vanish g ((hc.isOpen_compl.eventually_mem hy).mono fun _ hz =>
    not_ne_iff.mp fun hh => hz (hs hh))

theorem Body.source_div (hg : Body g) (hs : SourceM S) : SourceV (divDen g S) := by
  have hn (x) : niceM S x := niceM_real.mpr (.of_contDiff hs.cd)
  have ho {x} (hx : x ∉ sourceAnn) := (off_ann hs.support g hx).self_of_nhds
  have a (b z x) : divDen g S (R b z *ᵥ x) = R b z *ᵥ divDen g S x := by
    by_cases hx : x ∈ sourceAnn
    · exact hg.div_R hx (hn _) (.of_forall fun _ => sym_R hs.toSymM _ _)
    · rw [ho ((ann_R b z).not.mpr hx), ho hx, Matrix.mulVec_zero]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, fun x hx => not_not.mp (fun h => hx (ho h))⟩
  · intro x t
    by_cases hx : x ∈ sourceAnn
    · exact hg.div_shift hx (hn _) (.of_forall fun y => (hs.toric y).time t)
    · rw [ho ((ann_shift t).not.mpr hx), ho hx]
  · intro z x
    simpa only [R_point_false, R_false, rotM_mulVec] using a false z x
  · intro x
    simpa [R_true] using a true 0 x
  · refine contDiff_iff_contDiffAt.mpr fun x => ?_
    by_cases hx : x ∈ sourceAnn
    · exact (niceV_real.mp ((hg.metric _ (ann_belt hx)).nice_divDen (hn x))).contDiffAt
    · exact contDiffAt_const.congr_of_eventuallyEq (off_ann hs.support g hx)

section Cartesian

/-- Value and first derivative in the row-divergence formula. -/
@[expose] def lower (g : FieldM) (x : V 4) : Mat 4 4 →L[ℝ] V 4 :=
  LinearMap.toContinuousLinearMap {
    toFun M := fun i => ∑ j, ∑ k, christ g x i j k * M j k
    map_add' M N := by
      funext i
      simp only [Matrix.add_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    map_smul' c M := by
      funext i
      simp only [Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
        mul_left_comm _ c, Finset.mul_sum]
  }

@[expose] def leading : (V 4 →L[ℝ] Mat 4 4) →L[ℝ] V 4 :=
  LinearMap.toContinuousLinearMap {
    toFun d := fun i => ∑ j, d (Pi.single j 1) j i
    map_add' d e := by
      funext i
      simp only [add_apply, Matrix.add_apply, Pi.add_apply,
        Finset.sum_add_distrib]
    map_smul' c d := by
      funext i
      simp only [smul_apply, Matrix.smul_apply, Pi.smul_apply,
        RingHom.id_apply, Finset.smul_sum]
  }

omit [EE.Theory] in
theorem div_eq (g : FieldM) (h : niceM S x) :
    divDen g S x = leading (fderiv ℝ S x) + lower g x (S x) := by
  funext i
  change (∑ j, dm S x j j i) + _ = (∑ j, fderiv ℝ S x (Pi.single j 1) j i) + _
  simp only [h.fderiv_D]
  rfl

omit [EE.Theory] in
theorem div_mean (g : FieldM) (x : V 4) {u : V 4 → Bool → ℝ → Mat 4 4}
    (hu : ∀ b, ContDiff ℝ ∞ (fun p : V 4 × ℝ => u p.1 b p.2)) :
    divDen g (fun y => mean (u y)) x =
      mean (fun b z => divDen g (fun y => u y b z) x) := by
  have c₀ (b) : Continuous (u x b) :=
    (hu b).continuous.comp (continuous_const.prodMk continuous_id)
  have c₁ (b) : Continuous (fun z => fderiv ℝ (fun y => u y b z) x) := by
    apply ContDiff.continuous (𝕜 := ℝ) (n := ∞)
    exact ContDiff.fderiv (m := ∞) (f := fun z y => u y b z)
      ((hu b).comp (contDiff_snd.prodMk contDiff_fst)) contDiff_const (by simp)
  rw [div_eq g (niceM_real.mpr (.of_contDiff (mean_cd (u := u) hu))),
    mean_fderiv (u := u) hu, mean_map c₁, mean_map c₀, mean_add]
  · congr 1
    funext b z
    exact (div_eq g (niceM_real.mpr (.of_contDiff
      ((hu b).comp (contDiff_id.prodMk (contDiff_const (c := z))))))).symm
  · exact fun b => leading.continuous.comp (c₁ b)
  · exact fun b => (lower g x).continuous.comp (c₀ b)

end Cartesian

/-- Divergence commutes with the average wherever the geometry
has the corresponding symmetry. -/
theorem Body.div_avg (hg : Body g) (hs : ContDiff ℝ ∞ S) (hx : x ∈ sourceAnn) :
    divDen g (avgM S) x = avgV (divDen g S) x := by
  unfold avgM avgV Action.avg
  rw [div_mean _ _ (u := matAction.sample S) (matAction.cd_sample hs)]
  congr 1
  funext b z
  change _ = (R b z)ᵀ *ᵥ divDen g S (R b z *ᵥ x)
  have d : divDen g S (R b z *ᵥ x) =
      R b z *ᵥ divDen g (fun y => matAction.sample S y b z) x := by
    apply hg.div_R hx (niceM_real.mpr (.of_contDiff hs))
    refine .of_forall fun y => ?_
    let M := S (R b z *ᵥ y)
    change M = R b z * ((R b z)ᵀ * M * (R b z)ᵀᵀ) * (R b z)ᵀ
    rw [Matrix.transpose_transpose, ← mul_assoc, ← mul_assoc, R_mul_transpose,
      one_mul, mul_assoc, R_mul_transpose, mul_one]
  rw [d, Matrix.mulVec_mulVec, transpose_mul_R, Matrix.one_mulVec]

end Transport
end Ell

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
