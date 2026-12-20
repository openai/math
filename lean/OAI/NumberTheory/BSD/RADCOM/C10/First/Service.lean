module

public import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Service
public import OAI.NumberTheory.BSD.RADCOM.C10.Wing.Service
import OAI.NumberTheory.BSD.RADCOM.C10.First.Average
import OAI.NumberTheory.BSD.RADCOM.HMat.LDL
import OAI.NumberTheory.BSD.RADCOM.HMat.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# First variation

Collect the results and derive quadraticity from the positive-cone derivative formula.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Set
open scoped RealInnerProductSpace

variable {D : Type} [Fintype D]

lemma represent (d : HMat D → ℝ)
    (da : ∀ X Y, 0 ≤ X → 0 ≤ Y → d (X + Y) = d X + d Y)
    (ds : ∀ c : ℝ, ∀ X, 0 ≤ c → 0 ≤ X → d (c • X) = c * d X) :
    ∃ Q : HMat D, ∀ X, 0 ≤ X → d X = ⟪Q, X⟫ := by
  have h (X : HMat D) : ∃ A B : HMat D, 0 ≤ A ∧ 0 ≤ B ∧ X = A - B :=
    ⟨_,_, smul_nonneg (norm_nonneg X) zero_le_one, sub_nonneg.mpr X.le_norm_smul_one, by abel⟩
  choose A B hA hB he using fun X => h X
  let f X := d (A X) - d (B X)
  have e (X Y : HMat D) (hx : 0 ≤ X) (hy : 0 ≤ Y) : f (X-Y) = d X - d Y := by
    unfold f
    rw [sub_eq_sub_iff_add_eq_add,
      ← da _ _ (hA _) hy, ← da _ _ hx (hB _), ← sub_eq_sub_iff_add_eq_add.mp (he (X-Y))]
  let L : HMat D →ₗ[ℝ] ℝ := {
    toFun := f
    map_add' := by
      intro X Y
      obtain ⟨X,U,hx,hu,rfl⟩ := h X
      obtain ⟨Y,V,hy,hv,rfl⟩ := h Y
      rw [e _ _ hx hu, e _ _ hy hv, sub_add_sub_comm, e _ _ (add_nonneg hx hy)
        (add_nonneg hu hv), da _ _ hx hy, da _ _ hu hv, sub_add_sub_comm]

    map_smul' := by
      intro c X
      obtain ⟨X,Y,hx,hy,rfl⟩ := h X
      change f _ = c * _
      rw [e _ _ hx hy]
      rcases le_total 0 c with hc | hc
      · rw [smul_sub, e _ _ (smul_nonneg hc hx) (smul_nonneg hc hy),
          ds _ _ hc hx, ds _ _ hc hy, mul_sub]
      · rw [← neg_smul_neg, neg_sub, smul_sub]
        replace hc := neg_nonneg.mpr hc
        rw [e _ _ (smul_nonneg hc hy) (smul_nonneg hc hx),
          ds _ _ hc hy, ds _ _ hc hx]
        ring
  }
  obtain ⟨Q,hQ⟩ := (InnerProductSpace.toDual ℝ (HMat D)).surjective L.toContinuousLinearMap
  refine ⟨Q, fun X hx => ?_⟩
  change _ = InnerProductSpace.toDual ℝ _ Q X
  rw [hQ]
  have h0 : d 0 = 0 := by simpa using ds 0 X le_rfl hx
  change d X = f X
  simpa [h0] using (e X 0 hx le_rfl).symm

variable {s : Kit} {Ω : Samples} {C : Type} {a : D → C}

lemma Stage.slope_from_lists (S : Stage s Ω a) (Z : HMat D) (K : S.Tpl)
    (h : ∀ {ι : Type} [Fintype ι] (x : ι → QCol D),
        HasDerivWithinAt (fun δ : ℝ => S.ρ (Z + δ • ∑ i, (x i).cov) K)
          (∑ i, S.h Z (x i) K) (Ici 0) 0) :
    ∃ Q, S.Slope Z K Q := by
  let f (X : HMat D) (δ : ℝ) := S.ρ (Z + δ • X) K
  let d X := derivWithin (f X) (Ici 0) 0
  have e {ι : Type} [Fintype ι] (x : ι → QCol D) :
      d (∑ i, (x i).cov) = ∑ i, S.h Z (x i) K :=
    (h x).derivWithin (uniqueDiffWithinAt_Ici _)
  have hd (X) (hx : 0 ≤ X) : HasDerivWithinAt (f X) (d X) (Ici 0) 0 := by
    obtain ⟨x,rfl⟩ := HMat.exists_sum_cov_fintype hx
    rw [e]; exact h x
  have add X Y (hx : 0 ≤ X) (hy : 0 ≤ Y) : d (X+Y) = d X + d Y := by
    obtain ⟨x,rfl⟩ := HMat.exists_sum_cov_fintype hx
    obtain ⟨y,rfl⟩ := HMat.exists_sum_cov_fintype hy
    rw [e x,e y]
    simpa [Fintype.sum_sum_type] using e (Sum.elim x y)

  have sm (c : ℝ) (X) (hc : 0 ≤ c) (hx : 0 ≤ X) : d (c • X) = c * d X := by
    have scale : HasDerivWithinAt (fun t => t * c) c (Ici 0) 0 := by
      simpa using ((hasDerivWithinAt_id (0 : ℝ) (Ici 0)).mul_const c)
    have outer : HasDerivWithinAt (f X) (d X) (Ici 0) (0 * c) := by
      rw [zero_mul]; exact hd X hx
    change derivWithin (f (c • X)) _ _ = _
    rw [show f (c • X) = f X ∘ (fun t => t*c) by ext; simp [f, smul_smul], mul_comm]
    exact (outer.comp 0 scale (fun _ ht => mul_nonneg ht hc)).derivWithin
      (uniqueDiffWithinAt_Ici _)
  obtain ⟨Q,hQ⟩ := represent d add sm
  refine ⟨Q, fun x => ?_, fun {Y} hy => ?_⟩
  · rw [← HMat.inner_cov, ← hQ _ x.cov_nonneg]
    simpa using (e (fun _ : Unit => x)).symm
  · rw [← hQ _ hy]; exact hd Y hy

public theorem firstVarService [h : RotorService] : FirstVarService where
  out s _ := by
    let := h.out s
    exact {
      toCostLimit := costLimit
      slope_upper := fun S _ hZ U _ _ x => S.list_upper x hZ U
      slope_ker := fun S _ hZ U hU _ _ t α _ hg =>
        S.slope_from_lists _ _ (fun x => S.list_kernel x hZ U hU t α hg)
    }

end OAI.NumberTheory.BSD.RADCOM.C10
