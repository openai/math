module

public import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Shear.Slide
public import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.RowProj
public import OAI.NumberTheory.BSD.RADCOM.EC.C11.Shear

/-!
# Shear expansion of surface-tested bundles

Use the surface shear identity after binary projection of rows.
-/

public section

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Spectrum
open CategoryTheory AG AG.Space C11EC
open scoped Matrix

variable {I : Type} (B : BiDir) (ε : I → ℤ)
variable [Fintype I]

lemma project_slide (n : ℤ) :
    (B.slide n).subst ≫ aff 0 (rowProj ε)ᵀ =
    (B.subst ≫ aff 0 (rowProj ε)ᵀ) +
      n • (markG (Channel.ofInt ε) (fun i => axis (i,0)) ≫ path 0 B.w) := by
  apply axes_ext
  intro j
  have sub (A : BiDir) : (A.subst ≫ aff 0 (rowProj ε)ᵀ) ≫ axis j =
      ∑ i, ε i • (A.z j • axis (i,0) + A.w j • axis (i,1)) := by
    simp [Category.assoc, comp_row, Fintype.sum_prod_type, rowProj_apply,
      ite_smul, BiDir.subst_axis]
  rw [sub, (additive_axis j).add_comp, (additive_axis j).zsmul_comp, sub,
    Category.assoc, path_axis, comp_stepM, Pi.zero_apply, tor_zero, zero_add,
    markG_ofInt, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [BiDir.slide_z, BiDir.slide_w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  module

variable {κ : Type} [Fintype κ] [DecidableEq κ]

private lemma pull_shear {X : Space KB} (x : X ⟶ surf) (y : X ⟶ M)
    {U : Bundle surf κ} {R : BMat} (h : Shear R U) (z : BVec) :
    ∃ F, ∀ n : ℤ, ∃ g ∈
      (U.pull (x + (n * R.det) • (y ≫ path 0 z))).hom
        ((U.pull x).twist
          (n • F - (n^2 * R.det * qval R.adjugate z) • theta.pull y)),
      IsUnit g := by
  let p := x.pair y
  have e : p ≫ fst _ _ = x := rfl
  have e' : p ≫ snd _ _ = y := rfl
  obtain ⟨L,hL⟩ := h z
  refine ⟨L.pull p, fun n => ?_⟩
  obtain ⟨f,hf,ef⟩ := hL n
  have w := Bundle.comap_mem p hf
  rw [← bundle_pull_comp, Hom.comp_add, Hom.comp_zsmul, ← Category.assoc, e, e',
    Bundle.pull_twist, ← bundle_pull_comp, e, Line.pull_sub, Line.pull_zsmul,
    Line.pull_zsmul, ← Line.pull_comp, e'] at w
  exact ⟨_, w, ef.map (RingHom.mapMatrix p.comap.toRingHom)⟩

theorem slides_row {U : Bundle surf κ} {R : BMat} (h : Shear R U) :
    Slides (U.pull (aff 0 (rowProj ε)ᵀ)) B R.det
      ((-(R.det * qval R.adjugate B.w)) • FreeAbelianGroup.of (Channel.ofInt ε)) := by
  obtain ⟨F,hF⟩ := pull_shear (B.subst ≫ aff 0 (rowProj ε)ᵀ)
    (markG (Channel.ofInt ε) (fun i => axis (i,0))) h B.w
  refine ⟨F, fun n => ?_⟩
  rw [← bundle_pull_comp, ← bundle_pull_comp, project_slide, map_zsmul, axisLine_of,
    neg_smul, smul_neg, smul_smul, ← mul_assoc, ← sub_eq_add_neg]
  exact hF n

end OAI.NumberTheory.BSD.RADCOM.C11.Spectrum
