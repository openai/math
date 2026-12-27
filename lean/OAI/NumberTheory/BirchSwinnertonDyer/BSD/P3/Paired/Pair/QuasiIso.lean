module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Exact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Homotopy
public import OAI.NumberTheory.BirchSwinnertonDyer.KernelQI
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Pivot criterion for quasi-isomorphism

If a paired map has invertible pivots on its kernel and cokernel (lane-wise
test), the corresponding map of ordinary complexes is a quasi-isomorphism.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

noncomputable section

namespace BSD.P3.Paired.Pair

variable {C I : Type*} [Category C] [Abelian C] [AddCommGroup I] [One I]
    {X Y : Pair C I} (f : X ⟶ Y)

/-! ### Comparing kernel and cokernel pivots -/

def kernelLaneIso (i : I) : (kernel f).R i ≅ kernel (f.f i) :=
  PreservesKernel.iso (eval C i) f

@[reassoc]
lemma kernelLaneIso_ι (i : I) :
    (kernelLaneIso f i).hom ≫ kernel.ι (f.f i) = (kernel.ι f).f i := by
  unfold kernelLaneIso
  rw [PreservesKernel.iso_hom]
  exact kernelComparison_comp_ι ..

def cokernelLaneIso (i : I) : (cokernel f).R i ≅ cokernel (f.f i) :=
  PreservesCokernel.iso (eval C i) f

@[reassoc]
lemma π_cokernelLaneIso (i : I) :
    cokernel.π (f.f i) ≫ (cokernelLaneIso f i).inv = (cokernel.π f).f i := by
  unfold cokernelLaneIso
  rw [PreservesCokernel.iso_inv]
  exact π_comp_cokernelComparison f (eval C i)

/-- Induced pivot on a single kernel lane. -/
abbrev kernelPivot (i : I) : kernel (f.f i) ⟶ kernel (f.f i) :=
  kernel.map _ _ _ _ (f.comm.p i)

/-- Induced pivot on a single cokernel lane. -/
abbrev cokernelPivot (i : I) : cokernel (f.f i) ⟶ cokernel (f.f i) :=
  cokernel.map _ _ _ _ (f.comm.p i)

@[reassoc]
lemma kernelLaneIso_p (i : I) :
    (kernelLaneIso f i).hom ≫ kernelPivot f i =
      (kernel f).blocks.p i ≫ (kernelLaneIso f i).hom := by
  rw [← cancel_mono (kernel.ι (f.f i)), Category.assoc, kernel.lift_ι, kernelLaneIso_ι_assoc,
      Category.assoc, kernelLaneIso_ι]
  exact (kernel.ι f).comm.p i

@[reassoc]
lemma cokernelLaneIso_p (i : I) :
    (cokernelLaneIso f i).inv ≫ (cokernel f).blocks.p i =
      cokernelPivot f i ≫ (cokernelLaneIso f i).inv := by
  rw [← cancel_epi (cokernel.π (f.f i)), π_cokernelLaneIso_assoc,
    cokernel.π_desc_assoc, Category.assoc, π_cokernelLaneIso]
  exact (cokernel.π f).comm.p i

lemma isIso_kernelPivot_iff (i : I) :
    IsIso (kernelPivot f i) ↔ IsIso ((kernel f).blocks.p i) := by
  rw [← isIso_comp_left_iff (kernelLaneIso f i).hom, kernelLaneIso_p, isIso_comp_right_iff]

lemma isIso_cokernelPivot_iff (i : I) :
    IsIso (cokernelPivot f i) ↔ IsIso ((cokernel f).blocks.p i) := by
  rw [← isIso_comp_right_iff _ (cokernelLaneIso f i).inv,
      ← cokernelLaneIso_p, isIso_comp_left_iff]

/-! ### Criterion -/

lemma quasiIso_complexFunctor
    (hk : ∀ i, IsIso (kernelPivot f i))
    (hc : ∀ i, IsIso (cokernelPivot f i)) :
    QuasiIso ((complexFunctor C I).map f) := by
  simp only [isIso_kernelPivot_iff] at hk
  simp only [isIso_cokernelPivot_iff] at hc
  apply HomologicalComplex.quasiIso_of_kernel_cokernel
  · intro i
    exact ((kernel f).acyclic (std _) i).of_iso (PreservesKernel.iso (complexFunctor C I) f)
  · intro i
    exact ((cokernel f).acyclic (std _) i).of_iso (PreservesCokernel.iso (complexFunctor C I) f)

lemma quasiIso_complexMap'_iff (s : Sums X.R) (t : Sums Y.R) :
    QuasiIso (complexMap' s t f) ↔ QuasiIso ((complexFunctor C I).map f) := by
  rw [← quasiIso_iff_comp_right _ (Y.changeSums t (std _)).hom,
      changeSums_naturality s t f (std _), quasiIso_iff_comp_left]
  rfl

/-- If all kernel and cokernel pivots are invertible,
the assembled map is a quasi-isomorphism. -/
lemma quasiIso_complexMap' (s : Sums X.R) (t : Sums Y.R) (f : X ⟶ Y)
    (hk : ∀ i, IsIso (kernelPivot f i))
    (hc : ∀ i, IsIso (cokernelPivot f i)) :
    QuasiIso (complexMap' s t f) :=
  (quasiIso_complexMap'_iff ..).2 (quasiIso_complexFunctor f hk hc)

lemma isIso_kernelPivot_of_mono (i : I) [Mono (f.f i)] : IsIso (kernelPivot f i) :=
  (isZero_kernel_of_mono _).isIso (isZero_kernel_of_mono _) _

lemma isIso_cokernelPivot_of_epi (i : I) [Epi (f.f i)] : IsIso (cokernelPivot f i) :=
  (isZero_cokernel_of_epi _).isIso (isZero_cokernel_of_epi _) _

end BSD.P3.Paired.Pair

end
end OAI.NumberTheory.BirchSwinnertonDyer
