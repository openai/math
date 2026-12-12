import OAI.CategoryTheory.PointedTensorProduct
import OAI.Geometry.ExoticSphere.Charge.UnitRetracts
import OAI.Geometry.Skein.VacuumPlacement.Algebras

/-!
Unit retractions for individual slots combine under tensor products.
-/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open scoped OAI.CategoryTheory.BigradedDG.Morita
open OAI.CategoryTheory.BigradedDG.Morita.Pointed

variable {X Y Z X' Y' Z' : PointedCategory}

lemma CategoryTheory.BigradedDG.Morita.Pointed.KernelClass.Refines.tensor {a b : KernelClass X Y}
    {a' b' : KernelClass X' Y'}
    (f : a ≪ᶜ b) (g : a' ≪ᶜ b') : a.tensor a' ≪ᶜ b.tensor b' := by
  induction a using KernelClass.ind
  induction a' using KernelClass.ind
  induction b using KernelClass.ind
  induction b' using KernelClass.ind
  obtain ⟨f⟩ := KernelClass.refines_iff.mp f
  obtain ⟨g⟩ := KernelClass.refines_iff.mp g
  rw [← KernelClass.tensor_eq, ← KernelClass.tensor_eq]
  exact KernelClass.refines (f.externalTensor g)

namespace Geometry.ExoticSphere.Charge.ExteriorAction

lemma HasUnitRetract.box {f : PointedFunctor X Y} {g : PointedFunctor X' Y'}
    {d : PointedFunctor X Z} {e : PointedFunctor X' Z'}
    (h : HasUnitRetract f d) (k : HasUnitRetract g e) :
    HasUnitRetract (f.tensor g) (d.tensor e) := by
  rw [HasUnitRetract, restrictionProjector, PointedFunctor.rightAdjoint_tensor,
      PointedFunctor.rightAdjoint_tensor, PointedFunctor.kernel_tensor,
      PointedFunctor.kernel_tensor,
    KernelClass.compose_tensor, KernelClass.compose_tensor, KernelClass.compose_tensor, KernelClass.unit_tensor]
  exact KernelClass.Refines.tensor h k

lemma HasUnitRetract.pre {f : PointedFunctor X Y} {d : PointedFunctor X Z} (h : HasUnitRetract f d)
    (w : PointedFunctor X' X) (e : w.rightAdjoint ≫ᶜ w.kernel = KernelClass.unit _) :
    HasUnitRetract (w ≫ᵥ f) (w ≫ᵥ d) := by
  have we {T} (c : CategoryTheory.BigradedDG.Morita.Pointed.KernelClass X T) : w.rightAdjoint ≫ᶜ w.kernel ≫ᶜ c = c := by
    rw [← KernelClass.assoc, e, KernelClass.unit_compose]
  simpa only [HasUnitRetract, restrictionProjector, PointedFunctor.rightAdjoint_compose,
      PointedFunctor.kernel_compose, KernelClass.assoc, we] using h

lemma HasUnitRetract.cancel {f : PointedFunctor X Y} {d : PointedFunctor X Z}
    {w : PointedFunctor Z Z'} (h : HasUnitRetract f (d ≫ᵥ w)) (ff : w.FullyFaithful) :
    HasUnitRetract f d := by
  have we {T} (c : CategoryTheory.BigradedDG.Morita.Pointed.KernelClass Z T) : w.kernel ≫ᶜ w.rightAdjoint ≫ᶜ c = c := by
    rw [← KernelClass.assoc, ff.kernel_rightAdjoint, KernelClass.unit_compose]
  simpa only [HasUnitRetract, restrictionProjector, PointedFunctor.rightAdjoint_compose,
      PointedFunctor.kernel_compose, KernelClass.assoc, we] using h

variable {C D : Morita.DGAlgebra}

private lemma box_corner_gen (A B : Morita.DGAlgebra) :
    ((alg A).tensor (alg B)).basepointInclusion.rightAdjoint ≫ᶜ
      ((alg A).tensor (alg B)).basepointInclusion.kernel = KernelClass.unit _ := by
  rw [← KernelClass.unit_compose (((alg A).tensor (alg B)).basepointInclusion.rightAdjoint ≫ᶜ _)]
  apply ((alg A).tensor (alg B)).fullyFaithful_basepointInclusion.rightAdjoint_kernel
  rintro ⟨⟨⟩, ⟨⟩⟩
  exact ⟨_, _, PointedFunctor.represents_basepoint _, PointedFunctor.represents_unit _ _⟩

lemma box_corner (X Y : PointedCategory) :
    ((alg X.basepointEnd).tensor (alg Y.basepointEnd)).basepointInclusion ≫ᵥ
      X.basepointInclusion.tensor Y.basepointInclusion =
      (X.tensor Y).basepointInclusion := by
  -- Box of two inclusions.
  let b : Unit × Unit → X × Y := fun _ => (X.basepoint, Y.basepoint)
  have e :
      X.basepointInclusion.tensor Y.basepointInclusion = ((X.A ⊠ Y.A).inclusion b).pointed
        ((), ()) := rfl
  let x := (X.tensor Y).A.inclusionFunctor b
  let y :=
    ((alg X.basepointEnd).tensor (alg Y.basepointEnd)).A.inclusionFunctor (fun _ : Unit => ((), ()))
  rw [e]
  exact (PointedFunctor.strict_comp (X := alg (X.basepointEnd ▪ Y.basepointEnd))
    (Y := (alg X.basepointEnd).tensor (alg Y.basepointEnd)) (Z := X.tensor Y)
    y x rfl rfl).symm

lemma HasUnitRetract.prod {d : Morita.AlgebraMorphism X.basepointEnd C}
    {e : Morita.AlgebraMorphism Y.basepointEnd D}
    (h : HasUnitRetract X.basepointInclusion (d.pointed ()))
      (k : HasUnitRetract Y.basepointInclusion (e.pointed ())) :
    HasUnitRetract (X.tensor Y).basepointInclusion ((Morita.AlgebraMorphism.prod d e).pointed
        ()) := by
  have w := (h.box k).pre _ (box_corner_gen X.basepointEnd Y.basepointEnd)
  rw [box_corner, ← PointedFunctor.pointedFunctor_tensor,
      ← PointedFunctor.onBasepointEnd_basepointInclusion,
    PointedFunctor.onBasepointEnd_pointedFunctor, Morita.AlgebraMorphismClass.asPointedFunctor_ofMorphism] at w
  exact w.cancel ((alg C).tensor (alg D)).fullyFaithful_basepointInclusion

end Geometry.ExoticSphere.Charge.ExteriorAction

end

end OAI
