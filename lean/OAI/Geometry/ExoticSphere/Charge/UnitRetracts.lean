import OAI.CategoryTheory.BigradedDG.Morita.BasepointSplitting

/-!
We formulate the unit retraction condition on restriction through a denominator extension.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Charge.ExteriorAction
open OAI.CategoryTheory.BigradedDG.Morita.Pointed
  OAI.CategoryTheory.BigradedDG.Morita.Pointed.KernelClass

variable {X Y S D E : PointedCategory}

def restrictionProjector (f : PointedFunctor S X) (d : PointedFunctor S D) : KernelClass X X :=
  f.rightAdjoint ≫ᶜ d.kernel ≫ᶜ d.rightAdjoint ≫ᶜ f.kernel

def HasUnitRetract (f : PointedFunctor S X) (d : PointedFunctor S D) : Prop :=
  unit X ≪ᶜ restrictionProjector f d

variable {f : PointedFunctor S X} {d : PointedFunctor S D}

lemma restrictionProjector_sq (hf : f.FullyFaithful) (hd : d.rightAdjoint ≫ᶜ d.kernel = unit D) :
    restrictionProjector f d ≫ᶜ restrictionProjector f d = restrictionProjector f d := by
  have x (c : KernelClass S X) : f.kernel ≫ᶜ f.rightAdjoint ≫ᶜ c = c := by
    rw [← assoc, hf.kernel_rightAdjoint, unit_compose]
  have y (c : KernelClass D X) : d.rightAdjoint ≫ᶜ d.kernel ≫ᶜ c = c := by
    rw [← assoc, hd, unit_compose]
  simp only [restrictionProjector, assoc, x, y]

namespace HasUnitRetract

lemma extend (h : HasUnitRetract f d) (w : PointedFunctor D E) :
    HasUnitRetract f (d ≫ᵥ w) := by
  have i :=
    ((w.admitsUnit.append (d.rightAdjoint ≫ᶜ f.kernel)).prepend d.kernel).prepend f.rightAdjoint
  simp only [assoc, unit_compose] at i
  refine KernelClass.Refines.trans h ?_
  simpa only [restrictionProjector, PointedFunctor.kernel_compose,
      PointedFunctor.rightAdjoint_compose, assoc] using i

lemma postcomp (h : HasUnitRetract f d) (v : PointedFunctor X Y)
    (gen : v.rightAdjoint ≫ᶜ v.kernel = unit Y) :
    HasUnitRetract (f ≫ᵥ v) d := by
  have i := (show unit X ≪ᶜ restrictionProjector f d from h)
  have g := (i.append v.kernel).prepend v.rightAdjoint
  simpa only [HasUnitRetract, restrictionProjector, PointedFunctor.kernel_compose,
      PointedFunctor.rightAdjoint_compose,
    assoc, unit_compose, gen] using g

lemma along (v : PointedFunctor X Y) (g : PointedFunctor D Y)
    (bc : f.rightAdjoint ≫ᶜ d.kernel = v.kernel ≫ᶜ g.rightAdjoint)
    (bc' : d.rightAdjoint ≫ᶜ f.kernel = g.kernel ≫ᶜ v.rightAdjoint)
    (cabin : unit Y ≪ᶜ g.rightAdjoint ≫ᶜ g.kernel) :
    HasUnitRetract f d := by
  rw [HasUnitRetract, restrictionProjector, ← assoc f.rightAdjoint, bc, bc', assoc]
  have i := (cabin.append v.rightAdjoint).prepend v.kernel
  rw [unit_compose, assoc] at i
  exact v.admitsUnit.trans i

lemma empty (X : PointedCategory) :
    HasUnitRetract (PointedFunctor.unit X) (PointedFunctor.unit X) := by
  simp only [HasUnitRetract, restrictionProjector, PointedFunctor.kernel_unit,
      PointedFunctor.rightAdjoint_unit, compose_unit]
  exact refines_refl _

end HasUnitRetract
end Charge.ExteriorAction

end

end OAI.Geometry.ExoticSphere
