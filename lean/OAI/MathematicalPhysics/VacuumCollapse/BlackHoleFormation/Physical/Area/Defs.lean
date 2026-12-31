module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Area.Base

/-!
# Horizon area on Cauchy slices: statements

These are geometric certificates giving the area claims, without choices of conventions for
Riemannian Hausdorff area or non-smooth surfaces.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Area

set_option autoImplicit false
noncomputable section

open SmoothBranching
open Set Filter
open scoped Topology ContDiff Matrix

variable {M : Mfd 4} (g : Lor M) (U : Set M)

/-- Compact, locally a finite union of pieces of 2D Lipschitz graphs (over possibly different
planes). Implies finite Hausdorff 2-measure on any smooth spacelike slice containing A. -/
def Small (A : Set M) : Prop :=
  IsCompact A ∧ ∀ x ∈ A, ∃ (I : Type) (_ : Finite I) (P : I → Set M),
    (∀ᶠ y in 𝓝 x, y ∈ A → y ∈ ⋃ i, P i) ∧

    ∀ i, ∃ L : V 4 →ₗ[ℝ] V 2, ∀ y ∈ P i, ∀ z ∈ P i,
      ‖M.chart x y - M.chart x z‖ ≤ ‖L (M.chart x y - M.chart x z)‖

/-- Lower bound N on the Hausdorff area on a spacelike slice, witnessed by projection to a plane
(nonexpansive on secants locally when lengths are measured at the base point). -/
def Large (N : ℝ) (A : Set M) : Prop :=
  ∃ D ⊆ A, ∃ f : M → V 2, ENNReal.ofReal N ≤ MeasureTheory.volume (f '' D) ∧
    ∀ x ∈ D, ∀ᶠ p in 𝓝 (x,x), p.1 ∈ D → p.2 ∈ D →
      let v := M.chart x p.1 - M.chart x p.2
      let w := f p.1 - f p.2
      w ⬝ᵥ w ≤ bil (g.mat x) v v

variable (E : Set M)

/-- Area finite in the middle regime B < b < C. -/
def MiddleUpper : Prop := ∀ S, Slice g U S → Small (S ∩ E)

/-- Area diverges along late slices; applies in particular to every Cauchy temporal foliation. -/
def MiddleLower : Prop :=
  ∀ N, ∃ K ⊆ U, IsCompact K ∧ ∀ S, Slice g U S → K ⊆ g.chronPast U S →
    Large g N (S ∩ E)

/-- Squared area density on the sphere, in designated charts. -/
def densitySq (f : sph 2 → M) (x : sph 2) : ℝ :=
  (pull (g.mat (f x)) (jac (sph 2) M f x)).det

/-- For b ≥ C the supremum of section areas equals the area of k, the final Kerr cut metric.

Upper bound: C¹ parametrizations onto the section except we allow the images to include some
non-horizon points too, and require coverage already on a locus where squared area density is
at most Kerr + ε. Multiple coverage allowed. Lower bound: injective C¹ parametrizations in
some section with squared density ≥ Kerr − ε; can restrict to compact subsets of punctured
sphere. Densities in designated charts throughout; smooth round area density in these charts
is bounded above and below. -/
structure EndArea (k : sph 2 → Mat 2 2) : Prop where
  upper : ∀ S, Slice g U S → ∀ ε : ℝ, 0 < ε →
    ∃ (D : Set (sph 2)) (f : sph 2 → M), IsOpen D ∧ MapsTo f D S ∧
      (∀ x ∈ D, CdAt (sph 2) M 1 f x) ∧
      S ∩ E ⊆ f '' {x ∈ D | densitySq g f x ≤ (k x).det + ε}
  lower : ∀ ε : ℝ, 0 < ε →
    ∃ D : Set (sph 2), Dᶜ.Subsingleton ∧ ∀ K ⊆ D, IsCompact K →
      ∃ S, Slice g U S ∧ ∃ f : sph 2 → M, InjOn f K ∧ MapsTo f K E ∧
        ∀ x ∈ K, CdAt (sph 2) M 1 f x ∧ (∀ᶠ y in 𝓝 x, f y ∈ S) ∧
          (k x).det - ε ≤ densitySq g f x

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Area
