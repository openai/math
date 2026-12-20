module
public import Mathlib.Analysis.InnerProductSpace.Dual
public import OAI.NumberTheory.EllipticRank.Apex.Wind.Angular
public import OAI.NumberTheory.RankCircuits.Spectrum.Action

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Wind

open OAI.NumberTheory.RankCircuits
open scoped RealInnerProductSpace

variable (ι : Type) [Fintype ι]

abbrev Chart (S : Scene) (ι : Type) [Fintype ι] := S.Apt (EuclideanSpace ℝ ι)
abbrev Space := FloorSpace (EuclideanSpace ℝ ι)

variable {S : Scene}

abbrev frame {ι : Type} [Fintype ι] (a : Chart S ι) := Spectrum.Frame.ofApt a

/-- Coordinates identifying RC's working Euclidean space with `Mom`. -/
def mom : Space ι ≃L[ℝ] Mom ι :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun x => Option.elim' x.fst x.snd
    invFun := fun y => Scene.xy (y none) (WithLp.toLp _ (y ∘ some))
    left_inv _ := rfl
    right_inv _ := by ext (_|i) <;> rfl
    map_add' _ _ := by ext (_|i) <;> rfl
    map_smul' _ _ := by ext (_|i) <;> rfl
  }

variable {ι}

@[simp] theorem mom_none (p : Space ι) : mom ι p none = p.fst := rfl
@[simp] theorem mom_some (p : Space ι) (i) : mom ι p (some i) = p.snd i := rfl
@[simp] theorem fst_mom_symm (p : Mom ι) : ((mom ι).symm p).fst = p none := rfl
@[simp] theorem snd_mom_symm (p : Mom ι) (i) : ((mom ι).symm p).snd i = p (some i) := rfl

@[simp] theorem radius_mom (p : Space ι) : radius (mom ι p) = ‖p‖ := by
  rw [← sq_eq_sq₀ (radius_nonneg _) (norm_nonneg _), radius_sq, WithLp.prod_norm_sq_eq_of_L2]
  simp [Fintype.sum_option, EuclideanSpace.norm_sq_eq]

variable (ι)

/-- Riesz identification. -/
def dual : Face ι ≃L[ℝ] Space ι :=
  ((mom ι).symm.arrowCongr (.refl ℝ ℝ)).trans
    (InnerProductSpace.toDual ℝ (Space ι)).symm.toContinuousLinearEquiv

variable {ι}

@[simp] theorem dual_inner (a : Face ι) (x : Space ι) :
    ⟪dual ι a, x⟫ = a (mom ι x) := by
  simp [dual]

@[simp] theorem dual_void : dual ι (coord none) = Scene.up _ := by
  apply ext_inner_right ℝ
  intro p
  rw [dual_inner]
  simp [Scene.up, WithLp.prod_inner_apply]

/-- Site in the chart indexed by a linear functional on momentum. -/
def here (a : Chart S ι) (f : Face ι) : S.Site := a.site (dual ι f)

theorem here_vertical (a : Chart S ι) (r : ℝ) :
    here a (r • coord none) = S.core r := by simp [here]

theorem here_add_vertical (a : Chart S ι) (r : ℝ) (f : Face ι) :
    here a (f + r • coord none) = Scene.shift r (here a f) := by
  unfold here
  rw [map_add, map_smul, dual_void, a.site_shift]

end OAI.NumberTheory.EllipticRank.Wind
