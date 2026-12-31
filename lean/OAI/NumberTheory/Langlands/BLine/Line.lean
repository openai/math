module

public import Mathlib.Analysis.Normed.Field.Ultra

/-!
# The Berkovich affine line

An elementary model by distance-to-center, sufficient over an algebraically closed field.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

/-- A point of the Berkovich line, represented by its distances to classical points. -/
structure BLine (K : Type*) [NontriviallyNormedField K] where
  toFun : K → ℝ
  nonneg : ∀ a, 0 ≤ toFun a
  le_max : ∀ a b, toFun a ≤ max (toFun b) (dist b a)
  dist_le : ∀ a b, dist a b ≤ max (toFun a) (toFun b)

namespace BLine

variable {K : Type*} [NontriviallyNormedField K]

instance : CoeFun (BLine K) (fun _ => K → ℝ) := ⟨toFun⟩

theorem toFun_injective : Function.Injective (toFun (K := K)) := by
  rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ rfl
  rfl

@[ext]
theorem ext {x y : BLine K} (h : ∀ a, x a = y a) : x = y :=
  toFun_injective (funext h)

instance : TopologicalSpace (BLine K) :=
  .induced (fun x => (x : K → ℝ)) inferInstance

variable [IsUltrametricDist K]

/-- A classical point. -/
def pt (z : K) : BLine K where
  toFun := dist z
  nonneg _ := dist_nonneg
  le_max _ _ := dist_triangle_max _ _ _
  dist_le a b := by
    rw [dist_comm z a]
    exact dist_triangle_max _ _ _

@[simp]
theorem pt_apply (z a : K) : pt z a = dist z a := rfl

omit [IsUltrametricDist K] in
/-- Move toward infinity until radius at least `r`. -/
def expand (x : BLine K) (r : ℝ) : BLine K where
  toFun a := max (x a) r
  nonneg _ := (x.nonneg _).trans (le_max_left _ _)
  le_max a b := max_le
    ((x.le_max a b).trans (max_le_max (le_max_left _ _) le_rfl))
    ((le_max_right _ _).trans (le_max_left _ _))
  dist_le a b := (x.dist_le a b).trans (max_le_max (le_max_left _ _) (le_max_left _ _))

/-- Outer boundary point of the disk of radius `r` about `a`.
Also works for `r ≤ 0`, returning `pt a`. -/
def gauss (a : K) (r : ℝ) : BLine K :=
  (pt a).expand r

@[simp]
theorem gauss_apply (a : K) (r : ℝ) (b : K) :
    gauss a r b = max (dist a b) r := rfl

open Filter Topology in
/-- Classical points near `x`. -/
def cn (x : BLine K) : Filter K :=
  comap pt (𝓝 x)

end BLine
end OAI.NumberTheory.Langlands
