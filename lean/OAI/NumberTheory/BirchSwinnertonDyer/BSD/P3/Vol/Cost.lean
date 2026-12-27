module

public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Filter
open scoped ENNReal Topology

universe v u

namespace BSD.P3.Vol

/-- The operator-cost structure of a complete preadditive category. -/
class CostCat (C : Type u) [Category.{v} C] [Preadditive C] where
  ocost {X Y : C} (f : X ⟶ Y) (t : ℝ) : ℝ≥0∞
  ocost_zero {X Y : C} (t : ℝ) : ocost (0 : X ⟶ Y) t = 0
  ocost_neg {X Y : C} (f : X ⟶ Y) (t : ℝ) : ocost (-f) t = ocost f t
  ocost_add {X Y : C} (f g : X ⟶ Y) {s t u : ℝ} (h : Real.exp s + Real.exp t ≤ Real.exp u) :
    ocost (f + g) u ≤ ocost f s + ocost g t
  ocost_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (s t : ℝ) :
    ocost (f ≫ g) (s + t) ≤ ocost f s + ocost g t
  ocost_id (X : C) {t : ℝ} (ht : 0 ≤ t) : ocost (𝟙 X) t = 0
  ocost_mono {X Y : C} (f : X ⟶ Y) {s t : ℝ} (h : s ≤ t) : ocost f t ≤ ocost f s
  ocost_sep {X Y : C} (f : X ⟶ Y) (h : ∀ t : ℝ, ocost f t = 0) : f = 0
  ocost_tendsto {X Y : C} (f : X ⟶ Y) : Tendsto (ocost f) atTop (𝓝 0)
  ocost_series {X Y : C} (f : ℕ → (X ⟶ Y))
      (h : ∀ n, ocost (f (n+1) - f n) (-↑n) ≤ ENNReal.ofReal (Real.exp (-↑n))) :
    ∃ g, ∀ t, Tendsto (fun n => ocost (f n - g) t) atTop (𝓝 0)

export CostCat (ocost ocost_zero ocost_neg ocost_add ocost_comp ocost_id
  ocost_mono ocost_sep ocost_tendsto ocost_series)

attribute [simp] ocost_zero ocost_neg

/-- Compatibility of scalar multiplication with cost. -/
class CostLinear (𝕜 : Type*) [RCLike 𝕜]
    (C : Type u) [Category.{v} C] [Preadditive C] [CostCat C] [Linear 𝕜 C] : Prop where
  ocost_smul {X Y : C} (a : 𝕜) (f : X ⟶ Y) {s t : ℝ}
      (h : ‖a‖ * Real.exp s ≤ Real.exp t) :
    ocost (a • f) t ≤ ocost f s

export CostLinear (ocost_smul)

end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
