module

public import OAI.NumberTheory.Langlands.Arrows.Atlas
public import OAI.NumberTheory.Langlands.Arrows.Scene.Indicators.Pack
public import OAI.NumberTheory.Langlands.AR.Basic
public import OAI.NumberTheory.Langlands.FlagDegree

/-!
# Degrees on full flags
-/

public section
namespace OAI.NumberTheory.Langlands.Arrows.Atlas

open Geometry.Langlands

variable {I : Type} {n : I → ℝ} {C : Ac.{0}} [AtlasTheorem] [RecognitionAPI.{0}]
variable (A : Atlas n C)
variable (g : A.gen.Indicators) (w : ∀ v, (A.loc v).Windows)

/-- A flag degree extending the valuation of the atlas has indicator degree
equal to that of the resulting arithmetic system. -/
theorem degree_eq {X : C} (d : FlagDegree (Sb (g.gen X)))
    (h : ∀ x : A.gen.P X, d (g.pack x) = A.d X x) :
    (A.present g w).degree X = d.degree := by
  have e (u : Sb (g.gen X)) : (A.present g w).degree X u = d (.ind u) := by
    rw [← g.pack_read, h]
    rfl
  exact Degree.ext (fun u => (e u).trans (FlagDegree.degree_apply_of_exists ⟨_, e⟩ u).symm)

end OAI.NumberTheory.Langlands.Arrows.Atlas
