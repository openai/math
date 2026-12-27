module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Cell
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RaysPrism
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Speed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rays.Pressure
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Assembly
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.GuardAPI

/-!
# Exponential rank decay in width AND reach
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4.Ribbon


open Wide _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {C : Context} {I : Type} {u : I → ℝ}

open Depth RCat Atlantic Rays Log


namespace Speed

variable {v : I → ℝ} {X : I → Ribbon} (hx : Speed C u v X)

/-- Joint rank estimate even at arbitrarily thin intervals.
`K` is the budget exponent; `rate` gives the actual budget. -/
lemma shutter {s : I → Times} (hs : ∀ i, IntervalSector (X i).star.face (s i))
    {a b : I → ℝ} (ha : ∀ i, a i ∈ (X i).star.face) (hb : ∀ i, b i ∈ (X i).star.face)
    (ne : ∀ i, a i ≠ b i) {d W c : I → ℝ}
    (hd : ∀ i, 0 ≤ d i) (hw : Moderate u W)
    (e : ∀ i, ∀ t ∈ (X i).times, t ∈ s i →
      |t (a i) - t (b i) - c i| ≤ W i * Real.exp (-d i))
    {p : I → Place ℚ} (hp : Moderate u (fun i => (p i).sizeR))
    {x y : I → ℤ} (mx : Moderate u (fun i => x i)) (my : Moderate u (fun i => y i))
    {θ : ℝ} (hθ : θ < 1) :
    ∃ K : ℝ, ∃ P : Growth, ∀ i,
      RankCat.rk ((((hx.valid i).prism.cut (s i)).localMap (p i)) (y i) (x i)) ≤
        Real.exp (P |u i| - θ * d i - max ((x i : ℝ) - y i) 0 / rate (v i) K) := by
  exact hx.quick_shutter (fun i => (hx.valid i).prism_pure (hs i).isSector) hs ha hb ne hd hw e hp mx my hθ

end Speed
end BSD.P4.Ribbon

end OAI.NumberTheory.BirchSwinnertonDyer
