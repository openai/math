module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.RenewalWage
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Ratio
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.UnitMask
import OAI.NumberTheory.Langlands.LatticeModifications.Revenue.Unit
import OAI.NumberTheory.Langlands.ULPlan.Complete

/-! Recipe honors box criterion for unary collections. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open LatticeModifications PIT Cube Filter Cuisine Supply
open scoped Ac Topology

variable {I : Type} {M : Machine I} [Serre.Available.{0}]
  {p : Lamps M} {n : ℕ} {U : UFrame I} [U.CI]

def Tests (U : UFrame I) (p : Lamps M) (B : Box M n)
    (K : ∀ v, Sb (meal U p (B.obj v))) :=
  ∀ k, LayerTest (fun v => meal U p (B.obj v)) (fun v t g => mealMap U p (B.edge v t g))
    K (fun _ => ⊥) k

def Holistic (U : UFrame I) (p : Lamps M) (B : Box M n) :=
  let d := diff (fun v => meal U p (B.obj v)) (fun v t g => mealMap U p (B.edge v t g))
  ∀ k, d k ≫ₐ d (k+1) = 0

theorem marks {r : Recipe U p (Set Unit)} {wide}
    {B : Box M n} {x : Vtx n → Qty} (b : Vtx n → ℚ)
    (z : ∀ v, r.k (x v) (B.obj v) ∅ = ⊤)
    (pay : ∀ v t g i, (mealMap U p (B.edge v t g)).push (r.k (x v) (B.obj v) i)
      ≤ r.k (x t) (B.obj t) i)
    (dd : Holistic U p B)
    (full : Tests U p B (fun _ => ⊤))
    (val : Tests U p B (fun v => r.k (x v) (B.obj v) Set.univ)) :
    (r.wage wide).Honors B x b := by
  refine ⟨fun v t g => ⟨pay v t g,le_top⟩,?_⟩
  intro Ω k
  have : Tests U p B (fun v => r.k (x v) (B.obj v) Ω) := by
    rcases Revenue.unit_cases Ω with rfl | rfl
    · rw [show (⊥ : Set Unit) = ∅ from rfl, funext z]
      exact full
    · exact val
  refine quotient_gap (ratio (full _) (this _) (dd _)) (fun v => (r.total Ω _ _).β Ω)
    (fun v => (collect_unit (z v) _).1)
    (fun v => (collect_unit (z v) _).2) ?_
  intro s t g
  have : LengthComplete (bowl U p).C := inferInstanceAs (LengthComplete (plank U p).cat)
  exact ((unit_assembly (z s) Ω).choose_spec.comm
    (unit_assembly (z t) Ω).choose_spec (pay s t g) Ω).symm

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
