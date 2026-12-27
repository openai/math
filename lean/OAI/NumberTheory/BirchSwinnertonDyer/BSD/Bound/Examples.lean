module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic

@[expose] public section
/-! A few tests/examples of `growth_bound`. -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Bound
variable {α β : Type*} {u f g : α → ℝ}
example : Lin u u := by growth_bound
example : Poly u (fun i => u i * 2 + |u i|^3) := by growth_bound
example : Moderate u (fun i => Real.exp (u i ^ 2)) := by growth_bound
example (h : Moderate u f) : Poly u (fun i => ell (f i)) := by growth_bound
example (h : Moderate u f) :
    Poly (fun i : α × ℤ => |u i.1| + ell i.2) (fun i => ell (f i.1 * i.2)) := by growth_bound
example (h : Poly u f) (P : Growth) : Poly u (fun i => P (f i)) := by growth_bound
example (h : Poly u f) (P : Growth) (r : β → α) :
    Poly (fun i => u (r i)) (fun i => P (f (r i))) := by growth_bound
example (h : Poly u f) (P : Growth) (r : β → α) :
    Moderate (fun i => ell (u (r i))) (fun i => P (f (r i))) := by growth_bound
example (h : Poly u f) : Poly u (f + f) := by growth_bound

end OAI.NumberTheory.BirchSwinnertonDyer
