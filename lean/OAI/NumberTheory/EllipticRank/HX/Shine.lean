module
public import OAI.NumberTheory.RankCircuits.NSA.RTrop
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
open Growth
variable {G : Scale} {x y : ℝˢ} {a b : G.R}

/-- `x` represents residue `a` (hence is moderate). -/
@[trop_unfold] def Shine (x : ℝˢ) (a : G.R) := x =ₐ[G.v] a.val

namespace Shine

theorem mod (hx : Shine x a) : G.Mod x := by trop

theorem res_eq (hx : Shine x a) : G.res x = a := Scale.res_eq hx

theorem of_mod (hx : G.Mod x) : Shine x (G.res x) := Scale.res_approx hx

theorem val (a : G.R) : Shine a.val a := by trop

theorem zero : Shine 0 (0 : G.R) := by rtrop
theorem one : Shine 1 (1 : G.R) := by rtrop
theorem two : Shine 2 (2 : G.R) := by rtrop

theorem neg (hx : Shine x a) : Shine (-x) (-a) := by rtrop

theorem add (hx : Shine x a) (hy : Shine y b) : Shine (x+y) (a+b) := by rtrop

theorem sub (hx : Shine x a) (hy : Shine y b) : Shine (x-y) (a-b) := by rtrop

theorem mul (hx : Shine x a) (hy : Shine y b) : Shine (x*y) (a*b) := by
  unfold Shine at *
  exact hx.mul hy (by trop) (by trop)

theorem div (hx : Shine x a) (hy : Shine y b) (hb : b ≠ 0) : Shine (x/y) (a/b) := by
  have h : ¬G.Tiny y := fun h => hb (by rtrop)
  rw [←hx.res_eq,←hy.res_eq,←Scale.res_div hx.mod hy.mod h]
  exact of_mod (by trop)

end Shine
