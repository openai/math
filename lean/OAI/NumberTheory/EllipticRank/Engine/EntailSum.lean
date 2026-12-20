module
public import OAI.NumberTheory.EllipticRank.Engine.EntailLinear

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

open HX
variable {s : AlphabetH} {G : Scale} {B : Budget G s}
  {a : Target s} {M : Market B} {g h k : Guard s}
variable {o : Obs G}

variable {I : NSA.Obj.{0}} (z : I ⟶ᵢ exprs a)

@[simp] theorem Expr.sum_bot : sum ⊥ z = 0 := by standardize; simp

theorem Expr.sum_insert (t : HFinset I) (i) (n : i ∉ t) :
    sum (t ⊔ {i}) z = z i + sum t z := by
  classical
  rw [sup_comm]
  standardize with n
  simp [n]

theorem Expr.sum_single (t : HFinset I) (i) (m : i ∈ t) (h : ∀ j, j ≠ i → z j = 0) :
    sum t z = z i := by
  standardize with m h
  exact Finset.sum_eq_single_of_mem _ m fun j _ => h j

namespace Market.Knows

variable {r : Sensor a} {x y : Expr a} {d : ℝˢ}

/-- Adding a known value doesn't change the cost of a test (up to `o`-vanishing). -/
theorem cost_add (p : M.Knows o g {see r d x}) (hy : B.Good y) :
    o.Vanish (M.cost (g ⊔ {see r d (x+y)}) - M.cost (g ⊔ {see r d y})) := by
  have l := p.left.sup (Budget.see_ok p.sense p.offset (p.good.add hy))
  have r := p.left.sup (Budget.see_ok p.sense p.offset hy)
  apply reciprocal
  · refine (of_le l le_sup_left).both ?_
    simpa using (of_le l le_sup_right).sub (p.up l le_sup_left)
  · exact (of_le r le_sup_left).both ((p.up r le_sup_left).add (of_le r le_sup_right))

/-- Can add known values even for `o`-small arity. Telescope prices along partial sums. -/
theorem sum [o.q.Small I] (hg : B.Ok g) (hr : B.sense r) (md : G.Mod d)
    (t : HFinset I) (p : ∀ i, M.Knows o g {see r d (z i)}) :
    M.Knows o g {see r d (Expr.sum t z)} := by
  have := o.small I
  have good (s) := B.good_sum s z (fun i => (p i).good)
  have ok (s) := Budget.see_ok hr md (good s)
  refine ⟨hg,ok t,?_⟩
  have e := sweepAny o t inferInstance
    (fun s _ => M.pay (g ⊔ {see r d (Expr.sum s z)}) (hg.sup (ok s))) (by
      intro s _ i _ n
      unfold pay
      rw [Expr.sum_insert _ _ _ n]
      exact (p i).cost_add (good s))
  unfold pay at e
  rw [Expr.sum_bot,(null hg hr md).exactTop] at e
  exact e
