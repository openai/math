module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Chart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.WickDefs

/-!
# Real bills and masked batch bills

These groupings are used in the error estimates in statistical rendering
(especially [V] D4–D5). Here we restrict to real fields on the cylinder,
with subpower costs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra

variable [Freq] {I P : Hy Type} {ι : Type} [Fintype ι]

/-- The real version of `Tariff.CBill`. -/
structure Tariff.RBill (t : Tariff subpow I)
    (tight : Prop) (p : Hy ℝ) (f : Family (I → V 4 → ι → ℝ)) (A : Hy ℝ) : Prop where
  scale : Scale p
  tame : Tame A
  bundle (i : Family I) : CBundle tight p (f i)
  cost : t.CCost (fun i x d => (f i x d : ℂ)) A

/-- Cost in a mask; for real fields with a batch parameter in `P`,
indexed by packets of labels in `I`. -/
def MBill (m : Family (Mask I)) (x : Bool) (tight : Prop) (p : Hy ℝ)
    (f : Family (P → I → V 4 → ι → ℝ)) (A : Hy ℝ) : Prop :=
  (masked subpow m x).RBill tight p (Function.uncurry f) A

namespace MBill

variable {m : Family (Mask I)} {x : Bool} {tight : Prop} {p A : Hy ℝ}
    {f : Family (P → I → V 4 → ι → ℝ)}

theorem rbill (h : MBill m x tight p f A) :
    (masked subpow m x).RBill tight p (Function.uncurry f) A := h

theorem scale (h : MBill m x tight p f A) : Scale p := h.rbill.scale

theorem tame (h : MBill m x tight p f A) : Tame A := h.rbill.tame

theorem bundle (h : MBill m x tight p f A) (i : Family P) (j : Family I) :
    CBundle tight p (f i j) := h.rbill.bundle (i, j)

theorem cost (h : MBill m x tight p f A) :
    (masked subpow m x).CCost (fun k y d => (f k.1 k.2 y d : ℂ)) A := h.rbill.cost

end MBill

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat
