module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Cartoon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.TrialExec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.ReaderExec

/-!
# Execution of short-wave formulas

We give the contract with time inputs specified relative to an echo;
as in Vn we need this computation in finite precision.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Bichar EAlg Param Ultra
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open Feas Stab

variable [Bench] [Stock] [Scope] [Cal.Device] [Cal.Program] [Built] [Gait] [Master]

/-- Available arguments of an in-scope short-wave evaluation. -/
structure CartVisit [Session] (p : Precision) (W : Work) (i : Var ℤ)
    (s t : Var ℝ) (x k : Var (V 3)) : Prop where
  asking [Point] : Active W → Asking s t x k
  x : Comp (plan p) W x
  k : Comp (plan p) W k
  s : Comp (plan p) W (s - cal.time i)
  t : Comp (plan p) W (t - cal.time i)

structure FrontExec [Session] (pr : Precision) (W : Work)
    (c : Var Coeff) (s t : Var ℝ) (x k : Var (V 3)) : Prop where
  phase : Comp (plan pr) W (phase c s t x k)
  y : Comp (plan pr) W ((front c).y s t x k)
  p : Comp (plan pr) W ((front c).p s t x k)
  J : Comp (plan pr) W ((front c).J s t x k)
  lead (imp : Hy Bool) : Comp (plan pr) W (lead c imp (s,t,x,k))

class CartoonExec : Prop where
  front [Session] {p : Precision} {W : Work} {i : Var ℤ} {s t : Var ℝ}
      {x k : Var (V 3)} (v : CartVisit p W i s t x k)
      {τ : Var Trial} (ht : Trial.Feasible p W τ) :
    FrontExec p W (clean τ) s t x k
  swatch [Session] {p : Precision} {W : Work} {i : Var ℤ} {s t : Var ℝ}
      {x k : Var (V 3)} (v : CartVisit p W i s t x k)
      {τ : Var Trial} (ht : Trial.Feasible p W τ)
      {h : Var ℝ} (ch : Comp (plan p) W h)
      (wh : ∀ [Point], Active W → Ev (0 < h) ∧ h ≐[sub] hh)
      {m : Var Fld} (hm : ReadExec p W (cal.time i) m)
      (imp : Hy Bool) :
    Comp (plan p) W (swatch τ h m imp (s,t,x,k))

namespace CartVisit

export CartoonExec (front swatch)

omit [Bench] [Stock] [Scope] [Cal.Program] [Built] [Master] in
lemma mono [Session] {p : Precision} {W U : Work} {i : Var ℤ} {s t : Var ℝ}
    {x k : Var (V 3)} (v : CartVisit p W i s t x k) (r : U ⊒[model] W) :
    CartVisit p U i s t x k :=
  ⟨fun a => v.asking (a.up r), v.x.mono r, v.k.mono r, v.s.mono r, v.t.mono r⟩

end CartVisit

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch
