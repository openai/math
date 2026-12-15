module

public import OAI.NumberTheory.Beal.WindowPrice.Standard

/-!
# Tactic `reduce_test_cost`

Convert a goal about prices in a zoom lab to one about reading costs.
-/

namespace OAI.NumberTheory.Beal.WindowPrice.Unbill

-- Helpers: a certificate for a subexpression is just an equality.
public section

variable {ι : Type} {u : Ultrafilter ι}
variable {x y : ℝ} {a b : Asymptotic u}

theorem le (h : Asymptotic.const u x = a) (k : Asymptotic.const u y = b) :
    a ≤ b → x ≤ y := by rw [← h, ← k, Asymptotic.const_le]; exact id

theorem eq (h : Asymptotic.const u x = a) (k : Asymptotic.const u y = b) :
    a = b → x = y := by rw [← h, ← k, Asymptotic.const_inj]; exact id

theorem refl (u : Ultrafilter ι) (x : ℝ) : Asymptotic.const u x = Asymptotic.const u x := rfl

theorem zero (u : Ultrafilter ι) : Asymptotic.const u 0 = 0 := map_zero _

theorem add (h : Asymptotic.const u x = a) (k : Asymptotic.const u y = b) :
    Asymptotic.const u (x + y) = a + b := by rw [map_add, h, k]

theorem sub (h : Asymptotic.const u x = a) (k : Asymptotic.const u y = b) :
    Asymptotic.const u (x - y) = a - b := by rw [map_sub, h, k]

theorem neg (h : Asymptotic.const u x = a) :
    Asymptotic.const u (-x) = -a := by rw [map_neg, h]

theorem left (c : ℝ) (h : Asymptotic.const u x = a) :
    Asymptotic.const u (c * x) = c • a := by rw [Asymptotic.const_mul, h]

theorem right (c : ℝ) (h : Asymptotic.const u x = a) :
    Asymptotic.const u (x * c) = c • a := by rw [mul_comm, left c h]

theorem div (c : ℝ) (h : Asymptotic.const u x = a) :
    Asymptotic.const u (x / c) = c⁻¹ • a := by rw [div_eq_mul_inv, right _ h]

theorem sum {α : Type*} (s : Finset α) {x : α → ℝ} {a : α → Asymptotic u}
    (h : ∀ i, Asymptotic.const u (x i) = a i) :
    Asymptotic.const u (∑ i ∈ s, x i) = ∑ i ∈ s, a i := by simp only [map_sum, h]

end

meta section
open Lean Meta Elab Tactic

private def fill (u x : Expr) (c : Option Expr) : MetaM Expr := do
  if let some a := c then return a
  if x.headBeta.nat? == some 0 then return ← mkAppM ``zero #[u]
  mkAppM ``refl #[u,x]

/-- The invariant is that the subexpression is real and uses standard instances.
If not, the proof won't work: we may fail while constructing certificates or
applying the final theorem. We leave alone expressions where we find no price
to replace. -/
private def cert (L u testPrice : Expr) (e : Expr) : ℕ → MetaM (Option Expr)
  | 0 => throwError "reduce_test_cost: expression too deep"
  | k+1 => do
    let go (x : Expr) := cert L u testPrice x k
    let bin (n : Name) (x y : Expr) : MetaM (Option Expr) := do
      let a ← go x
      let b ← go y
      if a.isNone && b.isNone then return none
      return some (← mkAppM n #[← fill u x a, ← fill u y b])
    let e := e.headBeta.consumeMData
    match_expr e with
    | TestPrice.cost _ _ b _ _ _ _ t =>
      if ← withReducibleAndInstances (isDefEq b testPrice) then
        return some (← mkAppM ``ScaledModel.const_testPrice #[L, t])
      return none
    | HAdd.hAdd _ _ _ _ x y => bin ``add x y
    | HSub.hSub _ _ _ _ x y => bin ``sub x y
    | Neg.neg _ _ x => (← go x).mapM fun a => mkAppM ``neg #[a]
    | HMul.hMul _ _ _ _ x y =>
      if let some b ← go y then
        return some (← mkAppM ``left #[x,b])
      (← go x).mapM fun a => mkAppM ``right #[y,a]
    | HDiv.hDiv _ _ _ _ x y => (← go x).mapM fun a => mkAppM ``div #[y,a]
    | Finset.sum α _ _ s f =>
      let a ← withLocalDeclD `i α fun i => do
        (← go (mkApp f i)).mapM (mkLambdaFVars #[i])
      a.mapM fun h => mkAppM ``sum #[s,h]
    | _ => return none

/-- `reduce_test_cost L` transfers a goal `=` or `≤` over reals into one over `Asymptotic L.U`.
Replaces `L.testPrice.cost t` by `(t.read L).cost` in linear expressions.
Works best for `L : ScaledModel v κ` and goals involving `L.testPrice` explicitly.
No unfolding; recognizes standard notation for addition, subtraction,
negation, multiplication, division, finset sum. Subexpressions without
prices (or not recognized) will stay together under `Asymptotic.const`.
Requires `[L.WindowLaws]` (e.g. from `[Profiles]`). -/
elab "reduce_test_cost " l:term : tactic => withMainContext do
  let L ← instantiateMVars (← elabTermEnsuringType l none)
  if L.hasMVar then throwError "reduce_test_cost: lab not resolved"
  let u ← mkAppM ``ScaledModel.U #[L]
  let testPrice ← mkAppM ``ScaledModel.testPrice #[L]
  let g ← getMainGoal
  let target ← instantiateMVars (← g.getType)
  if target.hasMVar then throwError "reduce_test_cost: metavariables in goal"
  let (lem, x, y) ← match_expr target with
    | Eq _ x y => pure (``eq,x,y)
    | LE.le _ _ x y => pure (``le,x,y)
    | GE.ge _ _ x y => pure (``le,y,x)
    | _ => throwError "reduce_test_cost: expected equality or inequality"
  let mk (x : Expr) := do fill u x (← cert L u testPrice x 256)
  let pf ← mkAppM lem #[← mk x, ← mk y]
  let [g'] ← g.apply pf | throwError "reduce_test_cost: unexpected goals"
  replaceMainGoal [← g'.betaReduce]

end
end OAI.NumberTheory.Beal.WindowPrice.Unbill
