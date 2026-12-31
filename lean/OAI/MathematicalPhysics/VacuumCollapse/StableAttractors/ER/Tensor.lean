module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Diff.GeoTensorDiffBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInput
public meta import Lean.Elab.Tactic.Simp

/-!
# Tensor tactic with packed indices

Convenience wrapper around `tens_ring`:

* Extensionalizes and simplifies pointwise Pi operations, `pack`
  and `unpack`, optionally with additional simp lemmas.
* Adds symmetry rules when tensor atoms contain Sym2 pairs.

Use as a non-public import.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Tensor

set_option autoImplicit false

/-- Dummy fact to register `Fin 4` as index type even if not summed. -/
lemma indexFact (R : Type*) [Zero R] (_ : Fin 4) : (0 : R) = 0 := rfl

lemma pack_apply_pair {R : Type*} [CommRing R] [Algebra ℚ R]
    (a : Four (Four R)) (i j : Fin 4) :
    pack a s(i, j) = half * (a i j + a j i) := rfl

lemma ext_s {R : Type*} (l r : Ten R) (h : ∀ i j, l s(i, j) = r s(i, j)) :
    l = r := ext_ten h

lemma ext_fun {I R : Type*} (l r : I → R) (h : ∀ i, l i = r i) :
    l = r := funext h

meta section

open Lean Meta Elab Tactic
open TensRing

/-- Add permutation symmetries at pairs `s(l, r)` of distinct slots of an
atom (e.g. after unfolding `unpack`).

Input as in a `tens_ring` task: symbol ID, its expression (a lambda on
the slots, returning a scalar), number of slots. Simple indexing as
elsewhere in this file; e.g., no dependent uses of the pair. -/
def extraSymm (sym : Nat) (e : Expr) (arity : Nat) : MetaM (Array Symm) :=
  lambdaBoundedTelescope e arity fun xs body => do
    if xs.size != arity then throwError "ein_tensor: missing slot in {e}"
    let (_, pairs) ← StateT.run (σ := Array Expr) (body.forEach fun sub => do
      if !sub.hasLooseBVars && sub.isAppOfArity ``Sym2.mk 3 then
        modify fun arr => arr.push sub) #[]
    let mut out : Array Symm := #[]
    for sub in pairs do
      let l := sub.appFn!.appArg!
      let r := sub.appArg!
      let some i := xs.idxOf? l | continue
      let some j := xs.idxOf? r | continue
      if i == j then continue
      -- Exchange only same-sort slots. Their binder types in `e`
      -- are the representatives from the solver's list of sorts.
      if (← getFVarLocalDecl l).type != (← getFVarLocalDecl r).type then continue
      -- Can we write the body as `f s(l, r)`, f free of l and r?
      let z := mkFVar (← mkFreshFVarId)
      let newBody := body.replace fun a => if a == sub then some z else none
      let f := mkLambda `z .default (← inferType sub) (newBody.abstract #[z])
      if (f.find? fun a => a == l || a == r).isSome then continue
      check f
      let eq ← mkAppOptM ``Sym2.eq_swap #[none, l, r]
      let proof ← mkLambdaFVars xs (← mkCongrArg f eq)
      let args := (Array.range arity).map TensRing.Term.param
      out := out.push {
        arity
        lhs := ⟨.fn sym, args.toList⟩
        rhs := ⟨.fn sym, (args.swapIfInBounds i j).toList⟩
        neg := false
        proof
      }
    return out

inductive Phase where
  /-- Simplify a proof of the input equation. -/
  | fact (proof : Expr)
  /-- Prove the input equation using a solver on the simplified equation. -/
  | goal (solve : Expr → MetaM Expr)

def Phase.congr (phase : Phase) (x : Expr) : MetaM Phase :=
  match phase with
  | .fact p => Phase.fact <$> mkCongrFun p x
  | _ => return phase

/-- Same preprocessing on facts and goals:
extensionalize, then simplify both sides of a scalar equation.
Returns proof of the input equation (goal direction), respectively
of the forall-slots simplified equation (fact direction). -/
partial def prepare (ctx : Simp.Context) (l r : Expr) (phase : Phase) : MetaM Expr := do
  if let .forallE _ i _ _ ← whnf (← inferType l) then
    let component := fun (xs : Array Expr) (x : Expr) => do
      let proof ← withIncRecDepth <| prepare ctx (mkApp l x) (mkApp r x) (← phase.congr x)
      mkLambdaFVars xs proof
    let (ext, proof) ←
      if ← isDefEq i (mkConst ``IdS) then
        let fin ← mkAppM ``Fin #[toExpr 4]
        let proof ← withLocalDeclD `i fin fun a => withLocalDeclD `j fin fun b => do
          component #[a, b] (← mkAppM ``Sym2.mk #[a, b])
        pure (``ext_s, proof)
      else
        pure (``ext_fun, ← withLocalDeclD `i i fun a => component #[a] a)
    if let .goal _ := phase then return ← mkAppM ext #[l, r, proof]
    return proof
  let (l', _) ← simp l ctx
  let (r', _) ← simp r ctx
  let eq' ← mkEq l'.expr r'.expr
  match phase with
  | .fact p =>
    let mut p := p
    if let some h := l'.proof? then p ← mkEqTrans (← mkEqSymm h) p
    if let some h := r'.proof? then p ← mkEqTrans p h
    mkExpectedTypeHint p eq'
  | .goal solve =>
    let mut p ← solve eq'
    if let some h := l'.proof? then p ← mkEqTrans h p
    if let some h := r'.proof? then p ← mkEqTrans p (← mkEqSymm h)
    mkExpectedTypeHint p (← mkEq l r)

def rule (ctx : Simp.Context) (stx : TSyntax ``Parser.Tactic.rwRule) : TacticM Expr := do
  let `(Parser.Tactic.rwRule| $[←%$rev]? $term) := stx | throwUnsupportedSyntax
  let p ← instantiateMVars (← Tactic.elabTerm term none)
  if p.hasExprMVar then throwError "Fact has metavariables: {p}"
  withRef stx <| withDefault do
    forallTelescopeReducing (← inferType p) fun xs ty => do
      let (_, l, r) ← Input.equality ty
      let pf := mkAppN p xs
      let q ←
        if rev.isSome then prepare ctx r l (.fact (← mkEqSymm pf))
        else prepare ctx l r (.fact pf)
      mkLambdaFVars xs q

initialize registerTraceClass `OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Tensor

/-- Arities for atom heads appearing in the polynomials (not looking
for extra symmetries of symbols introduced only to handle cardinals). -/
private def arities (t : TensRing.Task) : Array Nat :=
  let atom (a : Array Nat) (x : Atom) := match x.head with
    | .fn i => a.setIfInBounds i x.args.length
    | .delta _ => a
  let poly (a : Array Nat) (p : Poly) :=
    p.foldl (fun b x => x.m.atoms.foldl atom b) a
  let a := poly (Array.replicate t.data.syms.size 0) t.norm.poly
  t.data.facts.foldl (fun b f => poly b f.poly) a

private def solve (fs : Array Expr) (defeq : Bool) (goal : Expr) : MetaM Expr := do
  trace[OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Tensor] "goal: {goal}"
  for f in fs do trace[OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Tensor] "fact: {← inferType f}"
  let (r, _, _) ← Input.equality goal
  let dummy ← mkAppOptM ``indexFact #[r, none]
  let task ← Input.run goal (fs.push dummy) (if defeq then .default else .reducible)
  let mut symsEq := task.data.symsEq
  for e in task.data.syms, n in arities task, i in [:task.data.syms.size] do
    if 2 ≤ n then
      symsEq := symsEq ++ (← extraSymm i e n)
  proveTask { task with data := { task.data with symsEq } }

/-- Packed tensor tactic, using `tens_ring` after a simplification pass
and inferring symmetry of packed atoms.

`ein_tensor [defs, ...] with [facts, ...]`: the first list (optional)
is a simp lemma list, the second list (optional) is as in `tens_ring`.
Use `ein_tensor +defeq` instead for `tens_ring!` transparency.
Simplification includes unfolding `unpack` and `half`, the
`pack_apply_pair` lemma, and pointwise Pi ops. Uses neither simprocs
nor the congr lemma set. Assumes simple indexing (nondependent). -/
scoped syntax (name := einTensor) "ein_tensor" (" +" &"defeq")?
  (" [" Parser.Tactic.simpLemma,* "]")?
  (" with" " [" Parser.Tactic.rwRule,* "]")? : tactic

elab_rules : tactic
  | `(tactic| ein_tensor $[+%$defeq defeq]? $[[$args,*]]? $[with [$rules,*]]?) => withMainContext do
    let args := args.map (·.getElems) |>.getD #[]
    let stx ← `(tactic| simp only [unpack, half, pack_apply_pair,
      Pi.zero_apply, Pi.one_apply, Pi.ofNat_apply, Pi.add_apply, Pi.sub_apply,
      Pi.neg_apply, Pi.mul_apply, Pi.pow_apply, Pi.smul_apply, ite_apply, Finset.sum_apply,
      $args,*])
    let ctx := (← Tactic.mkSimpContext stx false).ctx
    -- Omit the standard congruence lemmas: we don't need premises like
    -- i ∈ s; and in particular, trying sum_congr under nested sums
    -- can lead to a lot of repeated work.
    let ctx := (← Simp.mkContext ctx.config ctx.simpTheorems).setZetaDeltaSet
      ctx.zetaDeltaSet ctx.initUsedZetaDelta
    let fs ← if let some rules := rules then rules.getElems.mapM (rule ctx) else pure #[]
    let target ← instantiateMVars (← (← getMainGoal).getType)
    let proof ← withDefault <| forallTelescopeReducing target fun xs ty => do
      let (_, l, r) ← Input.equality ty
      mkLambdaFVars xs (← prepare ctx l r (.goal (solve fs defeq.isSome)))
    closeMainGoal `ein_tensor proof

end

/-! ### Convenience macros -/

section
open Lean TrivSqZeroExt

variable {R : Type*} [CommRing R]

lemma fst_ofNat (n : ℕ) [n.AtLeastTwo] :
    (ofNat(n) : DualNumber R).fst = ofNat(n) := rfl

lemma snd_ofNat (n : ℕ) [n.AtLeastTwo] :
    (ofNat(n) : DualNumber R).snd = 0 := rfl

lemma fst_algebraMap [Algebra ℚ R] (q : ℚ) :
    (algebraMap ℚ (DualNumber R) q).fst = algebraMap _ _ q := rfl

lemma snd_algebraMap [Algebra ℚ R] (q : ℚ) :
    (algebraMap ℚ (DualNumber R) q).snd = 0 := rfl

omit [CommRing R]

lemma fst_withVar {ι : Type*} (a b : ι → R) (i : ι) : (withVar a b i).fst = a i := rfl

lemma snd_withVar {ι : Type*} (a b : ι → R) (i : ι) : (withVar a b i).snd = b i := rfl

/-- Like `ein_tensor` but pushes dual-number projections through expressions
and simplifies projections of `withVar`. -/
scoped syntax &"ein_dual" (" +" &"defeq")?
  (" [" Parser.Tactic.simpLemma,* "]")?
  (" with" " [" Parser.Tactic.rwRule,* "]")? : tactic

macro_rules
  | `(tactic| ein_dual $[+%$dq defeq]? $[[$args,*]]? $[with [$rules,*]]?) => do
    let args := args.map (·.getElems) |>.getD #[]
    `(tactic| ein_tensor $[+%$dq defeq]? [
      getVar, smul_eq_mul, dotProduct,
      fst_zero, fst_one, fst_ofNat, fst_add, fst_neg, fst_sub, fst_mul,
      fst_algebraMap, fst_sum, fst_mk, fst_inl, fst_inr, fst_withVar,
      snd_zero, snd_one, snd_ofNat, snd_add, snd_neg, snd_sub, DualNumber.snd_mul,
      snd_algebraMap, snd_sum, snd_mk, snd_inl, snd_inr, snd_withVar,
      $args,*] $[with [$rules,*]]?)

end

open Lean

/-- Like `ein_dual` but simplifies applications of derivations as well. -/
scoped syntax &"ein_diff" (" +" &"defeq")?
  (" [" Parser.Tactic.simpLemma,* "]")?
  (" with" " [" Parser.Tactic.rwRule,* "]")? : tactic

macro_rules
  | `(tactic| ein_diff $[+%$dq defeq]? $[[$args,*]]? $[with [$rules,*]]?) => do
    let args := args.map (·.getElems) |>.getD #[]
    `(tactic| ein_dual $[+%$dq defeq]? [
      Diff.zero, Diff.one, Diff.ofNat, Diff.add, Diff.neg, Diff.sub, Diff.mul,
      Diff.rat, Diff.sum, $args,*] $[with [$rules,*]]?)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Tensor
