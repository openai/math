module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KSolve.Solver

/-!
# An extra coefficient before the slots

Adds an extra small number q to ksolve, as a simplex coefficient
(more precisely, the atom for the simplex is reciprocal q).
Thus one can easily use factors q^n along with slot powers of d.

```
open ADS ZoomCalc KSolve
variable [Zoom] [Request] [Design] [Block] (q d p x y : K)
variable (hp : Tick d q) (hd : 0 < d ∧ d ≤ 0.5)
include hp hd

example (hx : |x| ≤ q⁻¹) (hy : |y| ≤ 2*d ^ s 399) :
    |x*y| < q ^ 500 * d ^ s 398 := by
  ktick (dial := hd) hp [hx,hy]
```

Same limitations as ksolve. Use exact syntax for q; match
as allocator of the extra coefficient is only checked after
ksolve's head reductions, aliases and parsing of slot powers.
In setting up Tick, note the huge power in Tick.small is in K;
as usual avoid actual computation of huge powers.

The `Tick.parse` entry point is like `KSolve.parse`; supplies
(so overrides) `stamped` in Config.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KSolve

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

open ZoomCalc Ultra Ultra.Grow Ultra.Auction

@[expose] public section
noncomputable section

variable [Zoom]

/-- Additional small parameter q. -/
structure Tick (d q : K) : Prop where
  pos : 0 < q
  large : d ≤ q
  small : 2 ^ cap ≤ q⁻¹

namespace Tick

variable {d q : K}

def giant (q : K) : Seq := leaf q⁻¹

lemma view (t : Tick d q) : View q one (giant q) := by
  have h := View.inv _ _ _ (View.atom _) (inv_pos.mpr t.pos)
  rw [inv_inv] at h
  exact h

lemma start (t : Tick d q) : BigOver (giant q) Two := by
  filter_upwards [reprK_le.mpr t.small, reprK_pow 2 cap, reprK_natCast 2]
    with i h e n
  norm_num at n
  exact ⟨le_rfl, le_trans (congrArg (· ^ cap) n.symm).le (e.ge.trans h)⟩

end Tick

namespace Tick

-- Same arguments as Parcel.start, then value and ticket.

variable {d : K} {f : ℝ → K} (h : Dial d f) (g : ℕ)
variable [Request] [Design] [Block]

set_option exponentiation.threshold 4096 in
omit [Zoom] in
private theorem starts {p : ℚ} (hp : Slot.Valid p) :
    (2^256)^2 ≤ s p :=
  le_trans ((pow_mul 2 256 2).ge.trans (Nat.pow_le_pow_right (by decide) (by decide)))
    ((Slot.base_step _).le.trans (Block.full.start hp))

lemma gap (hg : g.succ.ble cap = true) (p : ℚ) (hp : Slot.Valid p)
    (q : K) (t : Tick d q) : BigOver (Parcel.giant h g (s p)) (giant q) := by
  have hi : cap * (g+1) ≤ s p := by
    apply le_trans _ (starts hp)
    rw [sq]
    exact Nat.mul_le_mul_left _ (Nat.ble_eq.mp hg)
  have r : (q⁻¹)^cap ≤ f (-((s p : ℝ)/(g+1))) := by
    have z : q⁻¹ ≤ f (-1) := by
      rw [h.neg]
      exact (inv_le_inv₀ t.pos (h.pos _)).mpr (h.one.le.trans t.large)
    apply (pow_le_pow_left₀ (inv_pos.mpr t.pos).le z cap).trans
    rw [← h.npow,mul_neg_one]
    apply h.anti
    rw [neg_le_neg_iff, le_div_iff₀ (by positivity)]
    exact_mod_cast hi
  filter_upwards [reprK_le.mpr r, reprK_pow q⁻¹ cap, big_large _ _ (start t)] with _ h1 h2 h3
  exact ⟨h3,h2.ge.trans h1⟩

end Tick

end
end

meta section
open Lean Meta

namespace Tick

/-- As KSolve.parse but insert reciprocal q just after seed,
recertifying gaps between the slots and it using the same
data as their gap above the seed. -/
public def parse (hs : Array Expr) (dial : Option Expr) (hp : Expr) (cfg : Config) :
    MetaM KSolve.Task := do
  let ty ← instantiateMVars (← inferType hp)
  let_expr Tick z d q := (← whnf ty) | throwError "ktick: expected Tick"
  unless ← isDefEq z (← synthInstance (mkConst ``Zoom)) do
    throwError "ktick: wrong Zoom"
  let args := #[z,d,q,hp]
  let atom := call ``Tick.giant #[z,q]
  let cfg : Config := { cfg with stamped := fun x => do
    let q' := Build.head q
    if x == q' || (x.getAppFn == q'.getAppFn && x.getAppNumArgs == q'.getAppNumArgs &&
        (← withImplicit (isDefEq x q'))) then
      return some (mkConst ``one, atom, call ``Tick.view args, call ``Tick.pos args)
    return none }
  let task ← KSolve.parse hs dial cfg
  let proofs ← task.slots.mapIdxM fun i x => do
    let proof := task.hierarchy.gap ⟨i+1,x⟩ Auction.seed
    unless proof.isAppOfArity ``Parcel.start 11 do
      throwError "ktick: unexpected hierarchy"
    unless ← withTransparency .all (isDefEq d (proof.getArg! 1)) do
      throwError "ktick: inconsistent d"
    pure <| call ``Tick.gap (proof.getAppArgs ++ #[q,hp])
  let gap (x y : Auction.Atom) :=
    if x.id == 1 then call ``Tick.start args
    else if y.id == 1 then proofs[x.id-2]!
    else task.hierarchy.gap ⟨x.id-1,x.e⟩ ⟨y.id-1,y.e⟩
  return { task with
    slots := #[atom] ++ task.slots
    hierarchy := ⟨task.hierarchy.size+1, gap⟩ }

public def prove (p : Expr) (hs : Array Expr) (dial : Option Expr) (hp : Expr)
    (cfg : Config) : MetaM Expr :=
  if (Build.head p).isConstOf ``False then do refute (← Tick.parse hs dial hp cfg)
  else withLocalDeclD `hn (mkNot p) fun h => do
    let pf ← refute (← Tick.parse (#[h] ++ hs) dial hp cfg)
    return call ``Classical.byContradiction #[p, ← mkLambdaFVars #[h] pf]

open Elab Tactic

public def eval (cfg : Config) (dial : Option Term) (hp : Term) (hs as : Array Term) :
    TacticM Unit := closeMainGoalUsing `ktick fun p _ => do
  let elab1 (stx : Term) := elabTerm stx none
  let d ← dial.mapM elab1
  let hp ← elab1 hp
  let hs ← hs.mapM elab1
  let as ← as.mapM elab1
  liftMetaM <| withNewMCtxDepth do
    Tick.prove (← instantiateMVars p) (← hs.mapM instantiateMVars)
      (← d.mapM instantiateMVars) (← instantiateMVars hp) { cfg with
        aliases := cfg.aliases ++ (← as.mapM instantiateMVars) }

public section

/-- `ktick (dial := hd) hp [h₁,...]` is like ksolve with an extra
coefficient q given `hp : Tick d q`. As the parser recognizes q at
head-reduced expressions (the same stage as aliases), q should
already be head-normal for ksolve. -/
scoped syntax &"ktick" (atomic(" (" &"dial" " := ") term ")")? ppSpace term:max " [" term,* "]"
    (" with " "[" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| ktick $[(dial := $d)]? $hp [$hs,*] $[with [$as,*]]?) =>
    Tick.eval {} d hp hs.getElems (as.map (·.getElems) |>.getD #[])

end
end Tick
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KSolve
