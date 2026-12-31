module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Prices
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.KSize
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Numerical estimates for wave campaigns

Specialize the arithmetic tactic `ksolve` for inequalities (as
distinct from valuation estimates). Use our `Valid` currency bounds
as extra hints, and handle projections such as `(x+y).1` in parsing.

## Use

`wsolve h [hyps] with [aliases] unfolding foo, bar`, all clauses
after `h` optional. Same hints, aliases and limitations as `ksolve`.

* `h : a.Valid`. Uses the base scale as dial (so `a.d 520` etc.
  are coefficients in the search); understands port scales `s`,
  `m`, `gap`, `slow` etc. and some aperture bounds. Unfolds `step`
  and `period`. See `hints` (e.g. presence of `a.δ` in an inequality
  can trigger `0 < a.δ ∧ a.δ < a.d 272`).
* Alternatively `wsolve _ ...` for plain ksolve with the
  projection reductions.
* Understands coordinate projections for ordinary vectors
  (prod and pi with `0`, `+`, `-`, `•`; `vec3`, `vec4`);
  interval membership. Includes π and `√27` bounds.
* `wsolve +size h ...`: enable `KSize` plugin. See `Base.KSize`
  (including limitation: sees terms *after* the projection reductions).

Keep syntax consistent (e.g. use the same expression for the wave).
Some head reduction including let-bound variables, abbreviations
and `unfolding` names; not general simplification within atoms.
Membership may unfold aggressively; use only for simple combinations
of K inequalities. Avoid redefining scales (via `with`) if it causes
cycles in alias rewriting. As with `ksolve`, use homogeneous types
and standard instances throughout (including before any projections).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky

set_option autoImplicit false

public section
noncomputable section

namespace Wave.Valid
open KSolve Harbor Ultra ZoomCalc Stage Desk Calendar

variable [Zoom]

theorem wpi : 3.141592 < K.pi ∧ K.pi < 3.141593 := by
  constructor
  · simpa [K.pi,NNRatCast.ofScientific_eq_ite,NNRat.cast_divNat,map_ofNat] using
      K.real_strictMono Real.pi_gt_d6
  · simpa [K.pi,NNRatCast.ofScientific_eq_ite,NNRat.cast_divNat,map_ofNat] using
      K.real_strictMono Real.pi_lt_d6

theorem wroot : 5.196152422706631 < K.sqrt 27 ∧ K.sqrt 27 < 5.196152422706633 := by
  ksolve []

variable [Request] [Design] [Forecast] [Block]
variable [Bell] [AlmanacTables] [Morn] [Shed] [Legacy] {a : Wave} (h : a.Valid)
include h

theorem wdial : Dial a.p.d a.p.pow := by
  refine ⟨h.pow_add,fun _ => (h.pow _).pos,?_,?_,h.small.2⟩
  · intro x y e
    exact (h.read_pow _).le (h.read_pow _) (.of_forall (by
      intro
      let := a.p.world
      exact Real.rpow_le_rpow_of_exponent_ge d_pos d_lt_one.le e))
  · exact ((h.read_pow 1).congr (.of_forall fun [_] => Real.rpow_one _)).uniq h.read_base

theorem wbase : a.d 0 ≤ a.p.d ∧ a.p.d ≤ 0.5 := by
  have low : (1:ℝ) ≤ s 0 := by price []
  exact ⟨(h.wdial.anti low).trans_eq h.wdial.one, h.small.2⟩

theorem wslow : a.p.m/10 ≤ a.p.slow ∧ a.p.slow ≤ 10*a.p.m := h.safe.slow_mem

theorem wmultiple : 1 ≤ a.p.multiple := by
  obtain ⟨_, _, _, _, i, _, _, hp, _⟩ := h.fits
  rw [hp]
  exact one_le_multiple

theorem wτ : 0 < a.τ := h.τ.pos

theorem wδ : 0 < a.δ ∧ a.δ < a.d 272 :=
  ⟨h.δ.pos, h.δ.lt (h.dp 272) h.ladder.2.2.1⟩

theorem wδ' : 0 < a.δ' ∧ a.δ' < a.d 271 * a.δ := by
  refine ⟨h.δ'.pos, h.δ'.lt ((h.dp 271).mul h.δ) ?_⟩
  eprice [h.ladder]

theorem wx : 0 < a.y.X⁻¹ ∧ a.y.X⁻¹ < a.d 790 :=
  ⟨h.X.pos, h.X.lt (h.dp 790) h.ladder.2.1⟩

theorem wx' : 0 < a.z.X⁻¹ ∧ a.z.X⁻¹ < a.d 790 := by
  have z : Stamp a.z.x a.z.X⁻¹ := by
    rw [h.cut'.X]
    simpa only [neg_neg] using (Tag.mon (-a.z.x)).inv
  exact ⟨z.pos, z.lt (h.dp 790) (by eprice [h.dw, h.pattern'.x_base])⟩

theorem wcut : a.p.pow (2.2 * s 800) ≤ a.p.cutgap ∧ a.p.cutgap ≤ a.p.pow (1.7 * s 800) := by
  have g : Reads a.p.cutgap (a.p.atWorld AlmanacTables.gap) := by
    obtain ⟨_, _, _, _, i, _, _, hp, _⟩ := h.fits
    rw [hp]
    exact read_gap
  have m (t : ℝ) : Reads (a.p.pow (t * s 800)) (a.p.atWorld (ADS.m ^ t)) :=
    (h.read_pow _).congr (.of_forall fun [_] => by
      let := a.p.world
      change ADS.d ^ (t * (s 800 : ℝ)) = _
      rw [mul_comm, Real.rpow_mul d_pos.le]
      rfl)
  exact ⟨(m 2.2).le g (.of_forall fun [_] => (@AlmanacTables.gap_bounds _ _ _ _ a.p.world).1),
    g.le (m 1.7) (.of_forall fun [_] => (@AlmanacTables.gap_bounds _ _ _ _ a.p.world).2)⟩

end Wave.Valid

end
end

meta section
open Harbor Lean Meta Elab Tactic ZoomCalc

/-! ## KSolve configuration -/

-- Beta/zeta/abbreviations and a short list of unfoldings at head.

private def weak (ns : Array Name) (e : Expr) : MetaM Expr := do
  let env ← getEnv
  whnfHeadPred e fun e => do
    let some n := e.getAppFn.constName? | return false
    if ns.contains n then return true
    let some (.defnInfo d) := env.find? n | return false
    let .abbrev := d.hints | return false
    return !env.isProjectionFn n

private def arity? : Name → Option Nat
  | ``HAdd.hAdd | ``HSub.hSub | ``HSMul.hSMul => some 6
  | ``Neg.neg | ``OfNat.ofNat => some 3
  | _ => none

-- Step under nested projections, giving Cartesian arithmetic its intended
-- coordinatewise meaning. Return same expression on failure.

private partial def projectStep (ns : Array Name) (e : Expr) : MetaM Expr :=
  withIncRecDepth do
    let e ← weak ns e
    let some n := e.getAppFn.constName? | return e
    if (n == ``Prod.fst || n == ``Prod.snd) && e.getAppNumArgs ≥ 3 then
      let v := e.getArg! 2
      let u ← projectStep ns v
      if u != v then return mkAppN e.getAppFn (e.getAppArgs.set! 2 u)
      let k := if n == ``Prod.fst then 0 else 1
      let some p ← withImplicit (project? v k) | return e
      return mkAppN p (e.getAppArgs.extract 3)
    if n == ``vec3 || n == ``vec4 then
      let k := if n == ``vec3 then 3 else 4
      if e.getAppNumArgs ≥ k+2 then
        let_expr OfNat.ofNat _ i _ ← (← weak ns (e.getArg! (k+1))) | return e
        let some j := i.rawNatLit? | return e
        return mkAppN (e.getArg! (j%k+1)) (e.getAppArgs.extract (k+2))

    let some k := arity? n | return e
    if e.getAppNumArgs ≤ k then return e
    let f ← withImplicit (whnf (mkAppN e.getAppFn (e.getAppArgs.extract 0 k)))
    if f.isLambda then return mkAppN f (e.getAppArgs.extract k)
    return e

private def step? (ns : Array Name) (e : Expr) : MetaM (Option Expr) := do
  let b ←
    if e.isAppOf ``Membership.mem then whnfHeadPred e fun x =>
      return !(#[``And,``Or,``Not,``LE.le,``LT.lt,``Eq,``GE.ge,``GT.gt,``Ne].any x.isAppOf)
    else projectStep ns e
  if e == b then return none
  unless ← withTransparency .all (isDefEq b e) do
    throwError "wsolve: unexpected instance reducing {e} to {b}"
  return some b

/-- Cartesian reduction including projections, interval membership.
No wave facts (does include π and √27 bounds). -/
public def waveCfgRaw (unf : Array Name) : KSolve.Config where
  reduce? := step? unf
  extra x :=
    if x.isAppOfArity ``K.pi 1 then
      pure #[mkApp (mkConst ``Wave.Valid.wpi) x.appArg!]
    else if x.isAppOfArity ``K.sqrt 2 && x.appArg!.nat? == some 27 then
      pure #[mkApp (mkConst ``Wave.Valid.wroot) (x.getArg! 0)]
    else pure #[]

private def hints (h : Expr) (x : Expr) : MetaM (Array Expr) := do
  let mk n : MetaM (Array Expr) := return #[← mkAppM n #[h]]
  match x.getAppFn.constName? with
  | some ``Port.d => mk ``Wave.Valid.wbase
  | some ``Port.slow => mk ``Wave.Valid.wslow
  | some ``Port.multiple => mk ``Wave.Valid.wmultiple
  | some ``Port.cutgap => mk ``Wave.Valid.wcut
  | some ``Wave.τ => mk ``Wave.Valid.wτ
  | some ``Wave.peak => mk ``Wave.Valid.peak
  | some ``Almanac.X =>
    mk (if z? x then ``Wave.Valid.wx' else ``Wave.Valid.wx)
  | some ``Swatch.wide =>
    mk (if z? x then ``Wave.Valid.wδ' else ``Wave.Valid.wδ)
  | _ => pure #[]
where
  z? x := ((x : Expr).find? (·.isAppOf ``Wave.z)).isSome

-- Make heads syntactically uniform before KSolve matches aliases/dial.

private def canon? (patterns : Array Expr) (x : Expr) : MetaM (Option Expr) := do
  let some p := patterns.find? (·.getAppFn == x.getAppFn) | return none
  let n := p.getAppNumArgs
  if x.getAppNumArgs < n then return none
  let z := mkAppN x.getAppFn (x.getAppArgs.extract 0 n)
  if z != p && (← withImplicit (isDefEq p z)) then
    return some (mkAppN p (x.getAppArgs.extract n))
  return none

/-- Configuration and dial for wave campaigns. -/
public def waveCfg (h : Expr) (unf : Array Name) : MetaM (KSolve.Config × Expr) := do
  let more := #[``Port.period, ``Port.step, ``Port.gap, ``width]
  let cfg := waveCfgRaw (more ++ unf)
  let aliases ← #[``Wave.Valid.m_eq,``Wave.Valid.h_eq,``Wave.Valid.s_eq_pow].mapM (mkAppM · #[h])
  let dial ← mkAppM ``Wave.Valid.wdial #[h]
  let powers ← aliases.mapM fun a => do
    let_expr Eq _ x _ ← (← instantiateMVars (← inferType a)) | throwError "expected alias"
    return x
  let_expr KSolve.Dial _ d f ← (← instantiateMVars (← inferType dial)) | throwError "expected dial"
  let patterns := (powers.push d).push f
  return ({
    reduce? := fun x => do
      if let some y ← cfg.reduce? x then return some y
      canon? patterns x
    extra := fun x => do return (← cfg.extra x) ++ (← hints h x)
    aliases },dial)

public section

def runWsolve (hw : Term) (hs aliases : Array Term) (ns : Array Ident)
    (modifyCfg : KSolve.Config → KSolve.Config := id) : TacticM Unit :=
  closeMainGoalUsing `wsolve fun p _ => do
    let ns ← ns.mapM fun n => liftM <| realizeGlobalConstNoOverloadWithInfo n
    let h? ← if hw.raw.isOfKind ``Lean.Parser.Term.hole then pure none
      else some <$> elabTerm hw none
    let hs ← hs.mapM (elabTerm · none)
    let aliases ← aliases.mapM (elabTerm · none)

    liftMetaM <| withNewMCtxDepth do
      let (cfg,d?) ← do
        if let some h := h? then
          let (cfg,d) ← waveCfg (← instantiateMVars h) ns
          pure (cfg,some d)
        else pure (waveCfgRaw ns,none)
      let cfg := modifyCfg cfg
      KSolve.prove (← instantiateMVars p) (← hs.mapM instantiateMVars)
        d? { cfg with aliases := cfg.aliases ++ (← aliases.mapM instantiateMVars) }

/-- Wave KSolve: `wsolve h [hyps]`, `h : a.Valid`; alternatively
`wsolve _ [hyps]` for no wave data. See file header. -/
scoped syntax &"wsolve" ("+" &"size")? term:max (" [" term,* "]")? (" with " "[" term,* "]")?
  (" unfolding " ident,*)? : tactic

elab_rules : tactic
  | `(tactic| wsolve $[+%$z size]? $h $[[$hs,*]]? $[with [$as,*]]? $[unfolding $ns,*]?) =>
    runWsolve h (hs.map (·.getElems) |>.getD #[]) (as.map (·.getElems) |>.getD #[])
      (ns.map (·.getElems) |>.getD #[]) fun cfg =>
        if z.isSome then
          { cfg with extra := fun x => do return (← cfg.extra x) ++ (← KSize.extra x) }
        else cfg

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky
