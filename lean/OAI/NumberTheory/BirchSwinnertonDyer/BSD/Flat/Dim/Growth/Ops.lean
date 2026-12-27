module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Growth.Solver

/-! Deriving bounds for parsed expressions. -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Growth

namespace L

@[expose] public def npow (k : ℕ) : Fn := fun n => n^k
@[expose] public def npowH : Fn := fun n => 2^n
end L

public meta section
open Lean

/-- f : function, g : other, transfer. -/
private def passTop (f : Expr) (g : Node) (p : Expr) : Option Bound := do
  let x ← g.top
  return ⟨x.lin,call ``L.top_pass #[f,g.f,x.x,p,x.pf]⟩

private def passBot (f : Expr) (g : Node) (p : Expr) : Option Bound := do
  let x ← g.bot
  return ⟨x.lin,call ``L.bot_pass #[f,g.f,x.x,p,x.pf]⟩

private def make (e : Expr) (logs : Logs) (dyad : Option Expr)
    (val : Option (Bound × Bound)) : GrowM Node := do
  let f := close e
  let some (up,low) ← if e.hasLooseBVars then pure val else do
      let v := Lin.con (← Scalar.parse .nat e)
      pure <| some (⟨v,call ``L.upper_con #[e]⟩,⟨v,call ``L.lower_con #[e]⟩)
    | withAtom f logs dyad
  let top := logs.top.getD <| topViaSelf f up
  let bot ← match logs.bot with
    | some b => pure <| some b
    | none => botViaZero? f low
  return {f, up, low, top := some top, bot, dyad}

private def prefer (larger : Bool) (m n : Option Bound) : GrowM (Option Bound) := do
  let some x := m | return n
  let some y := n | return m
  let swap ← if larger then linCmp? x.lin y.lin else linCmp? y.lin x.lin
  return if swap.isSome then n else m

private def bin (lemmaName : Name) (op : Lin → Lin → Lin)
    (f g : Node) (x y : Bound) (args : Array Expr := #[]) : Bound :=
  ⟨op x.lin y.lin, call lemmaName (#[f.f,g.f,x.x,y.x,x.pf,y.pf] ++ args)⟩

private def jointTop (plus : Bool) (f g : Node) : GrowM (Option Bound) := do
  let (some x, some y) := (f.top,g.top) | return none
  let some (z,p,q) ← major? x.lin y.lin | return none
  return some ⟨if plus then z+1 else z, call (if plus then ``L.top_add else ``L.top_max)
    #[f.f,g.f,x.x,y.x,z.raw,x.pf,y.pf,p,q]⟩

private def opAdd (e : Expr) (f g : Node) : GrowM Node := do
  let top ← jointTop true f g
  let bot ← prefer true
    (passBot (close e) f (call ``L.add_left #[f.f,g.f]))
    (passBot (close e) g (call ``L.add_right #[f.f,g.f]))
  make e ⟨top,bot⟩ none <| some (
    bin ``L.upper_add .add f g f.up g.up,
    bin ``L.lower_add .add f g f.low g.low)

private def opMax (e : Expr) (f g : Node) : GrowM Node := do
  let top ← jointTop false f g
  let bot ← prefer true
    (passBot (close e) f (call ``L.max_left #[f.f,g.f]))
    (passBot (close e) g (call ``L.max_right #[f.f,g.f]))
  make e ⟨top,bot⟩ none none

private def opMin (e : Expr) (f g : Node) : GrowM Node := do
  let top ← prefer false
    (passTop (close e) f (call ``L.min_left #[f.f,g.f]))
    (passTop (close e) g (call ``L.min_right #[f.f,g.f]))
  make e ⟨top, ← bot⟩ none none
where
  bot : GrowM (Option Bound) := do
    let (some x, some y) := (f.bot,g.bot) | return none
    if let some p ← linCmp? x.lin y.lin then
      return some ⟨x.lin, call ``L.bot_min #[f.f,g.f,x.x,y.x,x.x,x.pf,y.pf,linRefl x.lin,p]⟩
    if let some p ← linCmp? y.lin x.lin then
      return some ⟨y.lin, call ``L.bot_min #[f.f,g.f,x.x,y.x,y.x,x.pf,y.pf,p,linRefl y.lin]⟩
    return none

private def opSub (e : Expr) (f g : Node) : GrowM Node := do
  let z := close e
  if let some p ← cmp? f g then
    return ← make e {} none <| some (
      ⟨0,call ``L.upper_cancel #[f.f,g.f,p]⟩,
      ⟨0,call ``L.lower_zero #[z]⟩)
  let l := call ``L.sub_left #[f.f,g.f]
  let top := passTop z f l
  let up ← match ← cmp? g f with
    | some k => pure (bin ``L.upper_sub .sub f g f.up g.low #[k])
    | none => pure ⟨f.up.lin,call ``L.upper_pass #[z,f.f,f.up.x,l,f.up.pf]⟩
  make e ⟨top, ← bot⟩ none (some (up,bin ``L.lower_sub .sub f g f.low g.up))
where
  bot : GrowM (Option Bound) := do
    let (some x, some y) := (f.bot,g.top) | return none
    let some p ← linCmp? (y.lin+1) x.lin | return none
    return some <| bin ``L.bot_sub (fun x _ => x-1) f g x y #[p]

private def opMul (e l r : Expr) (f g : Node) : GrowM Node := do
  let dyad := do return call ``L.dyad_mul #[f.f,g.f, ← f.dyad, ← g.dyad]
  let top := do return bin ``L.top_mul .add f g (← f.top) (← g.top)
  let bot := do return bin ``L.bot_mul .add f g (← f.bot) (← g.bot)
  make e ⟨top,bot⟩ dyad (← val)
where
  val : GrowM (Option (Bound × Bound)) := do
    let left := !l.hasLooseBVars
    if left == !r.hasLooseBVars then return none
    let (c,k,n,m) := if left then (l,g,``L.upper_mul_left,``L.lower_mul_left)
                     else (r,f,``L.upper_mul_right,``L.lower_mul_right)
    let a ← Scalar.parse .nat c
    let mk (x : Bound) (thm : Name) : Bound :=
      ⟨x.lin.scl a,call thm #[c,k.f,x.x,x.pf]⟩
    return some (mk k.up n, mk k.low m)

private def opDiv (e r : Expr) (f g : Node) : GrowM Node := do
  let le ← cmp? g f
  let dvd := do return dvdProof g f (← g.dyad) (← f.dyad) (← le)
  let dyad := do return call ``L.dyad_div #[f.f,g.f, ← f.dyad, ← g.dyad, ← le]
  let top := (do return bin ``L.top_div .sub f g (← f.top) (← g.bot)) <|>
    passTop (close e) f (call ``L.div_left #[f.f,g.f])
  let bot ← bot le dvd
  make e ⟨top,bot⟩ dyad (← val dvd)
where
  bot (le dvd : Option Expr) : GrowM (Option Bound) := do
    let (some x, some y) := (f.bot,g.top) | return none
    if let some d := dvd then
      return some <| bin ``L.bot_div_exact .sub f g x y #[d]
    let some l := le | return none
    let some p ← cmp? (literal 0) g true | return none
    return some <| bin ``L.bot_div (fun x y => x-y-1) f g x y #[p,l]
  val (dvd : Option Expr) : GrowM (Option (Bound × Bound)) := do
    if r.hasLooseBVars || !e.hasLooseBVars then return none
    let c ← (← Scalar.parse .nat r).inv
    let up : Bound := ⟨f.up.lin.scl c,call ``L.upper_div #[f.f,r,f.up.x,f.up.pf]⟩
    let low := f.low.lin.scl c
    if let some d := dvd then
      return some (up,⟨low,call ``L.lower_div_exact #[f.f,r,f.low.x,f.low.pf,d]⟩)
    return some (up,⟨low - 1,call ``L.lower_div #[f.f,r,f.low.x,f.low.pf]⟩)

private def powLogs (f : Node) (c : Expr) (a : Scalar) : Logs :=
  let mk (v : Option Bound) (n : Name) := v.map fun x =>
    (⟨x.lin.scl a,call n #[f.f,x.x,c,x.pf]⟩ : Bound)
  ⟨mk f.top ``L.top_pow,mk f.bot ``L.bot_pow⟩

private def twoLogs (g : Node) : Logs :=
  ⟨some ⟨g.up.lin,call ``L.top_two #[g.f,g.up.x,g.up.pf]⟩,
   some ⟨g.low.lin,call ``L.bot_two #[g.f,g.low.x,g.low.pf]⟩⟩

private def opPow (e l r : Expr) (f g : Node) : GrowM Node := do
  if lit? l == some 2 then
    return ← make e (twoLogs g) (some (call ``L.dyad_two_pow #[g.f])) none
  let d := f.dyad.map (fun h => call ``L.dyad_pow #[f.f,g.f,h])
  if !r.hasLooseBVars then
    return ← make e (powLogs f r (← Scalar.parse .nat r)) d none
  let t ← bound f.top g.up ``L.top_pow_base
  let b ← bound f.bot g.low ``L.bot_pow_base
  make e ⟨t,b⟩ d none
where
  bound (y : Option Bound) (x : Bound) (n : Name) : GrowM (Option Bound) := do
    let some y := y | return none
    let .cn c := y.lin.p | return none
    let some p ← sign? c false | return none
    return some ⟨x.lin.scl (.ofPoly c),
      call n #[f.f,g.f,y.x,c.e,x.x,y.pf,y.lin.eq,p,x.pf]⟩

private def zeroLow (f : Expr) : Bound := ⟨0,call ``L.lower_zero #[f]⟩

private def nonnegLow (f : Expr) (b : Bound) : GrowM Bound := do
  if (← linCmp? b.lin 0).isSome then return zeroLow f
  return b

private def opValue (e : Expr) (m : GrowM (Option (Bound × Bound))) : GrowM Node := do
  let some (up,low) ← m | make e {} none none
  let low ← nonnegLow (close e) low
  make e (← viaLinear (close e) up low) none (some (up, low))

private def opLog (e : Expr) (f : Node) : GrowM Node := opValue e do
  let some x := f.top | return none
  let some (z,p,_) ← major? x.lin 0 | return none
  let some q ← linSign? z false | return none
  let up : Bound := ⟨z,call ``L.upper_log #[f.f,x.x,z.raw,x.pf,p,q]⟩
  let some y := f.bot | return some (up,zeroLow (close e))
  if let some d := f.dyad then
    return some (up, ⟨y.lin,call ``L.lower_log_exact #[f.f,y.x,y.pf,d]⟩)
  return some (up, ⟨y.lin-1,call ``L.lower_log #[f.f,y.x,y.pf]⟩)

structure Anchors where
  ln : Node
  n : Node
  n2 : Node
  n4 : Node
  h : Node

/-- Initialize basic growth scales; call once, before parsing any functions. -/
def init : GrowM Anchors := do
  unless (← get).bases.isEmpty do throwError "duplicate grow init"
  let ln ← withAtom (mkConst ``Nat.log2) {}
  let v := ln.up.lin
  let bot ← botViaZero? ln.f ln.low
  let ln := {ln with top := some (topViaSelf ln.f ln.up), bot}
  modify fun s => {s with bases := #[ln.toLogs]}
  let n ← withAtom (close arg) ⟨some ⟨v+1,mkConst ``L.topN⟩,some ⟨v,mkConst ``L.botN⟩⟩
  let npow (k : Nat) := withAtom (call ``L.npow #[mkRawNatLit k])
                            (powLogs n (mkRawNatLit k) (.nat k))
  let n2 ← npow 2
  let n4 ← npow 4
  let h ← withAtom (mkConst ``L.npowH) (twoLogs n) (some (call ``L.dyad_two_pow #[n.f]))
  return {ln,n,n2,n4,h}

private def opLogS (A : Anchors) (e a b c d : Expr) : GrowM Node :=
  opValue e do
    let x := A.h.up.lin.scl (← Scalar.parse .int a)
           + A.n4.up.lin.scl (← Scalar.parse .rat b)
           + A.n2.up.lin.scl (← Scalar.parse .rat c)
           + A.n.up.lin.scl (← Scalar.parse .rat d)
    let some (z,p,_) ← major? x 0 | return none
    let some q ← linSign? z false | return none
    return some (⟨z,call ``L.upper_s #[a,b,c,d,z.raw,q,p]⟩, ⟨x,call ``L.lower_s #[a,b,c,d]⟩)

partial def parseFn (A : Anchors) (e : Expr) : GrowM Node := Core.withIncRecDepth do
  if let some n := (← get).cache[e]? then return n
  Core.checkSystem "grow"
  let n ← go
  let bs := [n.up,n.low] ++ n.top.toList ++ n.bot.toList
  unless bs.all (·.lin.p.reasonable) do throwError "grow: bounds grew too complicated"
  modify fun s => {s with cache := s.cache.insert e n}
  return n
where
  go : GrowM Node := do
    if e == arg then return A.n
    if let some k := lit? e then return literal k
    if e.isAppOfArity ``Nat.succ 1 then
      return ← opAdd e (← parseFn A e.appArg!) (literal 1)
    if e.isAppOfArity ``logS 5 then
      let #[n,a,b,c,d] := e.getAppArgs | unreachable!
      if n == arg && ![a,b,c,d].any (·.hasLooseBVars) then
        return ← opLogS A e a b c d
    if e.isAppOfArity ``Nat.log2 1 then
      if e.appArg! == arg then return A.ln
      return ← opLog e (← parseFn A e.appArg!)
    if let some (x,y) := powArgs? e then
      if x == arg && lit? y == some 2 then return A.n2
      if x == arg && lit? y == some 4 then return A.n4
      if lit? x == some 2 && y == arg then return A.h
      return ← opPow e x y (← parseFn A x) (← parseFn A y)
    if let .app (.app _ x) y := e then
      if e.isAppOfArity ``HAdd.hAdd 6 then
        return ← opAdd e (← parseFn A x) (← parseFn A y)
      if e.isAppOfArity ``HSub.hSub 6 then
        return ← opSub e (← parseFn A x) (← parseFn A y)
      if e.isAppOfArity ``HMul.hMul 6 then
        return ← opMul e x y (← parseFn A x) (← parseFn A y)
      if e.isAppOfArity ``HDiv.hDiv 6 then
        return ← opDiv e y (← parseFn A x) (← parseFn A y)
      if e.isAppOfArity ``Max.max 4 then
        return ← opMax e (← parseFn A x) (← parseFn A y)
      if e.isAppOfArity ``Min.min 4 then
        return ← opMin e (← parseFn A x) (← parseFn A y)
    make e {} none none

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Growth
