module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Taylor.Price

/-!
# Axial transactions: testing linear expressions

A two-copy version of the profile expansion relation. This will let us
reason both absolutely (expand operators on good profiles)
and relatively (estimate differences in price), including
for operators with principal cancellations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Taylor

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix
open Oven Place Family
namespace Rack
variable [FrameTheory] {F : Family} {T : Type} {R : Rack F T}

/-- Compare in the linear positions either absolutely (`false`) or
relatively (`true`). -/
def diff (m : Bool) (f : Bool → F.Gas) : F.Gas :=
  match m with
  | false => f true
  | true => f true - f false

structure Test (R : Rack F T) (s : Grade F T) (m : Bool)
    (f : Bool → F.Gas) (f' : F.Gas) : Prop where
  warm (b : Bool) : F.Warm (f b)
  runs : R.Diff s (diff m f) f'

namespace Test
variable {s : Grade F T} {m : Bool} {f g : Bool → F.Gas} {f' g' a : F.Gas}

theorem zero : R.Test s m 0 0 :=
  ⟨fun _ => Err.zero (q:=0) |>.warm, by cases m <;> simp [diff, Diff.zero]⟩

theorem absolute (h : R.Diff s a f') : R.Test s false (fun _ => a) f' :=
  ⟨fun _ => h.left.regular.warm,h⟩

theorem gain (h : R.Test s m f 0) : R.Good s.up (diff m f) :=
  h.runs.gain

theorem congr (h : R.Test s m f f') (e : ∀ b, F.Agree (f b) (g b))
    (e' : F.Agree f' g') : R.Test s m g g' := by
  refine ⟨fun b => Ev.pair (h.warm b) (e b) ?_, h.runs.congr ?_ e'⟩
  · intro z i w k x hx
    exact (w x hx).congr fun y hy => k y ((F.sound i).wide x hx hy)
  · cases m
    · exact e true
    · exact Area.pair (e true) (e false) fun _ _ _ => congrArg₂ _

theorem add (h : R.Test s m f f') (k : R.Test s m g g') :
    R.Test s m (f+g) (f'+g') := by
  refine ⟨fun b => Area.pair (h.warm b) (k.warm b) fun _ _ _ => Hol.add, ?_⟩
  convert h.runs.add k.runs using 1
  cases m
  · rfl
  · exact add_sub_add_comm ..

theorem neg (h : R.Test s m f f') : R.Test s m (-f) (-f') := by
  refine ⟨fun b => Area.mp (h.warm b) fun _ _ _ => Hol.neg, ?_⟩
  convert h.runs.neg using 1
  cases m
  · rfl
  · simp only [diff, Pi.neg_apply, neg_sub_neg, neg_sub]

theorem sub (h : R.Test s m f f') (k : R.Test s m g g') :
    R.Test s m (f-g) (f'-g') := by
  rw [sub_eq_add_neg, sub_eq_add_neg f']
  exact h.add k.neg

theorem act (h : R.Diff .base a f') (k : R.Test s m g g') :
    R.Test s m (fun b => a * g b) (f'*g') := by
  refine ⟨fun b => Area.pair h.left.regular.warm (k.warm b) fun _ _ _ => Hol.mul, ?_⟩
  convert h.act k.runs using 1
  cases m
  · rfl
  · exact (mul_sub ..).symm

theorem act' (h : R.Test s m f f') (k : R.Diff .base a g') :
    R.Test s m (fun b => f b * a) (f'*g') := by
  simp only [mul_comm _ a, mul_comm _ g']
  exact act k h

theorem part [ArcTheory] (h : R.Test s m f f') (j : Fin 3) :
    R.Test s m (fun b => part j (f b)) (part j f') := by
  refine ⟨fun b => Area.mp (h.warm b) fun _ _ _ w =>
    w.hol_difZ_const (WideZ.disc _ _) _, ?_⟩
  cases m
  · exact h.runs.part j
  · exact (h.runs.part j).congr (part_sub (h.warm true) (h.warm false) j)
      (Area.of_all fun _ _ _ _ => rfl)

theorem sum {ι : Type*} (s' : Finset ι) {f : ι → Bool → F.Gas} {f' : ι → F.Gas}
    (h : ∀ i, R.Test s m (f i) (f' i)) :
    R.Test s m (fun b z i x => ∑ j ∈ s', f j b z i x) (fun z i x => ∑ j ∈ s', f' j z i x) := by
  classical
  induction s' using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert j _ hj ih => simp only [Finset.sum_insert hj]; exact (h j).add ih

end Test

namespace Diff
variable {s : Grade F T}

theorem act' {f f' g g' : F.Gas} (h : R.Diff s f f') (k : R.Diff .base g g') :
    R.Diff s (f*g) (f'*g') := by rw [mul_comm, mul_comm f']; exact k.act h

theorem sum {ι : Type*} (s' : Finset ι) {f f' : ι → F.Gas} (h : ∀ i, R.Diff s (f i) (f' i)) :
    R.Diff s (fun z i x => ∑ j ∈ s', f j z i x) (fun z i x => ∑ j ∈ s', f' j z i x) :=
  (Test.sum s' fun i => Test.absolute (h i)).runs

/-- Half is natural via complex constants. -/
theorem half : R.Diff .base (fun _ _ _ => EE.half) (fun _ _ _ => EE.half) := by
  have e : (fun _ _ _ => EE.half) = F.cplx (2⁻¹) := by
    funext z i x
    show EE.half = KC.complex 2⁻¹
    simp [EE.half, map_ofNat]
  rw [e]
  exact cplx _

theorem numeral (n : ℕ) [n.AtLeastTwo] :
    R.Diff .base (fun _ _ _ => ofNat(n)) (fun _ _ _ => ofNat(n)) := by
  have e : (fun _ _ _ => ofNat(n)) = F.cplx ofNat(n) := by
    funext z i x; exact (map_ofNat ..).symm
  rw [e]
  exact cplx _

end Diff

theorem Diff.I : R.Diff .base (fun _ _ _ => KC.I) (fun _ _ _ => KC.I) := by
  have e : (fun (_ : Zoom) _ _ => KC.I) = F.cplx Complex.I := by
    funext z i x
    show KC.I = KC.complex Complex.I
    ext <;> simp
  rw [e]
  exact cplx _

end Rack

end
end

/-! Automation for componentwise linear testing -/

section
namespace Rack.InkTac
open ZoomCalc Lean Meta Elab Tactic

meta section

/-- A piece of the generated proof. -/
structure Piece where
  /-- left profile -/
  l : Expr
  /-- right profile -/
  r : Expr
  pf : Expr
deriving Inhabited

/-- Static = Diff.base proof, dynamic = Test proof -/
structure Bits where
  stat : Option Piece := none
  dyn : Option Piece := none
deriving Inhabited

structure Target where
  prolog : Array Expr -- theory, family, type, rack
  base : Expr -- base grade
  extra : Array Expr -- [], or [grade, bool] when Test
  l : Expr
  r : Expr

partial def readTarget (t : Expr) : MetaM Target := withIncRecDepth do
  let t ← whnfCore t
  let stat := t.isAppOfArity ``Diff 7
  if !(stat || t.isAppOfArity ``Test 8) then
    if let some t' ← unfoldDefinition? t then readTarget t'
    else throwError "ink: expected Diff or Test, got{indentExpr t}"
  else
    let as := t.getAppArgs
    let prolog := as.extract 0 4
    let base := mkAppN (.const ``Grade.base []) (as.extract 0 3)
    let n := as.size - 2
    return ⟨prolog,base,if stat then #[] else as.extract 4 n,as[n]!,as[n+1]!⟩

private def Target.stat (t : Target) : Bool := t.extra.isEmpty
private def Target.pattern (t : Target) (params : Array Expr) : Expr :=
  (mkAppN t.l (if t.stat then params.extract 1 else params)).headBeta

def proofBits (pf : Expr) : MetaM Bits := do
  let t ← readTarget (← inferType pf)
  return if t.stat then {stat := some ⟨t.l,t.r,pf⟩}
    else {dyn := some ⟨t.l,t.r,pf⟩}

/-- Hints compiled to first order patterns for matching left expressions -/
structure Hint where
  vars : Array Expr
  pat : Expr
  pf : Expr

def makeHint (params : Array Expr) (pf : Expr) : MetaM Hint := do
  forallTelescopeReducing (← inferType pf) fun vars t => do
    let t ← readTarget t
    return ⟨vars,t.pattern params,pf⟩

/-- Structural matching up to head Beta; skips some instance and type arguments.
We use the first match; the resulting proof still gets checked. -/
partial def uni (env : Environment) (vs : Array Expr) (p x : Expr)
    (s : Array (Option Expr)) : Option (Array (Option Expr)) := do
  if p == x then return s
  let p := p.consumeMData.headBeta
  let x := x.consumeMData.headBeta
  if p == x then return s
  if p.isFVar then
    let i ← vs.idxOf? p
    if let some y := s[i]! then
      guard (x == y)
      return s
    else
      guard (!x.hasLooseBVars)
      return s.set! i (some x)
  else if let .const n _ := p.getAppFn then
    guard (x.isAppOfArity n p.getAppNumArgs)
    let mut t := (← env.find? n).type
    let mut sub := s
    for a in p.getAppArgs, b in x.getAppArgs do
      let skip := t.isForall && (t.binderInfo.isInstImplicit ||
        (!t.binderInfo.isExplicit && t.bindingDomain!.isSort))
      if !skip then
        sub ← uni env vs a b sub
      if t.isForall then t := t.bindingBody!
    return sub
  else if p.isApp && x.isApp then
    uni env vs p.appArg! x.appArg! (← uni env vs p.appFn! x.appFn! s)
  else if p.isLambda && x.isLambda then
    uni env vs p.bindingBody! x.bindingBody! s
  else
    none

def Hint.try? (h : Hint) (env : Environment) (x : Expr) : Option Expr := do
  let s ← uni env h.vars h.pat x (Array.replicate h.vars.size none)
  return mkAppN h.pf (← s.mapM id)

structure Ctx extends Target where
  params : Array Expr -- [boolean,z,i,x]
  hints : Array Hint

private def Ctx.use (c : Ctx) (static : Bool) (rule : Name) (args : Array Expr) (ls : List Level := []) :
    MetaM Piece := do
  let pf := mkAppN (.const rule ls) (c.prolog ++ (if static then #[] else c.extra) ++ args)
  let t ← readTarget (← inferType pf)
  return ⟨t.l,t.r,pf⟩

def neg (c : Ctx) (x : Bits) : MetaM Bits := do
  return ⟨
    ← x.stat.mapM fun a => c.use true ``Diff.neg #[a.l,a.r,c.base,a.pf],
    ← x.dyn.mapM fun a => c.use false ``Test.neg #[a.l,a.r,a.pf]⟩

private def zip {α : Type} (x y : Option α) : Option (α × α) :=
  Prod.mk <$> x <*> y

def lin (c : Ctx) (x y : Bits) (st dy : Name) : MetaM Bits := do
  return ⟨
    ← (zip x.stat y.stat).mapM fun (a,b) => c.use true st #[a.l,b.l,a.r,b.r,c.base,a.pf,b.pf],
    ← (zip x.dyn y.dyn).mapM fun (a,b) => c.use false dy #[a.l,b.l,a.r,b.r,a.pf,b.pf]⟩

def mul (c : Ctx) (x y : Bits) : MetaM Bits := do
  let st ← (zip x.stat y.stat).mapM fun (a,b) =>
    c.use true ``Diff.act #[a.l,b.l,a.r,b.r,c.base,a.pf,b.pf]
  if let some (a,b) := zip x.stat y.dyn then
    return ⟨st,some (← c.use false ``Test.act #[b.l,a.r,b.r,a.l,a.pf,b.pf])⟩
  if let some (a,b) := zip x.dyn y.stat then
    return ⟨st,some (← c.use false ``Test.act' #[a.l,a.r,b.r,b.l,a.pf,b.pf])⟩
  return ⟨st,none⟩

def constant (c : Ctx) (rule : Name) (args : Array Expr := #[]) : MetaM Bits := do
  return {stat := some (← c.use true rule args)}

def zero (c : Ctx) : MetaM Bits := do
  return ⟨some (← c.use true ``Diff.zero #[c.base]),
    ← if c.stat then pure none else some <$> c.use false ``Test.zero #[]⟩

def sum (c : Ctx) (ι s i : Expr) (u : Level) (x : Bits) : MetaM Bits := do
  let args := fun (a : Piece) => #[a.l,a.r,a.pf].mapM fun e => mkLambdaFVars #[i] e
  let st ← x.stat.mapM fun a => do
    c.use true ``Diff.sum (#[c.base,ι,s] ++ (← args a)) [u]
  let dy ← x.dyn.mapM fun a => do
    c.use false ``Test.sum (#[ι,s] ++ (← args a)) [u]
  return ⟨st,dy⟩

def Bits.ensure (x : Bits) (e : Expr) : MetaM Bits := do
  unless x.stat.isSome || x.dyn.isSome do
    throwError "ink: nonlinear grade at{indentExpr e}"
  return x

/-- Scan left expression; build Diff/Test bottom-up,
with the right expression inferred from the rules. -/
partial def go (c : Ctx) (x : Expr) : MetaM Bits := withIncRecDepth do
  let env ← getEnv
  if let some pf := c.hints.findSome? (·.try? env x) then
    let b ← proofBits pf
    if c.stat && b.dyn.isSome then throwError "ink: Test hint in Diff goal"
    return b
  let is := x.isAppOfArity
  let bin := fun (f : Bits → Bits → MetaM Bits) => do
    let r ← f (← go c x.appFn!.appArg!) (← go c x.appArg!)
    r.ensure x
  if is ``HAdd.hAdd 6 || is ``Add.add 4 then
    return ← bin fun a b => lin c a b ``Diff.add ``Test.add
  if is ``HSub.hSub 6 || is ``Sub.sub 4 then
    return ← bin fun a b => lin c a b ``Diff.sub ``Test.sub
  if is ``HMul.hMul 6 || is ``Mul.mul 4 then return ← bin (mul c)
  if is ``Neg.neg 3 then return ← neg c (← go c x.appArg!)
  if is ``Finset.sum 5 then
    let a := x.getAppArgs
    let u := x.getAppFn.constLevels!.head!
    return ← withLocalDeclD `j a[0]! fun j => do
      sum c a[0]! a[3]! j u (← go c (mkApp a[4]! j))
  if is ``Zero.zero 2 then return ← zero c
  if is ``One.one 2 then return ← constant c ``Diff.one
  if is ``OfNat.ofNat 3 then
    let v := x.appFn!.appArg!
    let some n ← getNatValue? v | throwError "ink: expected literal in{indentExpr x}"
    if n == 0 then return ← zero c
    if n == 1 then return ← constant c ``Diff.one
    let nz ← synthInstance (mkApp (.const ``Nat.AtLeastTwo []) v)
    return ← constant c ``Diff.numeral #[v,nz]
  if is ``KC.I 1 then return ← constant c ``Diff.I
  if is ``EE.half 3 then return ← constant c ``Diff.half
  -- Peel definitions until we hit a supported node
  let x' ← withConfig (fun cfg => {cfg with zetaDelta := false}) (whnfCore x)
  if x' != x then return ← go c x'
  if let some x' ← unfoldDefinition? x then return ← go c x'
  let x' ← whnfCore x
  if x' != x then return ← go c x'
  throwError "ink: unrecognized{indentExpr x}"

def proveCore (t : Expr) (hints : Array Expr) : MetaM Expr := do
  let tgt ← readTarget t
  let dom ← mkArrow (mkConst ``Bool) (← inferType tgt.r)
  forallBoundedTelescope dom (some 4) fun params _ => do
    let hs ← hints.mapM (makeHint params)
    let bits ← go ⟨tgt,params,hs⟩ (tgt.pattern params)
    let some piece := (if tgt.stat then bits.stat else bits.dyn)
      | throwError "ink: wrong grade at root"
    if params.any (fun x => piece.pf.containsFVar x.fvarId!) then
      throwError "ink: nonconstant index"
    return piece.pf

def prove (t : Expr) (hints : Array Expr) : MetaM Expr := do
  forallTelescopeReducing t fun vs goal => do
    let pf ← proveCore goal hints
    check pf
    let tp ← inferType pf
    unless ← isDefEq tp goal do
      throwError "ink: proved{indentExpr tp}\nexpected{indentExpr goal}"
    mkLambdaFVars vs pf

/-- For Diff (static grade) or Test goals.
Supply closed hints (Diff.base or Test of the goal's grade)
possibly parametrized. Matches **left** expressions syntactically,
peeling definitions to reach scalar ring operations and sums. -/
scoped elab &"ink" "[" hs:term,* "]" : tactic =>
  closeMainGoalUsing `ink fun t _ => do
    let hints ← hs.getElems.mapM fun h => do instantiateMVars (← elabTerm h none)
    prove (← instantiateMVars t) hints

end
end Rack.InkTac
end

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix
open Oven Place Family

variable [FrameTheory] {F : Family}

namespace Family

variable (F)
/-- Vector profile. -/
abbrev Tape (ι : Type) := ∀ z : Zoom, F.Case z → Pnt → ι → KC
abbrev Rod := F.Tape (Fin 4)
abbrev Spin := F.Tape (Fin 2)

def WarmM (f : F.Breeze) : Prop := ∀ j k, F.Warm fun z i x => f z i x j k
def RegularM (f : F.Breeze) : Prop := ∀ j k, F.Regular fun z i x => f z i x j k

abbrev Joint {E : Zoom → Type} (f g : ∀ z : Zoom, F.Case z → Pnt → E z) : Prop :=
  F.Area fun z i x => f z i x = g z i x

-- Matrix and vector agreement

abbrev EqM (f g : F.Breeze) := F.Joint f g
abbrev EqV {ι : Type} (f g : F.Tape ι) := F.Joint f g

variable {F}

theorem area_finite {ι : Type*} [Finite ι] {p : ι → F.Law} (h : ∀ j, F.Area (p j)) :
    F.Area (fun z i x => ∀ j, p j z i x) :=
  (ev_finite h).mp fun _ _ a x hx j => a j x hx

namespace Joint
variable {E : Zoom → Type} {f g h : ∀ z : Zoom, F.Case z → Pnt → E z}

theorem refl : F.Joint f f := Area.of_all fun _ _ _ _ => rfl
theorem symm (a : F.Joint f g) : F.Joint g f := Area.mp a fun _ _ _ => Eq.symm
theorem trans (a : F.Joint f g) (b : F.Joint g h) : F.Joint f h := Area.pair a b fun _ _ _ => Eq.trans

end Joint

theorem EqM.entry {f g : F.Breeze} (a : F.EqM f g) (j k) :
    F.Agree (fun z i x => f z i x j k) (fun z i x => g z i x j k) :=
  a.mp fun _ _ _ e => congrArg (· j k) e

theorem EqV.slot {ι : Type} {f g : F.Tape ι} (a : F.EqV f g) (j) :
    F.Agree (fun z i x => f z i x j) (fun z i x => g z i x j) :=
  a.mp fun _ _ _ e => congrArg (· j) e

theorem RegularM.warm {f} (a : F.RegularM f) : F.WarmM f := fun _ _ => (a _ _).warm

end Family

namespace Rack
open scoped InkTac

variable {T : Type} (R : Rack F T) (s : Grade F T)

def GoodM (f : F.Breeze) : Prop :=
  ∀ j k, R.Good s fun z i x => f z i x j k

def DiffM (f g : F.Breeze) : Prop :=
  ∀ j k, R.Diff s (fun z i x => f z i x j k) (fun z i x => g z i x j k)

def TestM (m : Bool) (f : Bool → F.Breeze) (g : F.Breeze) : Prop :=
  ∀ j k, R.Test s m (fun b z i x => f b z i x j k) (fun z i x => g z i x j k)

abbrev BaseM := R.DiffM .base

variable {ι : Type}
def GoodV (f : F.Tape ι) : Prop :=
  ∀ j, R.Good s fun z i x => f z i x j

def DiffV (f g : F.Tape ι) : Prop :=
  ∀ j, R.Diff s (fun z i x => f z i x j) (fun z i x => g z i x j)

def TestV (m : Bool) (f : Bool → F.Tape ι) (g : F.Tape ι) : Prop :=
  ∀ j, R.Test s m (fun b z i x => f b z i x j) (fun z i x => g z i x j)

abbrev BaseV (f g : F.Tape ι) := R.DiffV .base f g
abbrev Base := R.Diff .base

variable {R s} {m : Bool}

section
variable {f g f' g' : F.Breeze} {u v : Bool → F.Breeze}

theorem GoodM.congr (a : R.GoodM s f) (e : F.EqM f g) : R.GoodM s g :=
  fun j k => (a j k).congr (e.entry j k)

theorem DiffM.left (a : R.DiffM s f g) : R.GoodM s f := fun j k => (a j k).left
theorem DiffM.right (a : R.DiffM s f g) : R.GoodM s g := fun j k => (a j k).right
theorem DiffM.tail (a : R.DiffM s f g) : R.GoodM s.up (f-g) := fun j k => (a j k).tail

theorem GoodM.same (a : R.GoodM s f) : R.DiffM s f f := fun j k => .same (a j k)

theorem DiffM.absolute (a : R.DiffM s f f') : R.TestM s false (fun _ => f) f' :=
  fun j k => .absolute (a j k)

theorem TestM.get (a : R.TestM s false u f') : R.DiffM s (u true) f' :=
  fun j k => (a j k).runs

theorem TestM.congr (a : R.TestM s m u f') (e : ∀ b, F.EqM (u b) (v b)) (h : F.EqM f' g') :
    R.TestM s m v g' :=
  fun j k => (a j k).congr (fun b => (e b).entry j k) (h.entry j k)

theorem DiffM.congr (a : R.DiffM s f f') (e : F.EqM f g) (h : F.EqM f' g') : R.DiffM s g g' :=
  fun j k => (a j k).congr (e.entry j k) (h.entry j k)

theorem GoodM.add (a : R.GoodM s f) (b : R.GoodM s g) : R.GoodM s (f+g) :=
  fun j k => (a j k).add (b j k)
theorem GoodM.sub (a : R.GoodM s f) (b : R.GoodM s g) : R.GoodM s (f-g) :=
  fun j k => (a j k).sub (b j k)
theorem GoodM.down (a : R.GoodM s.up f) : R.GoodM s f := fun j k => (a j k).down

end

section
variable {f g f' g' : F.Tape ι} {u v : Bool → F.Tape ι}

theorem GoodV.congr (a : R.GoodV s f) (e : F.EqV f g) : R.GoodV s g :=
  fun j => (a j).congr (e.slot j)

theorem DiffV.left (a : R.DiffV s f g) : R.GoodV s f := fun j => (a j).left
theorem DiffV.right (a : R.DiffV s f g) : R.GoodV s g := fun j => (a j).right
theorem DiffV.tail (a : R.DiffV s f g) : R.GoodV s.up (f-g) := fun j => (a j).tail

theorem GoodV.same (a : R.GoodV s f) : R.DiffV s f f := fun j => .same (a j)

theorem DiffV.absolute (a : R.DiffV s f f') : R.TestV s false (fun _ => f) f' :=
  fun j => .absolute (a j)

theorem TestV.get (a : R.TestV s false u f') : R.DiffV s (u true) f' :=
  fun j => (a j).runs

theorem TestV.congr (a : R.TestV s m u f') (e : ∀ b, F.EqV (u b) (v b)) (h : F.EqV f' g') :
    R.TestV s m v g' :=
  fun j => (a j).congr (fun b => (e b).slot j) (h.slot j)

theorem DiffV.congr (a : R.DiffV s f f') (e : F.EqV f g) (h : F.EqV f' g') : R.DiffV s g g' :=
  fun j => (a j).congr (e.slot j) (h.slot j)

theorem GoodV.add (a : R.GoodV s f) (b : R.GoodV s g) : R.GoodV s (f+g) :=
  fun j => (a j).add (b j)
theorem GoodV.sub (a : R.GoodV s f) (b : R.GoodV s g) : R.GoodV s (f-g) :=
  fun j => (a j).sub (b j)
theorem GoodV.down (a : R.GoodV s.up f) : R.GoodV s f := fun j => (a j).down

end

/-- An operator that raises grade; including on differences. -/
def TinyM (R : Rack F T) (B : F.Breeze → F.Breeze) : Prop :=
  ∀ ⦃s m u f⦄, R.TestM s m u f → R.TestM s m (fun b => B (u b)) 0

def TinyS (R : Rack F T) (B : F.Breeze → F.Spin) : Prop :=
  ∀ ⦃s m u f⦄, R.TestM s m u f → R.TestV s m (fun b => B (u b)) 0

variable {f g : F.Breeze}

theorem GoodM.regular (a : R.GoodM s f) : F.RegularM f := fun j k => (a j k).regular

theorem TestM.warm {u} (a : R.TestM s m u f) (b : Bool) : F.WarmM (u b) :=
  fun j k => (a j k).warm b

theorem relative (a : F.WarmM f) (b : F.WarmM g) (h : R.GoodM s (f-g)) :
    R.TestM s true (fun i => cond i f g) (f-g) := by
  intro j k
  refine ⟨?_,h.same j k⟩
  rintro (_|_)
  · exact b j k
  · exact a j k

theorem TinyS.gain {B} (h : R.TinyS B) (a : R.GoodM s f) : R.GoodV s.up (B f) :=
  fun j => (h a.same.absolute j).gain

theorem TinyS.lip {B} (h : R.TinyS B) (a : F.WarmM f) (b : F.WarmM g) (k : R.GoodM s (f-g)) :
    R.GoodV s.up (B f - B g) :=
  fun j => (h (relative a b k) j).gain

namespace TinyM
variable {B : F.Breeze → F.Breeze}

theorem gain (h : R.TinyM B) (a : R.GoodM s f) : R.GoodM s.up (B f) :=
  fun j k => (h a.same.absolute j k).gain

theorem lip (h : R.TinyM B) (a : F.WarmM f) (b : F.WarmM g) (k : R.GoodM s (f-g)) :
    R.GoodM s.up (B f - B g) :=
  fun j l => (h (relative a b k) j l).gain

/-- A solution in the presence of a small feedback still admits an expansion. -/
theorem solve (h : R.TinyM B) (reg : F.RegularM f)
    {i : Set T} (a : R.GoodM (.mask i 0) g) (e : F.EqM f (g + B f)) :
    R.GoodM (.mask i 0) f := by
  intro j k
  let flatten (v : F.Breeze) (p : Fin 4 × Fin 4) : F.Gas := fun z i x => v z i x p.1 p.2
  refine close (v:=flatten f) (fun _ => reg _ _) ?_ (j,k)
  intro q u hu hd
  let m : F.Breeze := fun z i x => Matrix.of fun j k => u (j,k) z i x
  have k : R.GoodM (.mask i 0) m := fun j k => hu (j,k)
  refine ⟨flatten (g+B m),fun p => a.add (h.gain k).down p.1 p.2,?_⟩
  have r := h.lip (s:=.price q) reg.warm k.regular.warm (fun j k => hd (j,k))
  have c : F.EqM (B f - B m) (f-(g+B m)) := by
    refine e.mp fun z i x hx => ?_
    simp only [Pi.add_apply, Pi.sub_apply] at hx ⊢
    exact (add_sub_add_left_eq_sub _ _ _).symm.trans (congrArg (· - _) hx.symm)
  exact fun p => r.congr c p.1 p.2

/-- With specified leading part. -/
theorem response (h : R.TinyM B) (reg : F.RegularM f)
    {i : Set T} {g'} (a : R.DiffM (.mask i 0) g g') (e : F.EqM f (g + B f)) :
    R.DiffM (.mask i 0) f g' := by
  have r := h.gain (h.solve reg a.left e)
  have s : R.GoodM (Grade.mask i 0).up (g+B f-g') := by
    rw [add_sub_right_comm]
    exact a.tail.add r
  exact DiffM.congr (fun j k => ⟨a.right j k,s j k⟩) e.symm Joint.refl

end TinyM

/-! ## Transferring linear formulas -/

theorem identity : R.BaseM (fun _ _ _ => 1) (fun _ _ _ => 1) := by
  intro j k
  rcases eq_or_ne j k with rfl | h
  · simp only [Matrix.one_apply_eq]; exact .one
  · simp only [Matrix.one_apply_ne h]; exact .zero

theorem axis_base : R.BaseV (fun _ _ _ => axis) (fun _ _ _ => axis) := by
  intro j
  rcases eq_or_ne j 0 with rfl | h
  · simp only [axis, Pi.single_eq_same]; exact .one
  · simp only [axis, Pi.single_eq_of_ne h]; exact .zero

namespace TestM
variable {y : Bool → F.Breeze} {y' : F.Breeze}
    {p p' v v' : F.Rod} {g g' u u' : F.Breeze}

theorem cut (hy : R.TestM s m y y') (hp : R.BaseV p p') (hv : R.BaseV v v') :
    R.TestM s m
      (fun b z i x => SW.cut (p z i x) (v z i x) (y b z i x))
      (fun z i x => SW.cut (p' z i x) (v' z i x) (y' z i x)) := by
  ink [hy,hp,hv,identity (R:=R)]

private theorem sw_test (hy : R.TestM s m y y') (hp : R.BaseV p p') (hv : R.BaseV v v') :
    R.TestM s m
      (fun b z i x => SW.test (p z i x) (v z i x) (y b z i x))
      (fun z i x => SW.test (p' z i x) (v' z i x) (y' z i x)) := by
  ink [hy,hp,hv,identity (R:=R)]

theorem scale {q q'} (hy : R.TestM s m y y') (hq : R.Base q q') :
    R.TestM s m (fun b z i x => q z i x • y b z i x)
      (fun z i x => q' z i x • y' z i x) :=
  fun _ _ => Test.act hq (hy ..)

theorem virtual {q q'} (hy : R.TestM s m y y') (hg : R.BaseM g g')
    (hp : R.BaseV p p') (hv : R.BaseV v v') (hq : R.Base q q') :
    R.TestM s m
      (fun b z i x => SW.virtual (g z i x) (p z i x) (v z i x) (q z i x) (y b z i x))
      (fun z i x => SW.virtual (g' z i x) (p' z i x) (v' z i x) (q' z i x) (y' z i x)) := by
  simp only [SW.virtual, SW.virtualTop]
  refine scale (cut ?_ hp hv) hq
  ink [sw_test hy hp hv,hg]

theorem complement (hy : R.TestM s m y y') (hg : R.BaseM g g')
    (hp : R.BaseV p p') (hv : R.BaseV v v') :
    R.TestM s m
      (fun b z i x => SW.complement (g z i x) (p z i x) (v z i x) (y b z i x))
      (fun z i x => SW.complement (g' z i x) (p' z i x) (v' z i x) (y' z i x)) := by
  have r : R.BaseV
      (fun z i x => SW.partner (g z i x) (p z i x) (v z i x))
      (fun z i x => SW.partner (g' z i x) (p' z i x) (v' z i x)) := by
    ink [hg,hp,hv]
  have s' : R.BaseM
      (fun z i x => SW.screen (g z i x) (p z i x) (v z i x))
      (fun z i x => SW.screen (g' z i x) (p' z i x) (v' z i x)) := by
    ink [r,hg,hp]
  simp only [SW.complement]
  refine cut ?_ hp hv
  ink [sw_test hy hp hv,r,s']

theorem symbol (hy : R.TestM s m y y') (hg : R.BaseM g g') (hu : R.BaseM u u')
    (hp : R.BaseV p p') :
    R.TestM s m
      (fun b z i x => EE.symbol (g z i x) (u z i x) (p z i x) (y b z i x))
      (fun z i x => EE.symbol (g' z i x) (u' z i x) (p' z i x) (y' z i x)) := by
  have h : R.TestM s m
      (fun b z i x => EE.ricciSymbol (u z i x) (p z i x) (y b z i x))
      (fun z i x => EE.ricciSymbol (u' z i x) (p' z i x) (y' z i x)) := by
    ink [hu,hp,hy]
  ink [h,hg,hu]

variable {dg dg' : ∀ z : Zoom, F.Case z → Pnt → Fin 4 → SW.Mat KC}
    {ddg ddg' : ∀ z : Zoom, F.Case z → Pnt → Fin 4 → Fin 4 → SW.Mat KC}
    {dy : Bool → ∀ z : Zoom, F.Case z → Pnt → Fin 4 → SW.Mat KC}
    {dy' : ∀ z : Zoom, F.Case z → Pnt → Fin 4 → SW.Mat KC}
    {ddy : Bool → ∀ z : Zoom, F.Case z → Pnt → Fin 4 → Fin 4 → SW.Mat KC}
    {ddy' : ∀ z : Zoom, F.Case z → Pnt → Fin 4 → Fin 4 → SW.Mat KC}

theorem linDensity {Λ Λ' μ μ'} (hy : R.TestM s m y y')
    (hΛ : R.Base Λ Λ') (hμ : R.Base μ μ')
    (hg : R.BaseM g g') (hu : R.BaseM u u')
    (hdg : ∀ j, R.BaseM (fun z i x => dg z i x j) (fun z i x => dg' z i x j))
    (hddg : ∀ j k, R.BaseM (fun z i x => ddg z i x j k) (fun z i x => ddg' z i x j k))
    (hdy : ∀ j, R.TestM s m (fun b z i x => dy b z i x j) (fun z i x => dy' z i x j))
    (hddy : ∀ j k, R.TestM s m (fun b z i x => ddy b z i x j k) (fun z i x => ddy' z i x j k)) :
    R.TestM s m
      (fun b z i x => EE.linDensity (Λ z i x) (μ z i x) (g z i x) (u z i x)
        (dg z i x) (ddg z i x) (y b z i x) (dy b z i x) (ddy b z i x))
      (fun z i x => EE.linDensity (Λ' z i x) (μ' z i x) (g' z i x) (u' z i x)
        (dg' z i x) (ddg' z i x) (y' z i x) (dy' z i x) (ddy' z i x)) := by
  have linInv : R.TestM s m
      (fun b z i x => EE.linInv (u z i x) (y b z i x))
      (fun z i x => EE.linInv (u' z i x) (y' z i x)) := by
    ink [hu,hy]
  have christ j k l : R.Base
      (fun z i x => EE.christ (u z i x) (dg z i x) j k l)
      (fun z i x => EE.christ (u' z i x) (dg' z i x) j k l) := by
    ink [hu,hdg]
  have dChrist j k l r : R.Base
      (fun z i x => EE.dChrist (u z i x) (dg z i x) (ddg z i x) j k l r)
      (fun z i x => EE.dChrist (u' z i x) (dg' z i x) (ddg' z i x) j k l r) := by
    ink [hu,hdg,hddg]
  have ricci : R.BaseM
      (fun z i x => EE.ricci (u z i x) (dg z i x) (ddg z i x))
      (fun z i x => EE.ricci (u' z i x) (dg' z i x) (ddg' z i x)) := by
    ink [dChrist,christ]
  have linChrist j k l : R.Test s m
      (fun b z i x => EE.linChrist (u z i x) (dg z i x) (y b z i x) (dy b z i x) j k l)
      (fun z i x => EE.linChrist (u' z i x) (dg' z i x) (y' z i x) (dy' z i x) j k l) := by
    ink [linInv,hu,hdg,hdy]
  have linRaise j : R.TestM s m
      (fun b z i x => EE.linRaise (u z i x) (y b z i x) (dg z i x j) (dy b z i x j))
      (fun z i x => EE.linRaise (u' z i x) (y' z i x) (dg' z i x j) (dy' z i x j)) := by
    ink [linInv,hu,hdg,hdy]
  have linDChrist j k l r : R.Test s m
      (fun b z i x => EE.linDChrist (u z i x) (dg z i x) (ddg z i x) (y b z i x)
        (dy b z i x) (ddy b z i x) j k l r)
      (fun z i x => EE.linDChrist (u' z i x) (dg' z i x) (ddg' z i x) (y' z i x)
        (dy' z i x) (ddy' z i x) j k l r) := by
    ink [linRaise,linInv,hu,hdg,hddg,hdy,hddy]
  have linRicci : R.TestM s m
      (fun b z i x => EE.linRicci (u z i x) (dg z i x) (ddg z i x) (y b z i x)
        (dy b z i x) (ddy b z i x))
      (fun z i x => EE.linRicci (u' z i x) (dg' z i x) (ddg' z i x) (y' z i x)
        (dy' z i x) (ddy' z i x)) := by
    ink [linDChrist,linChrist,christ]
  have einstein : R.BaseM
      (fun z i x => EE.einstein (Λ z i x) (g z i x) (u z i x) (dg z i x)
        (ddg z i x))
      (fun z i x => EE.einstein (Λ' z i x) (g' z i x) (u' z i x) (dg' z i x)
        (ddg' z i x)) := by
    ink [ricci,hΛ,hg,hu]
  have linEinstein : R.TestM s m
      (fun b z i x => EE.linEinstein (Λ z i x) (g z i x) (u z i x) (dg z i x)
        (ddg z i x) (y b z i x) (dy b z i x) (ddy b z i x))
      (fun z i x => EE.linEinstein (Λ' z i x) (g' z i x) (u' z i x) (dg' z i x)
        (ddg' z i x) (y' z i x) (dy' z i x) (ddy' z i x)) := by
    ink [linRicci,linInv,ricci,hΛ,hg,hu,hy]
  ink [linEinstein,einstein,linInv,hu,hμ,hy]

theorem mid (hy : R.TestM s m y y') (hg : R.BaseM g g') (hu : R.BaseM u u')
    (hdg : ∀ j, R.BaseM (fun z i x => dg z i x j) (fun z i x => dg' z i x j))
    {dp dp' : ∀ z : Zoom, F.Case z → Pnt → Fin 4 → SW.Vec KC} (hp : R.BaseV p p')
    (hdp : ∀ j, R.BaseV (fun z i x => dp z i x j) (fun z i x => dp' z i x j))
    (hdy : ∀ j, R.TestM s m (fun b z i x => dy b z i x j) (fun z i x => dy' z i x j)) :
    R.TestM s m
      (fun b z i x => SW.mid (g z i x) (u z i x) (dg z i x) (p z i x) (dp z i x)
        (y b z i x) (dy b z i x))
      (fun z i x => SW.mid (g' z i x) (u' z i x) (dg' z i x) (p' z i x) (dp' z i x)
        (y' z i x) (dy' z i x)) := by
  unfold SW.mid
  refine linDensity ?_ ?_ ?_ hg hu hdg ?_ ?_ ?_
  · ink []
  · exact Diff.zero
  · exact Diff.one
  · ink []
  · ink [hp,hy]
  · ink [hp,hy,hdp,hdy]

end TestM

theorem TestV.writeTT {a : Bool → F.Spin} {a' : F.Spin} (ha : R.TestV s m a a')
    {h h' : ∀ z : Zoom, F.Case z → Pnt → Fin 2 → SW.Mat KC}
    (hh : ∀ j, R.BaseM (fun z i x => h z i x j) (fun z i x => h' z i x j)) :
    R.TestM s m
      (fun b z i x => SW.writeTT (h z i x) (a b z i x))
      (fun z i x => SW.writeTT (h' z i x) (a' z i x)) := by
  simp only [SW.writeTT, Fin.sum_univ_two]
  ink [ha,hh]

end Rack

namespace Family

abbrev Drift (F : Family) := ∀ z : Zoom, F.Case z → Pnt → Pnt

def WarmV (F : Family) {ι : Type} (f : F.Tape ι) : Prop :=
  ∀ j, F.Warm fun z i x => f z i x j

theorem WarmV.at {ι : Type} [Finite ι] {f : F.Tape ι} (a : F.WarmV f) :
    F.Area fun z i x => HolAt (f z i) x := by
  refine (area_finite a).mp fun z i x w => Hol.at_disc (r:=F.w i) ?_ mem_disc_self
  exact hol_pi_iff.mpr w

theorem WarmM.at {f} (a : F.WarmM f) :
    F.Area fun z i x => HolAt (f z i) x := by
  refine (area_finite fun j => area_finite (a j)).mp fun z i x w =>
    Hol.at_disc (r:=F.w i) ?_ mem_disc_self
  exact hol_pi_iff.mpr fun j => hol_pi_iff.mpr (w j)

omit [FrameTheory] in
theorem difZ_entry [ArcTheory] [Zoom] {f : Wave} {x} (h : HolAt f x) (j k) (v) :
    difZ (fun y => f y j k) x v = difZ f x v j k := by
  have hj : HolAt (fun y => f y j) x := HolAt.apply h j
  exact (hj.difZ_apply k v).trans (congrFun (HolAt.difZ_apply h j v) k)

omit [FrameTheory] in
theorem steer [ArcTheory] [Zoom] {f : Pnt → KC} {x} (h : HolAt f x) (v : Pnt) :
    ∑ j, (v j : KC) * difZ f x (Pi.single j 1) = difZ f x v := by
  conv_rhs => rw [← Finset.univ_sum_single v]
  rw [h.difZ_dir_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← KC.smul_def, ← h.difZ_dir_smul]
  rw [← Pi.single_smul, smul_eq_mul, mul_one]

theorem of_control {f : F.Breeze}
    (a : F.Ev fun z i => (F.scene i).toPatch.Control (F.w i) (f z i)) :
    F.RegularM f := by
  intro j k
  refine ⟨a.mp fun _ _ h x hx => Hol.apply (Hol.apply (h.hol x hx) j) k, a.mp ?_⟩
  intro z i h
  obtain ⟨q,b⟩ := h.bound
  exact ⟨q,fun x hx => b x hx j k⟩

end Family

namespace Rack

variable {T : Type} {R : Rack F T} {s : Grade F T} {m : Bool} {ι : Type}

theorem TestV.warm {u} {a : F.Tape ι} (h : R.TestV s m u a) (b) : F.WarmV (u b) :=
  fun j => (h j).warm b

theorem GoodV.warm {a : F.Tape ι} (h : R.GoodV s a) : F.WarmV a :=
  fun j => (h j).regular.warm

theorem TestV.right {u} {a : F.Tape ι} (h : R.TestV s m u a) : R.GoodV s a :=
  fun j => (h j).runs.right

theorem TestM.right {u a} (h : R.TestM s m u a) : R.GoodM s a :=
  fun j k => (h j k).runs.right

def Steering (R : Rack F T) (v v' : F.Drift) : Prop :=
  ∀ j, R.Base (fun z i x => (v z i x j : KC)) (fun z i x => (v' z i x j : KC))

variable {v v' : F.Drift} [ArcTheory]

theorem Test.der {f f'} (h : R.Test s m f f') (hv : R.Steering v v') :
    R.Test s m
      (fun b z i x => difZ (f b z i) x (v z i x))
      (fun z i x => difZ (f' z i) x (v' z i x)) :=
  (sum Finset.univ fun j => act (hv j) (h.part j)).congr
    (fun b => (h.warm b).at.mp fun _ _ _ k => steer k _)
    (h.runs.right.regular.warm.at.mp fun _ _ _ k => steer k _)

theorem TestV.der [Finite ι] {f} {f' : F.Tape ι} (h : R.TestV s m f f') (hv : R.Steering v v') :
    R.TestV s m
      (fun b z i x => difZ (f b z i) x (v z i x))
      (fun z i x => difZ (f' z i) x (v' z i x)) :=
  fun j => ((h j).der hv).congr
    (fun b => (h.warm b).at.mp fun _ _ _ k => k.difZ_apply j _)
    (h.right.warm.at.mp fun _ _ _ k => k.difZ_apply j _)

theorem TestM.der {f f'} (h : R.TestM s m f f') (hv : R.Steering v v') :
    R.TestM s m
      (fun b z i x => difZ (f b z i) x (v z i x))
      (fun z i x => difZ (f' z i) x (v' z i x)) :=
  fun j k => ((h j k).der hv).congr
    (fun b => (h.warm b).at.mp fun _ _ _ w => difZ_entry w j k _)
    (h.right.regular.warm.at.mp fun _ _ _ w => difZ_entry w j k _)

theorem DiffM.der {f f'} (h : R.DiffM s f f') (hv : R.Steering v v') :
    R.DiffM s
      (fun z i x => difZ (f z i) x (v z i x))
      (fun z i x => difZ (f' z i) x (v' z i x)) :=
  (h.absolute.der hv).get

theorem DiffV.der [Finite ι] {f f' : F.Tape ι} (h : R.DiffV s f f') (hv : R.Steering v v') :
    R.DiffV s
      (fun z i x => difZ (f z i) x (v z i x))
      (fun z i x => difZ (f' z i) x (v' z i x)) :=
  (h.absolute.der hv).get

end Rack

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Taylor
