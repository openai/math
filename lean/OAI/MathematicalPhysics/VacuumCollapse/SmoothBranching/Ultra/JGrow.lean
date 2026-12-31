module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Pointwise smooth jets

`SmoothJetAt b A f x`: the function is internally smooth, and every standard
jet is bounded by A (budget b). For sharing rules, `JAt s ...` includes the
internal smoothness only if `s : Prop` holds. Thus `JAt False ...` just means
`AllJetAt`.

## Tactic

`jgrow [h,g,...]` solves goals `AllJetAt` or `JAt` by applying jet rules then
checking bounds via `ugrow`. Pass explicit proof terms, like `linarith only`.
See end of file for examples.

* Include any number of hints, some jet estimates, some `ugrow` hints.
  No other context. Jet predicates should be visible (or via abbreviations).
* The goal function is decomposed by syntactic operations after beta-reduction,
  stopping at any function given as a jet hint *at that point*. No backtracking.
  `AllJetAt` goal accepts either as hint. Can weaken budget if source budget
  is base, or via direct comparison in hints.
* Arithmetic (+, -, •, *, ^ Nat, ⁻¹, /), pairs and projections, CLM application.
  Compositions (only fallback): for `g (f y)` with outer estimate explicitly
  provided for `g` *at* `f x`, the inner must cost O(1).
* Costs: as `ugrow` sees them. E.g. `c` constant w.r.t. the differentiation
  variable (even a compound expression) costs the single term `‖c‖`; for
  vector constants you may need hints even if it's zero! Inverses of varying
  functions need nonvanishing of value (and jet ≲ value). Bounds fed to
  `ugrow` are *only* the explicit non-jet hints; e.g. pass `h.val` as needed.
* If needed, provide more jet hints using lemmas manually.
* Prefer small problems. On larger ones beware exponential case splits, as
  in `ugrow`. Meta interface `JGrow.prove` allows extra operations.

See also JetAt.lean.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra

set_option autoImplicit false

@[expose] public section

open scoped Topology ContDiff FastInstances FastInstances.Normed
open Filter

variable {E F G H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- `AllJetAt` with the option of requiring internal smoothness too. -/
structure JAt (s : Prop) (b : Budget) (A : Hy ℝ) (f : Hy (E → F)) (x : Hy E) : Prop where
  jet : AllJetAt b A f x
  sm_if : s → Ev (ContDiffAt ℝ ∞ f x)

abbrev SmoothJetAt := @JAt E F _ _ _ _ True

variable {s : Prop} {b : Budget} {A B : Hy ℝ} {f g : Hy (E → F)} {x : Hy E}

theorem AllJetAt.jAt (h : AllJetAt b A f x) : JAt False b A f x :=
  ⟨h, False.elim⟩

namespace JAt
open scoped Grow

theorem sm (h : SmoothJetAt b A f x) : Ev (ContDiffAt ℝ ∞ f x) :=
  h.sm_if trivial

theorem val (h : JAt s b A f x) : ‖f x‖ ≲[b] A := h.jet.val

theorem mono (h : JAt s b A f x) (hA : A ≲[b] B) : JAt s b B f x :=
  ⟨h.jet.mono hA, h.sm_if⟩

theorem mono_budget {c : Budget} (h : JAt s b A f x) (hb : b ≤ c) : JAt s c A f x :=
  ⟨h.jet.mono_budget hb, h.sm_if⟩

theorem congr (h : JAt s b A f x) (he : Ev (g =ᶠ[𝓝 x] f)) : JAt s b A g x :=
  ⟨h.jet.congr he, fun hs => he.mp ((h.sm_if hs).mono fun h => h.congr_of_eventuallyEq)⟩

theorem congr_point {y : Hy E} (h : JAt s b A f x) (he : Ev (x = y)) :
    JAt s b A f y :=
  ⟨h.jet.congr_point he, fun hs => he.mp ((h.sm_if hs).mono fun h e => e ▸ h)⟩

protected theorem fderiv (h : JAt s b A f x) : JAt s b A (fderiv ℝ f) x :=
  ⟨h.jet.fderiv, fun hs => (h.sm_if hs).mono fun h => h.fderiv_right (by simp)⟩

theorem const {c : Hy F} (hc : ‖c‖ ≲[b] A) : JAt s b A (fun _ => c) x :=
  ⟨.const hc, fun _ => .of_forall contDiffAt_const⟩

theorem zero : JAt s b A (fun _ => (0 : F)) x :=
  ⟨.zero, fun _ => .of_forall contDiffAt_const⟩

protected theorem id (hx : ‖x‖ ≲[b] 1) : JAt s b 1 (fun y => y) x :=
  ⟨.id hx, fun _ => .of_forall contDiffAt_id⟩

theorem of_clm {L : Hy (E →L[ℝ] F)} (hL : ‖L‖ ≲[b] A) (hv : ‖L x‖ ≲[b] A) :
    JAt s b A (fun y => L y) x :=
  ⟨.of_clm hL hv, fun _ => .of_forall L.contDiff.contDiffAt⟩

theorem map (L : F →L[ℝ] G) (hf : JAt s b A f x) :
    JAt s b A (fun y => L (f y)) x :=
  ⟨hf.jet.map L, fun hs => (hf.sm_if hs).mono fun h => L.contDiff.comp_contDiffAt x h⟩

theorem neg (hf : JAt s b A f x) : JAt s b A (fun y => -f y) x :=
  ⟨hf.jet.neg, fun hs => (hf.sm_if hs).mono fun h => h.neg⟩

theorem fst {f : Hy (E → F × G)} (hf : JAt s b A f x) :
    JAt s b A (fun y => (f y).1) x :=
  ⟨hf.jet.fst, fun hs => (hf.sm_if hs).mono fun h => h.fst⟩

theorem snd {f : Hy (E → F × G)} (hf : JAt s b A f x) :
    JAt s b A (fun y => (f y).2) x :=
  ⟨hf.jet.snd, fun hs => (hf.sm_if hs).mono fun h => h.snd⟩

theorem add (hf : JAt s b A f x) (hg : JAt s b A g x) :
    JAt s b A (fun y => f y + g y) x :=
  ⟨hf.jet.add hg.jet, fun hs =>
   (hg.sm_if hs).mp ((hf.sm_if hs).mono fun h g => h.add g)⟩

theorem sub (hf : JAt s b A f x) (hg : JAt s b A g x) :
    JAt s b A (fun y => f y - g y) x :=
  ⟨hf.jet.sub hg.jet, fun hs =>
   (hg.sm_if hs).mp ((hf.sm_if hs).mono fun h g => h.sub g)⟩

theorem prodMk {g : Hy (E → G)} (hf : JAt s b A f x) (hg : JAt s b A g x) :
    JAt s b A (fun y => (f y, g y)) x :=
  ⟨hf.jet.prodMk hg.jet, fun hs =>
   (hg.sm_if hs).mp ((hf.sm_if hs).mono fun h g => h.prodMk g)⟩

theorem comp_left {g : Hy (F → G)} (hf : JAt s b 1 f x) (hg : JAt s b A g (f x)) :
    JAt s b A (fun y => g (f y)) x :=
  ⟨hf.jet.comp_left hg.jet, fun hs =>
   (hg.sm_if hs).mp ((hf.sm_if hs).mono fun h g => g.comp x h)⟩

theorem clm_apply {f : Hy (E → F →L[ℝ] G)} (hf : JAt s b A f x) (hg : JAt s b B g x) :
    JAt s b (A * B) (fun y => f y (g y)) x :=
  ⟨hf.jet.clm_apply hg.jet, fun hs =>
   (hg.sm_if hs).mp ((hf.sm_if hs).mono fun h g => h.clm_apply g)⟩

theorem smul {f : Hy (E → ℝ)} (hf : JAt s b A f x) (hg : JAt s b B g x) :
    JAt s b (A * B) (fun y => f y • g y) x :=
  ⟨hf.jet.smul hg.jet, fun hs =>
   (hg.sm_if hs).mp ((hf.sm_if hs).mono fun h g => h.smul g)⟩

theorem mul {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] {f g : Hy (E → R)}
    (hf : JAt s b A f x) (hg : JAt s b B g x) :
    JAt s b (A * B) (fun y => f y * g y) x :=
  ⟨hf.jet.mul hg.jet, fun hs =>
   (hg.sm_if hs).mp ((hf.sm_if hs).mono fun h g => h.mul g)⟩

theorem comp_add_left (a : Hy E) (hf : JAt s b A f (a + x)) :
    JAt s b A (fun y => f (a + y)) x :=
  ⟨hf.jet.comp_add_left _, fun hs =>
   (hf.sm_if hs).mono fun h => h.comp x (contDiffAt_const.add contDiffAt_id)⟩

theorem comp_centered {g : Hy (F → G)} (hg : JAt s b A g (f x))
    (hf : JAt s b 1 (fun y => f y - f x) x) :
    JAt s b A (fun y => g (f y)) x :=
  ⟨hg.jet.comp_centered (f := f) hf.jet, fun hs =>
   (hf.sm_if hs).mp ((hg.sm_if hs).mono fun g h => g.comp x
     (by simpa using h.add (contDiffAt_const (c := f x))))⟩

theorem bilinear (L : F →L[ℝ] G →L[ℝ] H) {g : Hy (E → G)}
    (hf : JAt s b A f x) (hg : JAt s b B g x) :
    JAt s b (A * B) (fun y => L (f y) (g y)) x :=
  (hf.map L).clm_apply hg

theorem sum {ι : Type*} {t : Finset ι} {f : Hy (ι → E → F)}
    (h : ∀ i ∈ t, JAt s b A (f i) x) : JAt s b A (fun y => ∑ i ∈ t, f i y) x := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (F := F) (A := A) (b := b) (s := s) (x := x))
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

section
variable {ι : Type*} [Fintype ι] {W : ι → Type*}
variable [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace ℝ (W i)]
variable {p : Hy (E → ∀ i, W i)}

theorem apply (hp : JAt s b A p x) (i : ι) : JAt s b A (fun y => p y i) x :=
  hp.map (.proj (φ := W) i)

theorem pi (hp : ∀ i, JAt s b A (fun y => p y i) x) : JAt s b A p x :=
  ⟨.pi (fun i => (hp i).jet), fun hs =>
   have h : Ev (∀ i, ContDiffAt ℝ ∞ (fun y => p y i) x) :=
     eventually_all.mpr fun i => (hp i).sm_if hs
   h.mono fun h => contDiffAt_pi.mpr h⟩

end

section
open SmoothBranching.Extensions
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {f : Hy ((ι → ℝ) → F)} {x : Hy (ι → ℝ)}

protected theorem pd (i : Hy ι) (h : JAt s b A f x) : JAt s b A (pd i f) x :=
  ⟨h.jet.pd i, fun hs => (h.sm_if hs).mono fun h => h.pd i (by simp)⟩

protected theorem pds (l : List ι) (h : JAt s b A f x) :
    JAt s b A (pds l f) x :=
  ⟨h.jet.pds l, fun hs => (h.sm_if hs).mono fun h => h.pds l (by
    rw [← WithTop.coe_natCast, ← WithTop.coe_add, WithTop.coe_le_coe]; exact le_top)⟩

end

theorem of_near {f : E → F} {y : E} (hf : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ ∞ f z)
    (hx : Near (𝓝 y) x) : JAt s b 1 f x :=
  ⟨.of_near hf.self_of_nhds hx, fun _ => hx.ev hf⟩

theorem of_compact {f : E → F} {t : Set E} (ht : IsCompact t)
    (hf : ∀ y ∈ t, ContDiffAt ℝ ∞ f y) (hx : Ev (x ∈ t)) : JAt s b 1 f x :=
  ⟨.of_compact ht hf hx, fun _ => hx.mono (hf x)⟩

theorem mono_s {t : Prop} (h : JAt s b A f x) (hst : t → s) : JAt t b A f x :=
  ⟨h.jet, fun ht => h.sm_if (hst ht)⟩

theorem const' (c : Hy F) : JAt s b ‖c‖ (fun _ => c) x :=
  .const (by ugrow [])

theorem id' : JAt s b (1 + ‖x‖) (fun y => y) x :=
  .of_clm (L := ContinuousLinearMap.id ℝ E) (by ugrow []) (by simp; ugrow [])

theorem add' (hf : JAt s b A f x) (hg : JAt s b B g x) :
    JAt s b (|A| + |B|) (fun y => f y + g y) x :=
  .add (hf.mono (by ugrow [])) (hg.mono (by ugrow []))

theorem sub' (hf : JAt s b A f x) (hg : JAt s b B g x) :
    JAt s b (|A| + |B|) (fun y => f y - g y) x :=
  .sub (hf.mono (by ugrow [])) (hg.mono (by ugrow []))

theorem prodMk' {g : Hy (E → G)} (hf : JAt s b A f x) (hg : JAt s b B g x) :
    JAt s b (|A| + |B|) (fun y => (f y, g y)) x :=
  .prodMk (hf.mono (by ugrow [])) (hg.mono (by ugrow []))

theorem pow {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] {f : Hy (E → R)}
    (hf : JAt s b A f x) (n : ℕ) :
    JAt s b (A ^ n) (fun y => (f y) ^ n) x := by
  induction n with
  | zero => simp only [pow_zero]; exact .const (by ugrow [])
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

/-- Multiplication by an arbitrary normed-algebra scalar (see also `smul` for ℝ). -/
theorem algSMul {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [Module R F]
    [IsBoundedSMul R F] [IsScalarTower ℝ R F] {f : Hy (E → R)}
    (hf : JAt s b A f x) (hg : JAt s b B g x) :
    JAt s b (A * B) (fun y => f y • g y) x :=
  hf.bilinear (.lsmul ℝ R) hg

theorem inv {K : Type*} [NormedField K] [NormedAlgebra ℝ K]
    {f : Hy (E → K)} (hf : JAt s b A f x)
    (h₁ : Ev (‖f x‖ ≠ 0)) (h₂ : A ≲[b] ‖f x‖) :
    JAt s b A⁻¹ (fun y => (f y)⁻¹) x := by
  have hn : Ev (f x ≠ 0) := h₁.mono fun h => norm_ne_zero_iff.mp h
  have hc : JAt s b ‖f x‖⁻¹ (fun _ => (f x)⁻¹) x := .const (by simp only [norm_inv]; ugrow [])
  have hf' : JAt s b 1 (fun y => f y * (f x)⁻¹) x :=
    (hf.mul hc).mono (by ugrow [h₂])
  have hi : JAt s b 1 Inv.inv (f x * (f x)⁻¹) :=
    of_compact isCompact_singleton
      (by rintro _ rfl; exact contDiffAt_inv ℝ (one_ne_zero (α := K)))
      (hn.mono fun h => mul_inv_cancel₀ h)
  refine (((hf'.comp_left hi).mul hc).mono (by ugrow [h₂,hf.val])).congr ?_
  exact hn.mono fun h => Eventually.of_forall (by
    intro; simp only [mul_inv, inv_inv, mul_assoc, mul_inv_cancel₀ h, mul_one])

theorem div {K : Type*} [NormedField K] [NormedAlgebra ℝ K]
    {f g : Hy (E → K)} (hf : JAt s b A f x) (hg : JAt s b B g x)
    (h₁ : Ev (‖g x‖ ≠ 0)) (h₂ : B ≲[b] ‖g x‖) :
    JAt s b (A / B) (fun y => f y / g y) x := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv h₁ h₂)

theorem div_const {K : Type*} [NormedField K] [NormedAlgebra ℝ K]
    {f : Hy (E → K)} (hf : JAt s b A f x) (d : Hy K) :
    JAt s b (A * ‖d⁻¹‖) (fun y => f y / d) x := by
  simp only [div_eq_mul_inv]; exact hf.mul (const' _)

end JAt

end

meta section
namespace JGrow

open Lean Meta

structure Target where
  dom : Expr
  smooth : Expr
  budget : Expr
  scale : Expr
  fn : Expr
  point : Expr
  isAll : Bool

partial def parse? (e : Expr) : MetaM (Option Target) := withReducible do
  let e := (← whnfCore e).consumeMData
  match_expr e with
  | JAt d _ _ _ _ _ s b a f x => return some ⟨d,s,b,a,f,x,false⟩
  | AllJetAt d _ _ _ _ _ b a f x => return some ⟨d,mkConst ``False,b,a,f,x,true⟩
  | _ =>
    if let some e' ← unfoldDefinition? e then
      withIncRecDepth <| parse? e'
    else return none

def wrapI (e : Expr) : Expr :=
  mkLambda `i .instImplicit (mkConst ``UIdx) e

def Target.wrap (t : Target) (e : Expr) : Expr :=
  wrapI (mkLambda `y .default t.dom e)

structure Ctx where
  target : Target
  jets : Array (Target × Expr) := #[]
  hints : Array Expr := #[]
  ops : Array (Name × Nat × Nat × Name)
  hook : Grow.Hook

def fit (x y : Expr) : MetaM Bool :=
  withImplicit <| isDefEqGuarded x y

def adapt (c : Ctx) (t : Target) (h : Expr) : MetaM Expr := do
  let mut p := h
  if t.isAll then p ← mkAppM ``AllJetAt.jAt #[p]
  unless ← fit t.smooth c.target.smooth do
    if c.target.smooth.isConstOf ``False then
      p ← mkAppM ``JAt.jet #[p]
      p ← mkAppM ``AllJetAt.jAt #[p]
    else throwError "jgrow: smoothness mismatch"
  unless ← fit t.budget c.target.budget do
    p ← mkAppM ``JAt.mono_budget #[p,←budgetLe]
  return p
where
  budgetLe : MetaM Expr := do
    if ← fit t.budget (mkConst ``Budget.base) then
      return mkApp (mkConst ``Budget.base_le) c.target.budget
    let prop ← mkLe t.budget c.target.budget
    for h in c.hints do
      if ← fit (← inferType h) prop then return h
    throwError "jgrow: provide {prop}"

def solveSide (c : Ctx) (p : Expr) : MetaM Expr := do
  let arg := (← inferType p).bindingDomain!
  try return mkApp p (← Grow.prove arg c.hints c.hook)
  catch ex => throwError "jgrow: comparison {arg}:\n{ex.toMessageData}"

def setScale (c : Ctx) (p a : Expr) : MetaM Expr := do
  let m ← mkAppOptM ``JAt.mono ((Array.replicate 9 none) ++ #[some a, none, none, some p])
  solveSide c m

def known? (c : Ctx) (f x : Expr) : MetaM (Option Expr) := do
  for (t,h) in c.jets do
    if (← fit t.fn f) && (← fit t.point x) then
      return some (← adapt c t h)
  return none

def builtin : Array (Name × Nat × Nat × Name) :=
  #[ (``Neg.neg, 3, 1, ``JAt.neg), (``HAdd.hAdd, 6, 2, ``JAt.add'),
     (``HSub.hSub, 6, 2, ``JAt.sub'), (``HMul.hMul, 6, 2, ``JAt.mul),
     (``HSMul.hSMul, 6, 2, ``JAt.algSMul),
     (``Prod.mk, 4, 2, ``JAt.prodMk'), (``Prod.fst, 3, 1, ``JAt.fst), (``Prod.snd, 3, 1, ``JAt.snd),
     (``DFunLike.coe, 6, 2, ``JAt.clm_apply) ]

/-- Synthesize a proof with scale inferred bottom up. Input under loose index and argument. -/
partial def visit (c : Ctx) (e : Expr) : MetaM Expr := withIncRecDepth do
  checkSystem "jgrow"
  let t := c.target
  let e := e.consumeMData
  if let some h ← known? c (t.wrap e) t.point then return h
  if e.isBVar && e.bvarIdx! == 0 then
    return ← mkAppOptM ``JAt.id' #[none, none, none, t.smooth, t.budget, t.point]
  unless e.hasLooseBVar 0 do
    let k := wrapI (e.lowerLooseBVars 1 1)
    return ← mkAppOptM ``JAt.const'
      ((Array.replicate 6 none) ++ #[some t.smooth, t.budget, t.point, k])
  for (hd,a,n,lem) in c.ops do
    if e.isAppOfArity hd a then
      return ← mkAppM lem (← (e.getAppArgs.extract (a-n)).mapM (visit c))

  match_expr e with
  | HPow.hPow _ _ _ _ f n =>
    unless n.hasLooseBVars do return ← mkAppM ``JAt.pow #[← visit c f, n]
  | Inv.inv _ _ f =>
    return ← solveSide c (← solveSide c (← mkAppM ``JAt.inv #[← visit c f]))
  | HDiv.hDiv _ _ _ _ f g =>
    unless g.hasLooseBVar 0 do
      return ← mkAppM ``JAt.div_const #[← visit c f, wrapI (g.lowerLooseBVars 1 1)]
    return ← solveSide c (← solveSide c (← mkAppM ``JAt.div #[← visit c f, ← visit c g]))
  | _ => pure ()
  if let .app g f := e then
    unless f.hasLooseBVars do
      return ← mkAppM ``JAt.apply #[← visit c g, f]
    unless g.hasLooseBVar 0 do
      let z := f.instantiate1 (mkApp t.point (mkBVar 0))
      if let some hg ← known? c (wrapI (g.lowerLooseBVars 1 1)) (wrapI z) then
        let one := wrapI (← mkNumeral (mkConst ``Real) 1)
        return ← mkAppM ``JAt.comp_left #[← setScale c (← visit c f) one, hg]
  throwError "jgrow: need a jet estimate for {t.wrap e}"

/-- Inputs fully elaborated. To extend the arithmetic with e.g. a binary
operation `foo` (arity 7 counting parameters), pass an ops entry
`(foo,7,2,myRule)`, where `myRule` should look like `JAt.add'`: takes proofs
at any two input radii to an estimate. -/
public def prove (goal : Expr) (hs : Array Expr)
    (ops : Array (Name × Nat × Nat × Name) := #[])
    (hook : Grow.Hook := fun _ => pure #[]) : MetaM Expr := do
  let some t ← parse? goal | throwError "jgrow: expected JAt or AllJetAt"
  let mut c : Ctx := { target := t, ops := ops ++ builtin, hook }
  for h in hs do
    if let some k ← parse? (← inferType h) then
      c := { c with jets := c.jets.push (k,h) }
    else c := { c with hints := c.hints.push h }
  let body ← Core.betaReduce (mkApp2 t.fn (mkBVar 1) (mkBVar 0))
  let mut p ← setScale c (← visit c body) t.scale
  if t.isAll then p ← mkAppM ``JAt.jet #[p]
  unless ← isDefEq (← inferType p) goal do throwError "jgrow: type mismatch"
  return p

open Elab Tactic

/-- Arithmetic with pointwise jets. See module doc. -/
scoped elab "jgrow" "[" hs:term,* "]" : tactic =>
  closeMainGoalUsing `jgrow fun target _ => do
    let hints ← hs.getElems.mapM fun h => elabTerm h none
    prove (← instantiateMVars target) (← hints.mapM instantiateMVars)

end JGrow
end

section
open scoped JGrow
open Ultra
open scoped FastInstances

variable (b : Budget) (A ε : Hy ℝ)
    (f g : Hy (ℝ → ℝ))

example (h : AllJetAt b A f 0) (w : AllJetAt b ε g 0) (i : ε ≲[b] A) :
    AllJetAt b A (fun y => (f y, y * g y + f y)) 0 := by
  jgrow [h,w,i]

example (m : Hy (ℝ × ℝ → ℝ →L[ℝ] ℝ))
    (hm : SmoothJetAt b 1 m (f 0, 0))
    (h : SmoothJetAt Budget.base 1 f 0) :
    SmoothJetAt b ε (fun y => ε • m (f y, y) (y ^ 2 - 1)) 0 := by
  jgrow [h,hm]

example (h : AllJetAt b A f 0) (i : A ≲[b] f 0) (n : Ev (f 0 ≠ 0)) :
    AllJetAt b (1 / A) (fun y => (y + y) / f y) 0 := by
  jgrow [h,i,n]

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Hy (E × E))

example (v : Hy (E × E → Fin 4 → E)) (hv : AllJetAt b ε v p)
    (hp : ‖p‖ ≲[b] 1) (ha : A ≲[b] ε) :
    AllJetAt b ε (fun y => v y 0 + A • y.2) p := by
  jgrow [hv,hp,ha]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra
