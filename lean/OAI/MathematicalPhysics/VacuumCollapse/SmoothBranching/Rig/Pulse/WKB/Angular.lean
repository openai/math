module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse.WKB.Geometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AnalysisCompactIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Nonstationary
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.BudgetScale
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Angular stationary phase and packet estimates

As in Mk2.1. In a small angular cap, after integrating
with respect to angle, we see a single wave with phase the critical value,
amplitude gaining r/R. Subsequent integration with respect to radial
frequency gains rapid decay in d/r. Elsewhere, or for amplitudes vanishing
in the critical direction with a little room, we gain rapid decay in R/r.

* `plotjet` tactic for applying joint jet estimates.
* `Damping.damping` general oscillation estimate.
* Consequences for the angular integral. Use a radial `Window` and
  the angular window of Geometry. Integrate in radial frequency only
  (`train`), or in both (`glow`). See especially
  `train_decay`, `leak`, `envelope_jet`, `glow_split`, `glow_decay`.

We express the angular estimates in terms of an abstract plot q in the
target. X (x) is the parameter space (center) for such plots. The carrier
conditions for the phase concern q and the phase, including the crucial
exact incidence on-axis. See `Carrier` in Geometry. For amplitudes
we ask only joint jet bounds at the center and at modes in the window.
Thus we can conveniently work e.g. at a fixed spacetime target with
a single local plot there; the mode assumptions are tested everywhere
on the band but the integral takes care of all mode cutoffs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse.WKB

open scoped Ultra.Grow

set_option autoImplicit false

/-!
# Composing joint jet estimates

`plotjet [hs...] via [templates...] matching [equalities...]`, last two optional.
Like `pjet` (on `AllJetAt` only, also Seen) with vector norm rules enabled and
complex ofReal/re/im. Also backchains template plot composition.

* Template: another AllJetAt hint (same budget as goal), to estimate matching
  subterms. E.g., if a template estimates joint
  `(a,z) ↦ f a z` at `(a₀,z₀)`, match an expression `f x y` at that point via
  composition with the pair `(x,y)`, recursively estimating that pair at cost 1.
* Keep expressions syntactically consistent. The template body's head is
  checked (must have same head symbol after beta zeta and simple product projection reduction),
  then use unification
  at instances transparency, templating a product with holes; all holes must
  be determined. Does not look under lambdas or template-match subterms
  constant in the differentiation variable (can use regular hints).
* No backtracking: if a template matches, the center of the composing plot
  must also match. These point equalities get some basic simplification; can
  optionally supply Ev equations as simp lemmas here with `matching`.
* Each template used at most once along a path.
* Supply judiciously. Cost may add up with many matches or complex expressions
  or growth problems. Internally the tactic specializes estimates along
  plots and uses those additional hints to `jgrow`. As there, prefer no
  metavariables. Intended for these WKB files.
-/

section
namespace PlotJet
open Ultra
open scoped FastInstances FastInstances.Normed

public lemma apply_plot {E M F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {b : Budget} {A : Hy ℝ}
    {x : Hy E} {m : Hy M} {p : Hy (E → M)} {f : Hy (M → F)}
    (hf : AllJetAt b A f m) (hp : AllJetAt b 1 p x) (he : Ev (p x = m)) :
    AllJetAt b A (fun y => f (p y)) x :=
  hp.comp_left (hf.congr_point (he.mono fun h => h.symm))

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s : Prop} {b : Budget} {A : Hy ℝ} {x : Hy E}

public lemma ofReal {f : Hy (E → ℝ)} (hf : JAt s b A f x) :
    JAt s b A (fun y => Complex.ofReal (f y)) x :=
  hf.map Complex.ofRealCLM

public lemma re {f : Hy (E → ℂ)} (hf : JAt s b A f x) :
    JAt s b A (fun y => (f y).re) x :=
  hf.map Complex.reCLM

public lemma im {f : Hy (E → ℂ)} (hf : JAt s b A f x) :
    JAt s b A (fun y => (f y).im) x :=
  hf.map Complex.imCLM

end

public lemma start (p : Hy Prop) (h : ∀ [UIdx], p) : Ev p := .of_forall h

public lemma next (p q : Hy Prop) (hp : Ev p) (hq : Ev (p → q)) : Ev q :=
  hp.mp hq
meta section
open Lean Meta

structure Frame where
  type : Expr
  input : Expr
  budget : Expr
  fn : Expr
  center : Expr

partial def parse? (type : Expr) : MetaM (Option Frame) :=
  withReducible do
    let type := (← whnfCore type).consumeMData
    match_expr type with
    | AllJetAt input _ _ _ _ _ b _ f x =>
      return some ⟨type,input,b,f,x⟩
    | _ =>
      let unfold? := if type.isAppOf ``Seen then
          withDefault <| unfoldDefinition? type else unfoldDefinition? type
      let some t ← unfold? | return none
      withIncRecDepth <| parse? t

def parse (type : Expr) : MetaM Frame := do
  let some f ← parse? type | throwError "need AllJetAt, found {type}"
  return f

def norm (e : Expr) : MetaM Expr := do
  transform (← zetaReduce e (zetaDelta := false)) (post := fun e => do
    if e.isHeadBetaTarget then return .visit e.headBeta
    if let .proj ``Prod i p := e then
      return .visit (← mkAppM (if i == 0 then ``Prod.fst else ``Prod.snd) #[p])
    let hd := e.getAppFn
    if hd.isConstOf ``Prod.fst || hd.isConstOf ``Prod.snd then
      let args := e.getAppArgs
      if let some p := args[2]? then
        let p := p.consumeMData
        if p.isAppOfArity ``Prod.mk 4 then
          let fst := hd.isConstOf ``Prod.fst
          return .visit <| mkAppN (if fst then p.appFn!.appArg! else p.appArg!)
            (args.extract 3 args.size)
    return .done e)

structure Vars where
  i : Expr
  x : Expr

def Vars.wrap (v : Vars) (body : Expr) : MetaM Expr :=
  mkLambdaFVars #[v.i,v.x] body

/-- Build a product pattern with slots. -/
partial def mkPattern (type : Expr) : MetaM Expr := withIncRecDepth do
  match_expr ← withReducible <| whnf type with
  | Prod a b => mkAppM ``Prod.mk #[← mkPattern a, ← mkPattern b]
  | _ => mkFreshExprMVar type

structure Template extends Frame where
  proof : Expr
  head : Expr

def template (proof : Expr) : MetaM Template := do
  let f ← parse (← inferType proof)
  let head ← withLocalDeclD `i (mkConst ``UIdx) fun i =>
    withLocalDeclD `x f.input fun x => do
      let h := (← norm <| mkApp2 f.fn i x).getAppFn.consumeMData
      if h.isConst || (h.isFVar && h != x && h != i) then return h
      throwError "template must have rigid head {h}"
  return {f with proof, head}

structure Match where
  idx : Nat
  plot : Expr
  fn : Expr

def sameHead (a b : Expr) : Bool :=
  if a.isConst then b.isConstOf a.constName! else a == b

def fit? (v : Vars) (ts : Array Template) (e : Expr) : MetaM (Option Match) := do
  for t in ts, idx in [:ts.size] do
    unless sameHead t.head e.getAppFn.consumeMData do continue
    let slot ← mkPattern t.input
    let pat ← norm <| mkApp2 t.fn v.i slot
    unless ← withImplicit <| isDefEqGuarded pat e do continue
    let p ← instantiateMVars slot
    if p.hasMVar then continue
    return some ⟨idx, ← v.wrap p, ← v.wrap e⟩
  return none

partial def discover (v : Vars) (ts : Array Template) (e : Expr) :
    StateRefT (Std.HashSet Expr × Array Match) MetaM Unit := withIncRecDepth do
  let e := e.consumeMData
  unless e.hasAnyFVar (· == v.x.fvarId!) do return
  if (← get).1.contains e then return
  modify fun (s,m) => (s.insert e,m)
  if let some r ← fit? v ts e then
    modify fun (s,m) => (s,m.push r)
    return
  match e with
  | .app f x => discover v ts f; discover v ts x
  | .proj _ _ x => discover v ts x
  | _ => return

def matchesFor (g : Frame) (ts : Array Template) : MetaM (Array Match) :=
  withLocalDeclD `i (mkConst ``UIdx) fun i =>
    withLocalDeclD `x g.input fun x => do
      let body ← norm <| mkApp2 g.fn i x
      let (_,_,r) ← discover ⟨i,x⟩ ts body |>.run ({},#[])
      return r

def provePoint (e : Expr) : MetaM Expr := do
  forallTelescope e fun xs eq => do
    let some (_,a,b) := eq.eq? | throwError "expected equality, got {eq}"
    let proof ← go xs a b
    mkLambdaFVars xs proof
where
  go (locals : Array Expr) (a b : Expr) : MetaM Expr := do
    if ← withImplicit <| isDefEqGuarded a b then return ← mkEqRefl a
    let mut s : SimpTheorems := {}
    for n in #[``add_zero, ``zero_add, ``sub_zero, ``sub_self, ``mul_zero, ``zero_mul,
        ``smul_zero, ``zero_smul, ``map_zero,
        ``Prod.fst_zero, ``Prod.snd_zero, ``Prod.mk_zero_zero] do
      s ← s.addConst n
    for x in locals do s ← s.add (.fvar x.fvarId!) #[] x
    let ctx ← Simp.mkContext (simpTheorems := #[s]) (config := { maxSteps := 1000 })
    let (l,_) ← simp a ctx
    let (r,_) ← simp b ctx
    unless ← withImplicit <| isDefEqGuarded l.expr r.expr do
      throwError "template center mismatch: {l.expr} vs {r.expr}"
    mkEqTrans (← l.getProof) (← mkEqSymm (← r.getProof))

def withIndex (k : Expr → MetaM Expr) : MetaM Expr :=
  withLocalDecl `i .instImplicit (mkConst ``UIdx) fun i => do mkLambdaFVars #[i] (← k i)

def proveEv (q : Expr) (eqs : List Expr) : MetaM Expr := do
  match eqs with
  | [] =>
    let h ← withIndex fun i => do provePoint (← norm <| mkApp q i)
    return mkApp2 (mkConst ``start) q h
  | h :: hs =>
    let_expr Ev p ← (← inferType h) | throwError "expected Ev hint"
    let hq ← proveEv (← withIndex fun i => mkArrow (mkApp p i) (mkApp q i)) hs
    return mkApp4 (mkConst ``next) p q h hq

def Frame.target (g : Frame) (fn : Expr) : Expr := g.type.setArg 8 fn

def annotate (proof type : Expr) : MetaM Expr := do
  let lvl ← getLevel type
  return mkApp2 (mkConst ``id [lvl]) type proof

def hint (p : Expr) : MetaM Expr := do
  let some g ← parse? (← inferType p) | return p
  annotate p (g.target (← norm g.fn))

structure Context where
  templates : Array Template
  hints : Array Expr
  eqs : List Expr

partial def prove (ctx : Context) (g : Frame) : MetaM Expr := withIncRecDepth do
  checkSystem "plotjet"
  let mut hints := ctx.hints
  unless ctx.templates.isEmpty do
    for m in ← matchesFor g ctx.templates do
      let some t := ctx.templates[m.idx]? | throwError "invalid template"
      unless ← withImplicit <| isDefEqGuarded t.budget g.budget do
        throwError "template budget must match goal budget"
      let q ← withIndex fun i => mkEq (mkApp2 m.plot i (mkApp g.center i)) (mkApp t.center i)
      let he ← proveEv q ctx.eqs.reverse
      let one ← withIndex fun _ => mkNumeral (mkConst ``Real) 1
      let type ← mkAppM ``AllJetAt #[g.budget,one,m.plot,g.center]
      let hp ← prove {ctx with templates := ctx.templates.eraseIdx! m.idx} (← parse type)
      let h ← mkAppM ``apply_plot #[t.proof,hp,he]
      let g ← parse (← inferType h)
      hints := hints.push (← annotate h (g.target m.fn))
  let ops := PJ.ops ++ #[
    (``Complex.ofReal, 1, 1, ``ofReal),
    (``Complex.re, 1, 1, ``re), (``Complex.im, 1, 1, ``im)]
  JGrow.prove (g.target (← norm g.fn)) hints ops Grow.vecHook

open Elab Tactic

scoped syntax (name := plotjet) &"plotjet" "[" term,* "]"
    (&"via" "[" term,* "]")? (&"matching" "[" term,* "]")? : tactic

elab_rules : tactic
| `(tactic| plotjet [$hs,*] $[via [$ts,*]]? $[matching [$es,*]]?) => do
  closeMainGoalUsing `plotjet fun target _ => do
    let hints ← hs.getElems.mapM (elabTerm · none)
    let ts ← (ts.map (·.getElems) |>.getD #[]).mapM (elabTerm · none)
    let es ← (es.map (·.getElems) |>.getD #[]).mapM (elabTerm · none)
    let hints ← hints.mapM instantiateMVars
    let ts ← ts.mapM instantiateMVars
    let es ← es.mapM instantiateMVars
    let target ← instantiateMVars target
    liftMetaM do
      prove { templates := ← ts.mapM template, hints := ← hints.mapM hint, eqs := es.toList }
        (← parse target)

end

example {f : Hy (ℝ → ℝ → V 4)} {b : Budget} {A x y : Hy ℝ}
    (hf : AllJetAt b A (fun p : ℝ × ℝ => f p.1 p.2) (x,y))
    (hx : x ≲[b] 1) (hy : y ≲[b] 1) :
    AllJetAt b (A^2) (fun t => f t y ⬝ᵥ f t y) x := by
  plotjet [hx,hy] via [hf]

example {f : Hy (ℝ × ℝ → V 4)} {b : Budget} {A x y z : Hy ℝ}
    (hf : AllJetAt b A f (x,y)) (e : Ev (y = z)) (g : Ev (x = 0))
    (hz : z ≲[b] 1) :
    AllJetAt b A (fun p => (f p) 0) (0,z) := by
  plotjet [hz] via [hf] matching [e,g]

end PlotJet
end

/-!
# Oscillatory integral estimate

For angular stationary phase and related arguments (Mk2.1).
We only need bounds, not expansions. Here is the version we use for a
parameter-dependent integral of exp(iφ) times amplitude. `x` is the parameter;
`y` the variable of integration.

Fix a length h > 0. Assume compact support for amplitude and, pointwise in y:

* There is a length t ≳ h with phase jet size (t/h)², joint in y,x,
  measuring y on scale t.
* t/h ≲ 1 + h|∂y φ|.
* Amplitude has joint jet size ≤ |V(y)| (t/h)^k, fixed standard k.

Then integral has jet size ≤ ∫ |V|, in external estimates through all standard
jets. Also if the amplitude jets vanish we can waive phase conditions (keeping
regularity; here there must still be a jet bound of some size).

Indeed a parameter derivative can cost two factors t/h, but we can
recover arbitrarily many by integrating by parts.
-/

noncomputable section

namespace Damping
open scoped Ultra.JGrow
open Filter Topology MeasureTheory Ultra
open scoped ContDiff FastInstances FastInstances.Normed

variable {Y X F : Type}
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

public abbrev Scaled (b : Budget) (A t : Hy ℝ) (f : Hy (Y × X → F))
    (y : Hy Y) (x : Hy X) :=
  AllJetAt b A (fun p : Y × X => f (y + t • p.1, p.2)) (0,x)

/-- Hypothesis at a point. Normally the local budget c is b itself, the local
weight S just the target V. Allowing them to change simplifies dealing with
zero jets: we can then punt all phase costs to a large budget, with S = 0. -/
public def Point (b : Budget) (V h : Hy ℝ) (k : ℕ) (φ : Hy (Y × X → ℝ))
    (a : Hy (Y × X → F)) (y : Hy Y) (x : Hy X) : Prop :=
  ∃ (c : Budget) (t S : Hy ℝ), (∀ U : Hy ℝ, U ≲[c] S → U ≲[b] V) ∧
    1 ≲[c] t/h ∧
    t/h ≲[c] 1 + h * ‖fderiv ℝ (fun u => φ (u,x)) y‖ ∧
    Scaled c ((t/h)^2) t φ y x ∧
    Scaled c (S * (t/h)^k) t a y x

variable {b : Budget} {A t h V : Hy ℝ} {k : ℕ} {φ : Hy (Y × X → ℝ)}
    {a : Hy (Y × X → F)} {y : Hy Y} {x : Hy X}

public lemma point
    (hl : 1 ≲[b] t/h)
    (hg : t/h ≲[b] 1 + h * ‖fderiv ℝ (fun u => φ (u,x)) y‖)
    (hp : Scaled b ((t/h)^2) t φ y x)
    (ha : Scaled b (V * (t/h)^k) t a y x) :
    Point b V h k φ a y x :=
  ⟨b, t, V, fun _ => id, hl, hg, hp, ha⟩

public lemma scaled (ha : AllJetAt b A a (y,x))
    (hx : ‖x‖ ≲[b] 1) (hy : ‖y‖ ≲[b] 1) (ht : t ≲[b] 1) :
    Scaled b A t a y x := by
  refine AllJetAt.comp_left ?_ (ha.congr_point (.of_forall (by simp)))
  have h : ‖((0 : Y),x)‖ ≲[b] 1 := by vgrow [hx]
  jgrow [h,hy,ht]

lemma enlarge (b : Budget) (g : Hy ℝ) : ∃ c : Budget, b ≤ c ∧ g ≲[c] 1 := by
  let c := Budget.poly 0 |g|
  have e : g ≲[c] 1 :=
    c.bound_one.mpr ⟨1, .const _, .of_forall (by
      intro; simp only [Real.rpow_one]; exact le_max_right _ _)⟩
  rcases total_of (· ≤ ·) b c with f|f
  · exact ⟨c,f,e⟩
  · exact ⟨b,le_rfl,e.mono f⟩

public lemma point_zero (hh : Ev (0 < h)) (hx : ‖x‖ ≲[b] 1) (hy : ‖y‖ ≲[b] 1)
    (hp : AllJetAt b A φ (y,x)) (ha : AllJetAt b 0 a (y,x)) :
    Point b V h k φ a y x := by
  obtain ⟨c,f,e⟩ := enlarge b (|A| + h + h⁻¹)
  refine ⟨c, 1, 0, ?_, by ugrow [hh,e], by ugrow [hh,e],
    scaled ((hp.mono_budget f).mono ?_) (hx.mono f) (hy.mono f) (.refl _),
    scaled (by simpa only [zero_mul] using ha.mono_budget f) (hx.mono f) (hy.mono f) (.refl _)⟩
  · intro U g
    ugrow [g]
  · ugrow [hh,e]

lemma scaled_one (ha : Scaled b A t a y x) (ht : Ev (t ≠ 0)) :
    Ev (ContDiffAt ℝ 1 a (y,x)) := by
  filter_upwards [(ha 1).cd, ht] with _ ha ht
  let f (p : Y × X) := (t⁻¹ • (p.1 - y), p.2)
  have hf : ContDiffAt ℝ 1 f (y,x) :=
    (contDiffAt_const.smul (contDiffAt_fst.sub contDiffAt_const)).prodMk contDiffAt_snd
  rw [← show f (y,x) = (0,x) from by simp [f], Nat.cast_one] at ha
  exact (ha.comp _ hf).congr_of_eventuallyEq (.of_forall (by
    simp [Function.comp_apply, f, smul_smul, ht]))

def dx (a : Y × X → F) (p : Y × X) :=
  fderiv ℝ (fun u => a (p.1,u)) p.2

lemma scaled_dx (ha : Scaled b A t a y x) :
    Scaled b A t (dx a) y x := by
  refine (ha.fderiv.map ((ContinuousLinearMap.inr ℝ Y X).precomp F)).congr ?_
  filter_upwards [(ha 1).cd] with _ ha
  filter_upwards [ha.eventually (by simp)] with p hp
  have hf : HasFDerivAt (fun u => (p.1,u)) (ContinuousLinearMap.inr ℝ Y X) p.2 :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have he := ((hp.differentiableAt (by simp)).hasFDerivAt.comp p.2 hf).fderiv
  exact he

def dv (h : ℝ) (v : Y) (a : Y × X → F) (p : Y × X) :=
  fderiv ℝ (fun u => a (u,p.2)) p.1 (h • v)

lemma scaled_dv (ha : Scaled b A t a y x) (ht : Ev (t ≠ 0)) (h : Hy ℝ) (v : Y) :
    Scaled b ((h/t) * A) t (dv h v a) y x := by
  refine ((ha.fderiv.map (ContinuousLinearMap.apply ℝ F (v,0))).const_smul
    (c := h/t) (.refl _)).congr ?_
  filter_upwards [(ha 1).cd,ht] with _ ha ht
  filter_upwards [ha.eventually (by simp)] with p hp
  let f (u : Y) := (t⁻¹ • (u - y), p.2)
  have hf : HasFDerivAt f ((t⁻¹ • ContinuousLinearMap.id ℝ Y).prod 0) (y+t • p.1) :=
    (((hasFDerivAt_id _).sub_const y).const_smul t⁻¹).prodMk (hasFDerivAt_const _ _)
  have hd := (hp.differentiableAt (by simp)).hasFDerivAt
  conv_rhs at hd => rw [← show f (y+t • p.1) = p from by simp [f, ht]]
  have he := hd.comp _ hf
  simp [Function.comp_def, f, ht] at he
  dsimp [dv]
  rw [he.fderiv]
  simp [div_eq_mul_inv, mul_smul]
  rw [← show t⁻¹ • (v,(0 : X)) = (t⁻¹ • v, 0) from Prod.ext rfl (smul_zero _),
    map_smul]

/-! ## Integration by parts -/

section
variable {ι : Type} [Fintype ι] [FiniteDimensional ℝ Y]

def d (v : Module.Basis ι ℝ Y) (h : ℝ) (φ : Y × X → ℝ) (p : Y × X) :=
  1 + ∑ i, dv h (v i) φ p * dv h (v i) φ p

def w (v : Module.Basis ι ℝ Y) (h : ℝ) (φ : Y × X → ℝ) (i : ι) (p : Y × X) :=
  dv h (v i) φ p * (d v h φ p)⁻¹

def low (v : Module.Basis ι ℝ Y) (h : ℝ) (φ : Y × X → ℝ) (a : Y × X → F) (p : Y × X) :=
  (d v h φ p)⁻¹ • a p

def high (v : Module.Basis ι ℝ Y) (h : ℝ) (φ : Y × X → ℝ) (a : Y × X → F) (p : Y × X) :=
  ∑ i, dv h (v i) (fun q => w v h φ i q • a q) p

omit [FiniteDimensional ℝ Y] [NormedAddCommGroup X] [NormedSpace ℝ X] in
lemma pos (v : Module.Basis ι ℝ Y) (h : ℝ) (φ : Y × X → ℝ) (p : Y × X) :
    0 < d v h φ p :=
  add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

-- As in NSP.Q_le in Nonstationary

open ContinuousLinearMap in
lemma basis_le (v : Module.Basis ι ℝ Y) :
    ∃ C : ℝ, ∀ L : Y →L[ℝ] ℝ, ‖L‖^2 ≤ C * ∑ i, L (v i) * L (v i) := by
  let w (i : ι) := (v.coord i).toContinuousLinearMap
  refine ⟨∑ i, ‖w i‖^2, fun L => ?_⟩
  have e : ∑ i, (w i).smulRight (L (v i)) = L := by
    ext y
    simp only [sum_apply, smulRight_apply]
    change ∑ i, v.repr y i • L (v i) = _
    simp only [← map_smul, ← map_sum, v.sum_repr]
  have h := norm_sum_le Finset.univ (fun i => (w i).smulRight (L (v i)))
  rw [e] at h
  simp only [norm_smulRight_apply] at h
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  simpa only [Real.norm_eq_abs, sq_abs, ← sq] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖w i‖) (fun i => ‖L (v i)‖)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
lemma lower (v : Module.Basis ι ℝ Y) :
    (1 + h * ‖fderiv ℝ (fun u => φ (u,x)) y‖)^2 ≲[b] d v h φ (y,x) := by
  obtain ⟨C,hC⟩ := basis_le v
  let S : Hy ℝ := ∑ i, dv h (v i) φ (y,x) * dv h (v i) φ (y,x)
  have e : Ev ((|h| * ‖fderiv ℝ (fun u => φ (u,x)) y‖)^2 ≤ C * S) := by
    exact .of_forall (by
      intro
      simpa only [norm_smul, Real.norm_eq_abs, smul_apply,
        S, dv, map_smul] using hC (h • fderiv ℝ (fun u => φ (u,x)) y))
  have g : Ev (0 ≤ S) := .of_forall (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  change _ ≲[b] 1 + S
  ugrow [e,g]

lemma reduce (v : Module.Basis ι ℝ Y) (hyp : Point b V h (k+1) φ a y x) :
    Point b V h k φ (low v h φ a) y x ∧
    Point b V h k φ (high v h φ a) y x ∧
    Ev (∀ i, ContDiffAt ℝ 1 (w v h φ i) (y,x)) := by
  obtain ⟨c,t,S,price,hl,hg,hp,ha⟩ := hyp
  have ht : Ev (t ≠ 0) := by ugrow [hl]
  have gv i : Scaled c (t/h) t (dv h (v i) φ) y x :=
    (scaled_dv hp ht h _).mono (by ugrow [hl])
  have jd : Scaled c ((t/h)^2) t (d v h φ) y x := by
    refine AllJetAt.add (.const (by ugrow [hl])) ?_
    exact AllJetAt.sum (f := fun i (p : Y × X) =>
      dv h (v i) φ (y+t • p.1,p.2) * dv h (v i) φ (y+t • p.1,p.2)) fun i _ =>
      ((gv i).mul (gv i)).mono (by ugrow [])
  have jd' : Scaled c (((t/h)^2)⁻¹) t (fun p => (d v h φ p)⁻¹) y x := by
    intro m
    refine (jd m).inv_real ?_ (.of_forall (pos ..).ne') (.const _)
    simp only [smul_zero, add_zero]
    exact Budget.Bound.trans (by ugrow [hg]) (lower v)
  have jw i : Scaled c ((t/h)⁻¹) t (w v h φ i) y x :=
    ((gv i).mul jd').mono (by ugrow [hl])
  refine ⟨⟨c,t,S,price,hl,hg,hp,(jd'.smul ha).mono ?_⟩, ⟨c,t,S,price,hl,hg,hp,?_⟩, ?_⟩
  · simp only [pow_succ]
    ugrow [hl]
  · refine AllJetAt.sum (f := fun i (p : Y × X) => dv h (v i) (fun q => w v h φ i q • a q)
      (y+t • p.1,p.2)) fun i _ => ?_
    exact (scaled_dv ((jw i).smul ha) ht h (v i)).mono (by
      simp only [pow_succ]; ugrow [hl])
  · exact Filter.eventually_all.mpr fun i => scaled_one (jw i) ht

end

lemma Point.smooth (hyp : Point b V h k φ a y x) :
    Ev (ContDiffAt ℝ 1 φ (y,x) ∧ ContDiffAt ℝ 1 a (y,x)) := by
  obtain ⟨_,t,_,_,hl,_,hp,ha⟩ := hyp
  have ht : Ev (t ≠ 0) := by ugrow [hl]
  exact (scaled_one hp ht).and (scaled_one ha ht)

def Regular (K : Set Y) (φ : Y × X → ℝ) (a : Y × X → F) (x : X) :=
  ∀ y ∈ K, ContDiffAt ℝ 1 φ (y,x) ∧ ContDiffAt ℝ 1 a (y,x)

structure Good (b : Budget) (K : Hy (Set Y)) (W : Hy (Y → ℝ)) (h : Hy ℝ) (k : ℕ)
    (φ : Hy (Y × X → ℝ)) (a : Hy (Y × X → F)) (x : Hy X) : Prop where
  pt (y : Hy Y) : Ev (y ∈ K) → Point b (W y) h k φ a y x
  supp : Ev (∀ᶠ u in 𝓝 x, ∀ y ∉ K, a (y,u) = 0)

variable {K : Hy (Set Y)} {W : Hy (Y → ℝ)}

lemma Good.regular (g : Good b K W h k φ a x) : Ev (Regular K φ a x) :=
  ev_forall.mpr fun y => ev_imp.mpr fun hy => (g.pt y hy).smooth

variable [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]

def term (φ : Y × X → ℝ) (a : Y × X → F) (p : Y × X) :=
  Complex.exp (Complex.I * (φ p)) • a p

section
variable [MeasurableSpace Y] [BorelSpace Y] (μ : Measure Y) [μ.IsAddHaarMeasure]

def osc (φ : Y × X → ℝ) (a : Y × X → F) (x : X) :=
  ∫ y, term φ a (y,x) ∂μ

section

variable {φ : Y × X → ℝ} {a : Y × X → F} {K : Set Y} {x : X}

omit [MeasurableSpace Y] [BorelSpace Y] in
lemma Regular.term_cd (h : Regular K φ a x) {y : Y} (hy : y ∈ K) :
    ContDiffAt ℝ 1 (term φ a) (y,x) :=
  ((contDiffAt_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffAt _ (h y hy).1)).cexp).smul
    (h y hy).2

lemma integ (h : Regular K φ a x) (hK : IsCompact K) (z : ∀ y ∉ K, a (y,x) = 0) :
    Integrable (fun y => term φ a (y,x)) μ :=
  NSP.integ hK (fun y hy => (h.term_cd hy).continuousAt.comp (f := fun y => (y,x))
    (continuousAt_id.prodMk continuousAt_const))
    (fun y hy => by rw [term, z y hy, smul_zero])

lemma ibp [FiniteDimensional ℝ Y] {ι : Type} [Fintype ι]
    {v : Module.Basis ι ℝ Y} {h : ℝ}
    (hK : IsCompact K) (z : ∀ y ∉ K, a (y,x) = 0)
    (ha : Regular K φ a x) (hl : Regular K φ (low v h φ a) x)
    (hw : ∀ y ∈ K, ∀ i, ContDiffAt ℝ 1 (w v h φ i) (y,x)) :
    ‖osc μ φ a x - osc μ φ (low v h φ a) x‖ = ‖osc μ φ (high v h φ a) x‖ := by
  have e := NSP.ibp (μ := μ) (v := fun i => h • v i) (w := fun i y => w v h φ i (y,x))
    (φ := fun y => φ (y,x)) (a := fun y => a (y,x)) (n := 1) hK
    (fun y hy => (ha y hy).1.comp y (contDiffAt_id.prodMk contDiffAt_const))
    (fun y hy i => (hw y hy i).comp y (contDiffAt_id.prodMk contDiffAt_const))
    (fun y hy => (ha y hy).2.comp y (contDiffAt_id.prodMk contDiffAt_const)) z
  simp only [NSP.osc, NSP.expn, Complex.ofReal_one, mul_one] at e
  change osc μ φ (high v h φ a) x = _ at e
  rw [e, norm_neg, norm_smul, Complex.norm_I, one_mul]
  refine congrArg norm ?_
  rw [osc, osc, ← integral_sub (integ μ ha hK z)
    (integ μ hl hK (fun y hy => by rw [low, z y hy, smul_zero]))]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [term, ← smul_sub]
  have p := (pos v h φ (y,x)).ne'
  have t : 1 - (d v h φ (y,x))⁻¹ = ∑ i, dv h (v i) φ (y,x) * w v h φ i (y,x) := by
    simp only [w, ← mul_assoc, ← Finset.sum_mul]
    rw [sub_eq_iff_eq_add, ← add_one_mul, add_comm _ 1]
    exact (mul_inv_cancel₀ p).symm
  congr 1
  have e' := congrArg (fun c : ℝ => c • a (y,x)) t
  simpa only [dv, low, sub_smul, one_smul] using e'

end

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ F]
  [BorelSpace Y] [μ.IsAddHaarMeasure] [NormedAddCommGroup Y] in
lemma set_osc {φ : Y × X → ℝ} {a : Y × X → F} {K : Set Y} {x : X}
    (hz : ∀ y ∉ K, a (y,x) = 0) :
    osc μ φ a x = ∫ y in K, term φ a (y,x) ∂μ :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun y hy => by rw [term,hz y hy,smul_zero])).symm

lemma bound [FiniteDimensional ℝ Y] (hK : Ev (IsCompact K))
    (hw : Ev (IntegrableOn W K μ)) (g : Good b K W h k φ a x) :
    ‖osc μ φ a x‖ ≲[b] (∫ y in K, |W y| ∂μ) := by
  induction k generalizing a with
  | zero =>
    have e (y : Hy Y) (hy : Ev (y ∈ K)) : ‖a (y,x)‖ ≲[b] W y := by
      obtain ⟨_,_,_,p,_,_,_,ha⟩ := g.pt y hy
      apply p
      simpa only [pow_zero,mul_one,smul_zero,add_zero] using ha.val
    obtain ⟨C,hc,hp,f⟩ := b.uniform (· ∈ K) (fun y => ‖a (y,x)‖) W e
    refine b.of_at hc ?_
    filter_upwards [hK,hp,f,hw,g.supp] with _ hK hp f hw z
    rw [set_osc μ z.self_of_nhds, abs_of_nonneg (norm_nonneg _)]
    apply le_trans _ (mul_le_mul_of_nonneg_left (le_abs_self _) hp.le)
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (hw.abs.const_mul _) ?_
    filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
    rw [term,norm_smul,mul_comm Complex.I,Complex.norm_exp_ofReal_mul_I,one_mul]
    exact (le_abs_self _).trans (f y hy)
  | succ k ih =>
    let v := Module.finBasis ℝ Y
    have gl : Good b K W h k φ (low v h φ a) x := by
      refine ⟨fun y hy => (reduce v (g.pt y hy)).1, ?_⟩
      exact g.supp.mono fun e => e.mono fun _ z y hy => by rw [low,z y hy,smul_zero]
    have gh : Good b K W h k φ (high v h φ a) x := by
      refine ⟨fun y hy => (reduce v (g.pt y hy)).2.1, ?_⟩
      filter_upwards [hK,g.supp] with _ hK e
      exact e.mono fun x z => NSP.div_zero hK.isClosed (a := fun y => a (y,x)) z
        (fun i => h • v i) (fun i y => w v h φ i (y,x))
    have cw : Ev (∀ y ∈ K, ∀ i, ContDiffAt ℝ 1 (w v h φ i) (y,x)) :=
      ev_forall.mpr fun y => ev_imp.mpr fun hy => (reduce v (g.pt y hy)).2.2
    have e : Ev (‖osc μ φ a x - osc μ φ (low v h φ a) x‖ =
        ‖osc μ φ (high v h φ a) x‖) := by
      filter_upwards [hK,g.supp,g.regular,gl.regular,cw] with _ hK z ha hl cw
      exact ibp μ hK z.self_of_nhds ha hl cw
    have tri : Ev (‖osc μ φ a x‖ ≤
        ‖osc μ φ (high v h φ a) x‖ + ‖osc μ φ (low v h φ a) x‖) := by
      filter_upwards [e] with _ e
      rw [← e]
      exact norm_le_norm_sub_add _ _
    ugrow [tri,ih gl,ih gh]

end

/-! ## Parameter derivatives -/

def step (φ : Y × X → ℝ) (a : Y × X → F) (p : Y × X) :=
  dx a p + (dx φ p).smulRight (Complex.I • a p)

lemma Good.diff (g : Good b K W h k φ a x) : Good b K W h (k+2) φ (step φ a) x := by
  constructor
  · intro y hy
    obtain ⟨c,t,S,price,hl,hg,hp,ha⟩ := g.pt y hy
    refine ⟨c,t,S,price,hl,hg,hp,?_⟩
    have hi := ha.map (ContinuousLinearMap.lsmul ℝ ℂ Complex.I)
    exact ((scaled_dx ha).mono (by simp only [pow_add]; ugrow [hl])).add
      (((scaled_dx hp).bilinear (ContinuousLinearMap.smulRightL ℝ X F) hi).mono (by
        simp only [pow_add]; ugrow []))
  · filter_upwards [g.supp] with _ z
    filter_upwards [z.eventually_nhds] with u zu y hy
    have e : (fun v => a (y,v)) =ᶠ[𝓝 u] fun _ => 0 := zu.mono fun _ f => f y hy
    rw [step,dx,e.fderiv_eq,zu.self_of_nhds _ hy]
    simp

lemma Regular.diff {K : Set Y} {φ : Y × X → ℝ} {a : Y × X → F} {x : X}
    (r : Regular K φ a x) {y : Y} (hy : y ∈ K) :
    fderiv ℝ (fun u => term φ a (y,u)) x = term φ (step φ a) (y,x) := by
  have hp := ((r y hy).1.comp x (contDiffAt_const.prodMk contDiffAt_id))
  have ha := ((r y hy).2.comp x (contDiffAt_const.prodMk contDiffAt_id))
  refine Eq.trans ((((Complex.ofRealCLM.hasFDerivAt.comp x
    (hp.differentiableAt one_ne_zero).hasFDerivAt).const_mul Complex.I).cexp.smul
      (ha.differentiableAt one_ne_zero).hasFDerivAt).fderiv) ?_
  ext
  simp only [term,step,dx,Function.comp_apply, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply]
  have cast (r : ℝ) (z : F) : Complex.ofRealCLM r • z = r • z :=
    IsScalarTower.algebraMap_smul ℂ r z
  rw [smul_add, smul_eq_mul, mul_smul, smul_eq_mul, mul_smul,
    smul_comm Complex.I (Complex.ofRealCLM _), cast]
  rfl

variable [MeasurableSpace Y] [BorelSpace Y] (μ : Measure Y) [μ.IsAddHaarMeasure]

lemma derivative (g : Good b K W h k φ a x) (hK : Ev (IsCompact K)) :
    Ev (∀ᶠ u in 𝓝 x, HasFDerivAt (osc μ φ a) (osc μ φ (step φ a) u) u) := by
  filter_upwards [g.regular,hK,g.supp,g.diff.supp] with _ r hK z z'
  have hr : ∀ᶠ u in 𝓝 x, Regular K φ a u := by
    refine hK.eventually_forall_of_forall_eventually fun y hy => ?_
    have e := ((r y hy).1.eventually (by simp)).and ((r y hy).2.eventually (by simp))
    exact ((continuous_snd.prodMk continuous_fst).continuousAt (x := (x,y))).eventually e
  filter_upwards [hr,z.eventually_nhds,z'] with u hu hz hz'
  rw [set_osc μ hz', ← setIntegral_congr_fun hK.measurableSet (fun _ h => hu.diff h)]
  exact (hasFDerivAt_setIntegral_compact (f := fun u y => term φ a (y,u)) (x := u) hK
    (fun y hy => (hu.term_cd hy).comp (u,y) (contDiffAt_snd.prodMk contDiffAt_fst)))
    |>.congr_of_eventuallyEq (hz.mono fun _ => set_osc μ)

variable [FiniteDimensional ℝ Y]

lemma jets (g : Good b K W h k φ a x) (hK : Ev (IsCompact K))
    (hw : Ev (IntegrableOn W K μ)) :
    AllJetAt b (∫ y in K, |W y| ∂μ) (osc μ φ a) x := by
  intro n
  induction n generalizing k F with
  | zero =>
    refine JetAt.of_order_zero ?_ (bound μ hK hw g)
    filter_upwards [derivative μ g hK] with _ e
    obtain ⟨s,hs,hs'⟩ := e.exists_mem
    exact contDiffAt_zero.mpr ⟨s,hs,fun u hu => (hs' u hu).continuousAt.continuousWithinAt⟩
  | succ n ih =>
    exact JetAt.of_hasFDerivAt (ih g.diff) (bound μ hK hw g) (derivative μ g hK)

public lemma damping (k : ℕ) (h : Hy ℝ) (hK : Ev (IsCompact K))
    (hw : Ev (IntegrableOn W K μ)) (z : Ev (∀ᶠ u in 𝓝 x, ∀ y ∉ K, a (y,u) = 0))
    (p : ∀ y : Hy Y, Ev (y ∈ K) → Point b (W y) h k φ a y x) :
    AllJetAt b (∫ y in K, |W y| ∂μ)
      (fun u => ∫ y, Complex.exp (Complex.I * (φ (y,u) : ℂ)) • a (y,u) ∂μ) x :=
  jets μ ⟨p,z⟩ hK hw

public lemma damping_const (k : ℕ) (h : Hy ℝ) (hK : Ev (IsCompact K))
    (hm : μ.real K ≲[b] 1) (z : Ev (∀ᶠ u in 𝓝 x, ∀ y ∉ K, a (y,u) = 0))
    (p : ∀ y : Hy Y, Ev (y ∈ K) → Point b V h k φ a y x) :
    AllJetAt b V
      (fun u => ∫ y, Complex.exp (Complex.I * (φ (y,u) : ℂ)) • a (y,u) ∂μ) x := by
  refine (damping μ k h (W := fun _ => V) hK ?_ z p).mono ?_
  · exact hK.mono fun h => continuousOn_const.integrableOn_compact h
  · simp only [setIntegral_const, smul_eq_mul]
    ugrow [hm]

end Damping

end

/-! # Angular integration -/

noncomputable section

open Filter Topology MeasureTheory Ultra
open scoped ContDiff FastInstances FastInstances.Normed

public section
open scoped PlotJet

structure Window (P : Type) where
  band : Set P
  wt : P → ℝ

variable {P X E : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

@[expose] def Valid (w : Window P) :=
  IsCompact w.band ∧ ∀ p ∉ w.band, w.wt p = 0

variable [MeasureSpace P]
@[expose] def synth (w : Window P) (f : P → E) :=
  ∫ p, w.wt p • f p

structure Window.Ok (b : Budget) (w : Hy (Window P)) : Prop where
  valid : Ev (Valid w)
  mass : volume.real w.band ≲[b] 1
  bounded {p : Hy P} (hp : Ev (p ∈ w.band)) : ‖p‖ ≲[b] 1
  jet {p : Hy P} (hp : Ev (p ∈ w.band)) : AllJetAt b 1 w.wt p

structure Radial (b : Budget) (m : Hy (Window ℝ)) : Prop extends Window.Ok b m where
  freq {l : Hy ℝ} (hl : Ev (l ∈ m.band)) : l ≐[b] 1 ∧ Ev (0 < l)

local notation "Y" => V 3
local notation "Z" => V 4
abbrev Mode := ℝ × V 3

@[expose] def angular : Window Y := ⟨ringSet,buttonWeight⟩
@[expose] def both (m : Window ℝ) : Window Mode :=
  ⟨m.band ×ˢ ringSet, fun j => m.wt j.1 * buttonWeight j.2⟩

variable {b : Budget} {w : Hy (Window P)} {m : Hy (Window ℝ)}

lemma angular_valid : Valid angular :=
  ⟨compact_ring, button_ring⟩

lemma mem_ring {n : Hy Y} (hn : Ev (n ∈ ringSet)) : rad n ≐ 1 := by
  change Ev (1/2 ≤ rad n ∧ rad n ≤ 2) at hn
  ugrow [hn]

lemma angular_ok (b : Budget) : Window.Ok b angular where
  valid := .of_forall angular_valid
  mass := .const _
  bounded hn := b.of_bound (ann_bounds (mem_ring hn)).2
  jet hn := AllJetAt.of_compact compact_ring (fun _ _ => button_cd.contDiffAt) hn

lemma valid_both {m : Window ℝ} (h : Valid m) : Valid (both m) := by
  refine ⟨h.1.prod compact_ring, fun j hj => ?_⟩
  by_cases h' : j.1 ∈ m.band
  · exact mul_eq_zero_of_right _ (button_ring j.2 (fun g => hj ⟨h',g⟩))
  · exact mul_eq_zero_of_left (h.2 _ h') _

lemma mem_both {j : Hy Mode} :
    Ev (j ∈ (both m).band) ↔ Ev (j.1 ∈ m.band) ∧ Ev (j.2 ∈ ringSet) :=
  ev_and

lemma both_ok (hm : Radial b m) : Window.Ok b (both m) := by
  have hb (j : Hy Mode) (hj : Ev (j ∈ (both m).band)) : ‖j‖ ≲[b] 1 := by
    obtain ⟨h,g⟩ := mem_both.mp hj
    simpa only [Prod.norm_def] using (hm.bounded h).max ((angular_ok b).bounded g)
  refine ⟨hm.valid.mono fun h => valid_both h, ?_, hb _, ?_⟩
  · change (volume.prod volume).real (m.band ×ˢ ringSet) ≲[b] 1
    simp only [Measure.real, Measure.prod_prod, ENNReal.toReal_mul]
    change volume.real m.band * volume.real ringSet ≲[b] 1
    ugrow [hm.mass]
  · intro j hj
    have p := AllJetAt.id (hb j hj)
    obtain ⟨h,g⟩ := mem_both.mp hj
    exact ((p.fst.comp_left (hm.jet h)).mul
      (p.snd.comp_left ((angular_ok b).jet g))).mono (by ugrow [])

variable [NormedSpace ℂ E]

@[expose] def spiral (θ : ℝ) (a : E) := Complex.exp (Complex.I * (θ : ℂ)) • a

@[expose] def train (m : Window ℝ) (r : ℝ) (s : X → ℝ) (a : ℝ × X → E) (x : X) :=
  synth m fun l => spiral (l/r * s x) (a (l,x))

@[expose] def chirp (r : ℝ) (u : Y × X → ℝ) (p : Mode × X) :=
  p.1.1/r * u (p.1.2,p.2)

@[expose] def glow (m : Window ℝ) (r : ℝ)
    (u : Y × X → ℝ) (a : Mode × X → E) (x : X) :=
  synth (both m) fun j => spiral (chirp r u (j,x)) (a (j,x))

variable [IsScalarTower ℝ ℂ E]
variable {x : Hy X} {r A : Hy ℝ}

omit [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] in
lemma spin (w : Window P) (φ : P × X → ℝ) (a : P × X → E) (x : X) :
    synth w (fun p => spiral (φ (p,x)) (a (p,x))) =
    ∫ p, spiral (φ (p,x)) (w.wt p • a (p,x)) :=
  integral_congr_ae (.of_forall fun _ => smul_comm _ _ _)

private lemma suppress [FiniteDimensional ℝ P] [BorelSpace P]
    [(volume : Measure P).IsAddHaarMeasure]
    {φ : Hy (P × X → ℝ)} {a : Hy (P × X → E)} {L : Hy ℝ}
    (hw : Window.Ok b w) (hx : ‖x‖ ≲[b] 1)
    (hp : Ev (0 < L)) (hl : 1 ≲[b] L)
    (h : ∀ p : Hy P, Ev (p ∈ w.band) →
      AllJetAt b L φ (p,x) ∧ AllJetAt b A a (p,x) ∧
      ((1 + ‖fderiv ℝ (fun q => φ (q,x)) p‖) ≺[b] L →
        AllJetAt b 0 a (p,x))) (j : ℕ) :
    AllJetAt b (A * L⁻¹^j) (fun y => synth w fun p => spiral (φ (p,y)) (a (p,y))) x := by
  refine AllJetAt.congr ?_ (.of_forall (Eventually.of_forall (spin w φ a)))
  have hs : Ev (0 < (√L)⁻¹) := hp.mono fun h => by positivity
  refine Damping.damping_const volume (2*j) (√L)⁻¹ (φ := φ)
    (a := fun p => w.wt p.1 • a p)
    (hw.valid.mono fun g => g.1) hw.mass ?_ ?_
  · filter_upwards [hw.valid] with _ g
    exact .of_forall fun _ p hn => by rw [g.2 p hn, zero_smul]
  intro p he
  have pb := hw.bounded he
  obtain ⟨hf,ha,hz⟩ := h p he
  by_cases hd : L ≲[b] 1 + ‖fderiv ℝ (fun q => φ (q,x)) p‖
  · refine Damping.point (t := 1) (by ugrow [hp,hl]) (by ugrow [hp,hl,hd])
      (Damping.scaled (hf.mono (by ugrow [hp])) hx pb (.refl _))
      (Damping.scaled ?_ hx pb (.refl _))
    simp only [pow_mul]
    have hc : Ev (A * L⁻¹^j * ((1 / (√L)⁻¹) ^ 2) ^ j = A) :=
      hp.mono fun h => by
        rw [one_div, inv_inv, Real.sq_sqrt h.le, inv_pow, ← div_eq_mul_inv,
          div_mul_cancel₀ _ (pow_ne_zero _ h.ne')]
    plotjet [hx,pb,ha,hc] via [hw.jet he]
  · exact Damping.point_zero hs hx pb hf (by plotjet [hx,pb,hz hd] via [hw.jet he])

lemma train_decay {s : Hy (X → ℝ)} {S : Hy ℝ} {a : Hy (ℝ × X → E)}
    (hm : Radial b m) (hr : Ev (0 < r)) (hp : Ev (0 < S)) (hl : r ≲[b] S)
    (hx : ‖x‖ ≲[b] 1)
    (hs : AllJetAt b S s x) (hd : S ≲[b] r + |s x|)
    (ha : ∀ l : Hy ℝ, Ev (l ∈ m.band) → AllJetAt b A a (l,x)) (j : ℕ) :
    AllJetAt b (A * (r/S)^j) (train m r s a) x := by
  refine (suppress (L := S/r) (A := A) (φ := fun p => p.1/r * s p.2) hm.toOk hx
    (hp.mp (hr.mono fun f g => div_pos g f)) (by ugrow [hr,hl]) ?_ j).mono (by
      simp only [inv_div]; exact .refl _)
  intro l he
  refine ⟨by plotjet [hx,hm.bounded he] via [hs], ha l he, fun bad => ?_⟩
  have hv : Ev (fderiv ℝ (fun t => t/r * s x) l 1 = 1/r * s x) := by
    exact .of_forall (by
      intro
      have h := (((hasFDerivAt_id (𝕜 := ℝ) l).mul_const r⁻¹).mul_const (s x)).fderiv
      simp only [id_eq] at h
      simp only [div_eq_mul_inv,h,smul_apply,ContinuousLinearMap.id_apply,smul_eq_mul]
      ring)
  exfalso
  vgrow [hv, hr, hp, hd, bad]

/-! ## Leakage -/

variable {z : Hy Z} {h : Hy Half} {q : Hy (X → Z)}
  {u : Hy (Y × X → ℝ)} {a : Hy (Mode × X → E)}

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
abbrev Level (b : Budget) (m : Hy (Window ℝ)) (A : Hy ℝ) (a : Hy (Mode × X → E)) (x : Hy X) :=
  ∀ j : Hy Mode, Ev (j ∈ (both m).band) → AllJetAt b A a (j,x)

abbrev Missing (b : Budget) (m : Hy (Window ℝ)) (D : Hy Y) (a : Hy (Mode × X → E)) (x : Hy X) :=
  ∀ j : Hy Mode, Ev (j ∈ (both m).band) → rad (dir j.2 - D) ≺[b] 1 →
    AllJetAt b 0 a (j,x)

lemma Carrier.chirp_jet (hu : Carrier b r z q x u) (hm : Radial b m)
    {j : Hy Mode} (hj : Ev (j ∈ (both m).band)) :
    AllJetAt b (R r z/r) (chirp r u) (j,x) := by
  unfold chirp
  plotjet [hu.bounded,(both_ok hm).bounded hj]
    via [hu.jet _ (mem_ring (mem_both.mp hj).2)]

private lemma gradient (g : Y → ℝ) (j : Mode) (hg : DifferentiableAt ℝ g j.2) (r : ℝ) :
    let L := fderiv ℝ (fun p : Mode => p.1/r * g p.2) j
    L (1,0) = g j.2 / r ∧
    |j.1/r| * ‖fderiv ℝ g j.2‖ ≤ ‖L‖ := by
  intro L
  have e (t : Mode) :
      L t = j.1/r * fderiv ℝ g j.2 t.2 + g j.2 * (r⁻¹ * t.1) := by
    have he := ((hasFDerivAt_fst.mul_const r⁻¹).mul
      (hg.hasFDerivAt.comp j hasFDerivAt_snd)).fderiv
    simp only [Pi.mul_def,Function.comp_def] at he
    simp [L,div_eq_mul_inv,he]
  refine ⟨by simp [e,div_eq_mul_inv], ?_⟩
  rw [← Real.norm_eq_abs, ← norm_smul]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun t => ?_
  simpa [Prod.norm_def,e] using L.le_opNorm (0,t)

lemma leak (hu : Carrier b r z q x u) (hm : Radial b m) (ha : Level b m A a x)
    (hq : ∀ h : Hy Half, Ev (OnCone h r z) → Missing b m (bearing h z) a x)
    (n : ℕ) : AllJetAt b (A * (r/R r z)^n) (glow m r u a) x := by
  have hs := sizes hu.pos z
  let : (volume : Measure Mode).IsAddHaarMeasure := by
    change (volume.prod volume).IsAddHaarMeasure
    infer_instance
  refine (suppress (φ := chirp r u) (L := R r z/r) (A := A) (both_ok hm) hu.bounded
    (hs.mono fun h => div_pos (h.1.trans_le (h.2.1.trans h.2.2)) h.1)
    (by ugrow [hs]) ?_ n).mono (by simp only [inv_div]; exact .refl _)
  intro j hj
  refine ⟨hu.chirp_jet hm hj, ha j hj, fun bad => ?_⟩
  obtain ⟨fj, rj⟩ := mem_both.mp hj
  have rr := mem_ring rj
  let L : Hy (Mode →L[ℝ] ℝ) := fun [_] => fderiv ℝ (fun p => chirp r u (p,x)) j
  change (1 + ‖L‖) ≺[b] R r z/r at bad
  have he : Ev (L (1,0) = u (j.2,x) / r ∧
      |j.1/r| * ‖fderiv ℝ (fun v => u (v,x)) j.2‖ ≤ ‖L‖) := by
    filter_upwards [(hu.jet _ rr 1).cd] with _ hc
    exact gradient _ j (((hc.comp j.2 (contDiffAt_id.prodMk contDiffAt_const))).differentiableAt
      (by simp)) r
  obtain ⟨h,hz,hd⟩ := hu.nearly.localize (b := b) (fun _ => hu.critical) rr
    (by ugrow [hs,bad]) (by vgrow [he,hs,bad]) (by ugrow [he,hs,bad,(hm.freq fj).1])
  exact hq h hz j hj hd

lemma leak_cone (hu : Carrier b r z q x u) (hm : Radial b m) (ha : Level b m A a x)
    (hz : Ev (OnCone h r z)) (hq : Missing b m (bearing h z) a x)
    (n : ℕ) : AllJetAt b (A * (r/R r z)^n) (glow m r u a) x := by
  refine leak hu hm ha (fun k hk j hj hd => hq j hj ?_) n
  have e : Ev (rad (dir j.2 - bearing h z) = rad (dir j.2 - bearing k z)) :=
    (hz.and hk).mono fun g => by rw [g.1.unique g.2]
  ugrow [hd,e]

/-! ## Angular cap -/

private def brim : ContDiffBump (0 : ℝ) :=
  ⟨1/16,1/8,by norm_num,by norm_num⟩

def hood (v : Y) : ℝ := brim (rad v ^ 2)

lemma hood_cd : ContDiff ℝ ∞ hood := by
  unfold hood
  simp only [rad_sq]
  apply brim.contDiff.comp
  unfold dotProduct
  fun_prop

private lemma high_hood (v : Y) (hv : 1/2 < rad v) : hood =ᶠ[𝓝 v] 0 := by
  filter_upwards [continuous_rad.continuousAt.eventually (lt_mem_nhds hv)] with u hu
  refine brim.zero_of_le_dist ?_
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (sq_nonneg _)]
  change 1/8 ≤ _
  nlinarith

private lemma low_hood (v : Y) (hv : rad v < 1/4) : hood =ᶠ[𝓝 v] fun _ => 1 := by
  filter_upwards [continuous_rad.continuousAt.eventually (gt_mem_nhds hv)] with u hu
  refine brim.one_of_mem_closedBall ?_
  rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_of_nonneg (sq_nonneg _)]
  change _ ≤ 1/16
  nlinarith [rad_nonneg u]

lemma hood_jet (v : Hy Y) : AllJetAt b 1 hood v := by
  by_cases hv : Ev (rad v ≤ 1/2)
  · exact .of_compact (isCompact_rad_le (1/2)) (fun _ _ => hood_cd.contDiffAt) hv
  · exact AllJetAt.zero.congr ((ev_not.mpr hv).mono fun h => high_hood _ (lt_of_not_ge h))

@[expose] def offset (q : X → Z) (h : Half) (p : Mode × X) :=
  dir p.1.2 - bearing h (q p.2)

@[expose] def trim (q : X → Z) (h : Half) (a : Mode × X → E) (p : Mode × X) :=
  hood (offset q h p) • a p

private lemma Carrier.offset_jet (hu : Carrier b r z q x u) (hz : Ev (OnCone h r z))
    {l : Hy ℝ} (hl : l ≐[b] 1) {n : Hy Y} (hn : Ev (n ∈ ringSet)) :
    AllJetAt b 1 (offset q h) ((l,n),x) := by
  have rn := mem_ring hn
  have bd := (ann_bounds rn).2
  unfold offset
  refine AllJetAt.sub (jet_dir (A := 1) ?_ (ann_bounds rn).1 (by ugrow [rn])) ?_
  · plotjet [hu.bounded,hl,bd]
  · plotjet [hu.bounded,hl,bd] via [hu.axis_jet hz]

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
private lemma trim_jet (hu : Carrier b r z q x u) (hz : Ev (OnCone h r z))
    {l : Hy ℝ} (hl : l ≐[b] 1) {n : Hy Y} (hn : Ev (n ∈ ringSet))
    (ha : AllJetAt b A a ((l,n),x)) :
    AllJetAt b A (trim q h a) ((l,n),x) := by
  simpa only [one_mul] using!
    ((hu.offset_jet hz hl hn).comp_left (hood_jet _)).smul ha

/-- Strip off the stationary factor's carrier before the angular integral. -/
@[expose] def envelope (q : X → Z) (h : Half) (r : ℝ)
    (u : Y × X → ℝ) (a : Mode × X → E) (p : ℝ × X) :=
  synth angular fun n =>
    spiral (p.1/r * (u (n,p.2) - s h (q p.2))) (trim q h a ((p.1,n),p.2))

section Cap

private def turn (w : Y) (q : X → Z) (h : Half) (p : Y × ℝ × X) :=
  rotate w (bearing h (q p.2.2)) p.1

private def turnPhase (w : Y) (q : X → Z) (h : Half) (r : ℝ)
    (u : Y × X → ℝ) (p : Y × ℝ × X) :=
  p.2.1/r * (u (turn w q h p,p.2.2) - s h (q p.2.2))

private def turnAmp (w : Y) (q : X → Z) (h : Half)
    (a : Mode × X → E) (p : Y × ℝ × X) :=
  buttonWeight p.1 • trim q h a ((p.2.1,turn w q h p),p.2.2)

private lemma phase_gradient (hu : Carrier b r z q x u) (hz : Ev (OnCone h r z))
    {l : Hy ℝ} (hl : l ≐[b] 1)
    {n : Hy Y} (hn : rad n ≐ 1) (hd : Ev (rad (dir n - bearing h z) ≤ 1/2)) :
    rad (dir n - bearing h z) * R r z/r ≲[b]
      ‖fderiv ℝ (fun v => turnPhase (bearing h z) q h r u (v,l,x)) n‖ := by
  have lower := hu.nearly.lower hz (hu.critical hz) hn hd
  have e : Ev (‖fderiv ℝ (fun v => turnPhase (bearing h z) q h r u (v,l,x)) n‖ =
      |l/r| * ‖fderiv ℝ (fun v => u (v,x)) n‖) := by
    filter_upwards [hu.rotated_self hz, (hu.jet n hn 1).cd] with _ hr hc
    simp only [turnPhase, turn, hr]
    have hφ : DifferentiableAt ℝ (fun v => u (v,x)) n :=
      (hc.comp n (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
    rw [((hφ.hasFDerivAt.sub_const (s h (q x))).const_mul (l/r)).fderiv, norm_smul]
    rfl
  ugrow [e,hl,lower]

open Damping

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
private lemma cap_point (hu : Carrier b r z q x u) (hz : Ev (OnCone h r z))
    {l : Hy ℝ} (hl : l ≐[b] 1)
    {n : Hy Y} (hn : Ev (n ∈ ringSet)) {k : ℕ} :
    let v : Hy Y := fun [_] => bearing h z
    let c : Hy ℝ := √(r/R r z)
    let T : Hy ℝ := rad (dir n - v) + c
    AllJetAt b (A * (T/c)^k) a ((l,n),x) →
    Point b (A * decay c v (dir n)) c (k+4)
      (turnPhase v q h r u) (turnAmp v q h a) n (l,x) := by
  intro v c T ha
  have rn := mem_ring hn
  have bd := (ann_bounds rn).2
  have hb := hu.bounded
  have bx : ‖(l,x)‖ ≲[b] 1 := by vgrow [hb,hl]
  have hs := sizes hu.pos z
  have pc : Ev (0 < c) :=
    hs.mono fun g => Real.sqrt_pos_of_pos (div_pos g.1 (g.1.trans_le (g.2.1.trans g.2.2)))
  have eq : Ev (turn v q h (n,l,x) = n) := (hu.rotated_self hz).mono fun h => h n
  have j : AllJetAt b 1 (turn v q h) (n,l,x) := by
    unfold turn
    exact jet_rotate (hu.axis_center hz) (by plotjet [hb,hl,bd] via [hu.axis_jet hz])
      (by plotjet [hb,hl,bd])
  by_cases high : Ev (1/2 < rad (dir n - bearing h z))
  · have sv := plot_s hu.pos hz hu.center (by plotjet [hu.plot])
    have off : AllJetAt b 1
        (fun p => offset q h ((p.2.1,turn v q h p),p.2.2)) (n,l,x) := by
      plotjet [j,hb,hl,bd] via [hu.offset_jet hz hl hn] matching [eq]
    refine point_zero pc bx (b.of_bound bd) (A := R r z/r) ?_ ?_
    · unfold turnPhase
      plotjet [j,hb,hl,bd] via [hu.jet n rn,sv h] matching [eq]
    refine AllJetAt.zero.congr ?_
    filter_upwards [high,hu.center,eq,(off 0).cd] with _ hd he ht hj
    have g : 1/2 < rad (offset q h ((l,turn v q h (n,l,x)),x)) := by
      rw [ht]; simpa only [offset,he] using hd
    filter_upwards [hj.continuousAt.eventually (high_hood _ g)] with p hp
    dsimp only [Pi.zero_apply] at hp
    rw [turnAmp, trim, hp, zero_smul, smul_zero]
  have hd := (ev_not.mpr high).mono fun g => le_of_not_gt g
  have nn : Ev (0 ≤ rad (dir n - bearing h z)) := .of_forall (rad_nonneg _)
  have ce : Ev (c = √(r/R r z)) := .of_forall rfl
  have te : Ev (T = rad (dir n - bearing h z) + c) := .of_forall rfl
  have bt : T ≲[b] 1 := by ugrow [hs,hd,nn,ce,te]
  refine point (t := T) (by ugrow [pc,nn,te])
    (by ugrow [phase_gradient hu hz hl rn hd, hs,nn,ce,te]) ?_ (scaled ?_ bx (b.of_bound bd) bt)
  · have cap := hu.cap hz rn hd (by ugrow [pc,nn,te]) bt
    unfold Scaled turnPhase turn
    plotjet [hb,hl,hs,ce] via [cap]
  · unfold turnAmp decay
    simp only [pow_add]
    have bw : AllJetAt b 1 buttonWeight n := (angular_ok b).jet hn
    have ev : Ev (rad (dir n - v) = rad (dir n - bearing h z)) := .of_forall rfl
    plotjet [j,hb,hl,bd,pc,nn,te,ev] via [bw,trim_jet hu hz hl hn ha] matching [eq]

private lemma mass_decay {δ : Hy ℝ} {v : Hy Y} (hp : Ev (0 < δ)) (hv : Ev (rad v = 1)) :
    (∫ n in ringSet, |A * decay δ v (dir n)|) ≲[b] A * δ^2 := by
  obtain ⟨C,hC⟩ := decay_integral
  have e : Ev (|(∫ n in ringSet, |A * decay δ v (dir n)|)| ≤ |A| * (C * δ^2)) := by
    filter_upwards [hp,hv] with _ hp hv
    rw [abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hC hp hv) (abs_nonneg A))
    have nn (w : Y) : 0 ≤ decay δ v w := by unfold decay; positivity
    simp only [abs_mul,abs_of_nonneg (nn _), integral_const_mul]
    exact le_rfl
  ugrow [e]

private lemma envelope_power (hu : Carrier b r z q x u) (hz : Ev (OnCone h r z))
    {l : Hy ℝ} (hl : l ≐[b] 1) (k : ℕ)
    (ha : ∀ n : Hy Y, Ev (n ∈ ringSet) →
      AllJetAt b (A * ((rad (dir n - bearing h z) + √(r/R r z)) / √(r/R r z))^k)
        a ((l,n),x)) :
    AllJetAt b (A * (r/R r z)) (envelope q h r u a) (l,x) := by
  have hs := sizes hu.pos z
  have hv := (hu.axis_center hz).mono fun h => h.1
  have pc : Ev (0 < √(r/R r z)) :=
    hs.mono fun g => Real.sqrt_pos_of_pos (div_pos g.1 (g.1.trans_le (g.2.1.trans g.2.2)))
  have hi : Ev (IntegrableOn
      (fun n => A * decay √(r/R r z) (bearing h z) (dir n)) ringSet) :=
    pc.mono fun f => (decay_integrable f _).const_mul A
  have j := damping volume (k+4) √(r/R r z)
    (φ := turnPhase (bearing h z) q h r u)
    (a := turnAmp (bearing h z) q h a)
    (K := ringSet) (.of_forall fun [_] => compact_ring) hi
    (.of_forall (Eventually.of_forall fun _ n hn => by simp [turnAmp, button_ring n hn]))
    (x := (l,x)) (fun n hn => cap_point hu hz hl hn (ha n hn))
  refine (j.mono ((mass_decay pc hv).trans (by ugrow [hs]))).congr ?_
  filter_upwards [hv,hu.axis_local hz] with _ hv he
  filter_upwards [(continuous_snd.continuousAt (x := (l,x))).eventually he] with p hp
  unfold envelope synth angular
  rw [← button_rotate hv hp.2]
  exact integral_congr_ae (.of_forall fun n => smul_comm _ _ _)

end Cap

lemma envelope_jet (hu : Carrier b r z q x u) (hm : Radial b m) (ha : Level b m A a x)
    (hz : Ev (OnCone h r z)) {l : Hy ℝ} (hl : Ev (l ∈ m.band)) :
    AllJetAt b (A * (r/R r z)) (envelope q h r u a) (l,x) :=
  envelope_power hu hz (hm.freq hl).1 0 fun n hn => by
    simpa only [pow_zero,mul_one] using ha (l,n) (mem_both.mpr ⟨hl,hn⟩)

lemma envelope_quiet (hu : Carrier b r z q x u) (hm : Radial b m)
    (ha : Level b m A a x)
    (hz : Ev (OnCone h r z)) (hq : Missing b m (bearing h z) a x) (k : ℕ)
    {l : Hy ℝ} (hl : Ev (l ∈ m.band)) :
    AllJetAt b (A * (r/R r z)^k) (envelope q h r u a) (l,x) := by
  have hs := sizes hu.pos z
  refine (envelope_power (A := A * (r/R r z)^k) hu hz (hm.freq hl).1 (2*k) ?_).mono
    (by ugrow [hs])
  intro n hn
  by_cases near : rad (dir n - bearing h z) ≺[b] 1
  · exact (hq (l,n) (mem_both.mpr ⟨hl,hn⟩) near).mono .zero
  have nn : Ev (0 ≤ rad (dir n - bearing h z)) := .of_forall (rad_nonneg _)
  have f : 1 ≲[b] r/R r z * ((rad (dir n - bearing h z) + √(r/R r z)) / √(r/R r z))^2 := by
    ugrow [hs,nn,near]
  have fk := f.pow k
  simp only [one_pow,mul_pow] at fk
  exact (ha (l,n) (mem_both.mpr ⟨hl,hn⟩)).mono (by simp only [pow_mul]; ugrow [fk])

/-! ## Splitting the output -/

section Nice
omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

@[expose] def Fittable (w : Window P) (f : P → E) :=
  Integrable (fun p => w.wt p • f p)

/-- Smooth windows (through order n), with compact support. -/
@[expose] def Nice (n : ℕ) (w : Window P) :=
  Valid w ∧ ∀ p ∈ w.band, ContDiffAt ℝ n w.wt p

lemma Window.Ok.nice (hw : Window.Ok b w) (n : ℕ) : Ev (Nice n w) :=
  hw.valid.and (ev_forall.mpr fun _ => ev_imp.mpr fun hp => (hw.jet hp n).cd)

@[expose] def Together (n : ℕ) (w : Window P) (f : P × X → E) (x : X) :=
  ∀ p ∈ w.band, ContDiffAt ℝ n f (p,x)

omit [MeasureSpace P] in
lemma Together.eventually {n : ℕ} {w : Window P} {f : P × X → E} {x : X}
    (ht : Together n w f x) (hw : Valid w) :
    ∀ᶠ y in 𝓝 x, Together n w f y :=
  hw.1.eventually_forall_of_forall_eventually fun p hp =>
    ((continuous_snd.prodMk continuous_fst).continuousAt (x := (x,p))).eventually <|
      (ht p hp).eventually (by simp)

variable [BorelSpace P] [IsFiniteMeasureOnCompacts (volume : Measure P)]

omit [NormedSpace ℝ P] in
lemma Valid.fit {w : Window P} {f : P → E} (hw : Valid w)
    (hf : ∀ p ∈ w.band, ContinuousAt (fun q => w.wt q • f q) p) :
    Fittable w f := by
  have hc : Continuous (fun p => w.wt p • f p) := by
    rw [continuous_iff_continuousAt]
    intro p
    by_cases hp : p ∈ w.band
    · exact hf p hp
    · exact continuousAt_const.congr
        ((hw.1.isClosed.isOpen_compl.eventually_mem hp).mono fun p hp => by
          dsimp only; rw [hw.2 p hp,zero_smul])
  exact hc.integrable_of_hasCompactSupport (.of_support_subset_isCompact hw.1 fun p hp =>
    by_contra fun h => hp (by dsimp only; rw [hw.2 p h,zero_smul]))

lemma Together.fit {n : ℕ} {w : Window P} {f : P × X → E} {x : X}
    (ht : Together n w f x) (hw : Nice n w) :
    Fittable w (fun p => f (p,x)) :=
  hw.1.fit fun p hp => (hw.2 p hp).continuousAt.smul <|
    ((ht p hp).comp p (contDiffAt_id.prodMk contDiffAt_const)).continuousAt

lemma evt_fit {f : Hy (P × X → E)} {n : ℕ} (hw : Window.Ok b w)
    (hf : ∀ p : Hy P, Ev (p ∈ w.band) → Ev (ContDiffAt ℝ n f (p,x))) :
    Ev (∀ᶠ y in 𝓝 x, Fittable w (fun p => f (p,y))) := by
  have t : Ev (Together n w f x) := ev_forall.mpr fun p => ev_imp.mpr (hf p)
  filter_upwards [hw.nice n,t] with _ hw ht
  exact (ht.eventually hw.1).mono fun _ g => g.fit hw

end Nice

lemma glow_fit (hu : Carrier b r z q x u) (hm : Radial b m) (ha : Level b m A a x) :
    Ev (∀ᶠ y in 𝓝 x,
      Fittable (both m) (fun j => spiral (chirp r u (j,y)) (a (j,y)))) := by
  refine evt_fit (n := 0) (f := fun p => spiral (chirp r u p) (a p)) (both_ok hm) ?_
  intro j hj
  filter_upwards [(hu.chirp_jet hm hj 0).cd, (ha j hj 0).cd] with _ hc ha
  exact ((contDiffAt_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffAt _ hc)).cexp).smul ha

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
lemma synth_both {m : Window ℝ} {f : Mode → E} (hf : Fittable (both m) f) :
    synth (both m) f = synth m (fun l => synth angular (fun n => f (l,n))) :=
  (integral_prod _ hf).trans <| integral_congr_ae (.of_forall fun l => by
    dsimp only [synth]
    rw [← integral_smul]
    exact integral_congr_ae (.of_forall fun _ => mul_smul _ _ _))

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
lemma spiral_synth (w : Window P) (f : P → E) (t : ℝ) :
    spiral t (synth w f) = synth w (fun p => spiral t (f p)) :=
  (integral_smul _ _).symm.trans <| integral_congr_ae (.of_forall fun _ => smul_comm _ _ _)

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
lemma spiral_add (s t : ℝ) (a : E) : spiral s (spiral t a) = spiral (s + t) a := by
  simp [spiral, mul_add, Complex.exp_add, mul_smul]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
lemma synth_sub {w : Window P} {f g : P → E}
    (hf : Fittable w f) (hg : Fittable w g) :
    synth w f - synth w g = synth w (fun p => f p - g p) :=
  (integral_sub hf hg).symm.trans (integral_congr_ae (.of_forall fun _ => (smul_sub ..).symm))

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
private lemma train_eq {m : Window ℝ} {q : X → Z} {h : Half} {r : ℝ}
    {u : Y × X → ℝ} {a : Mode × X → E} {x : X}
    (hf : Fittable (both m) (fun j => spiral (chirp r u (j,x)) (trim q h a (j,x)))) :
    train m r (fun y => s h (q y)) (envelope q h r u a) x =
      glow m r u (trim q h a) x := by
  rw [glow,synth_both hf]
  unfold train
  refine congrArg _ (funext fun l => ?_)
  rw [envelope, spiral_synth]
  refine congrArg _ (funext fun n => ?_)
  rw [spiral_add,chirp,mul_sub,add_sub_cancel]

/-- Removing the cap term leaves a rapidly decaying error with arbitrary jets. -/
lemma glow_split (hu : Carrier b r z q x u) (hm : Radial b m)
    (ha : Level b m A a x) (hz : Ev (OnCone h r z)) (n : ℕ) :
    AllJetAt b (A * (r/R r z)^n)
      (fun y => glow m r u a y -
        train m r (fun w => s h (q w)) (envelope q h r u a) y) x := by
  have ht : Level b m A (trim q h a) x := fun j hj =>
    trim_jet hu hz (hm.freq (mem_both.mp hj).1).1 (mem_both.mp hj).2 (ha j hj)
  have miss : Missing b m (bearing h z) (fun p => a p - trim q h a p) x := by
    intro j hj hd
    have low : Ev (rad (dir j.2 - bearing h z) < 1/4) := by ugrow [hd]
    have off := hu.offset_jet hz (hm.freq (mem_both.mp hj).1).1 (mem_both.mp hj).2
    refine AllJetAt.zero.congr ?_
    filter_upwards [low,hu.center,(off 0).cd] with _ hl he hc
    have g : rad (offset q h (j,x)) < 1/4 := by simpa only [offset,he] using hl
    filter_upwards [hc.continuousAt.eventually (low_hood _ g)] with p hp
    rw [trim,hp,one_smul,sub_self]
  refine (leak_cone hu hm (fun j hj => (ha j hj).sub (ht j hj)) hz miss n).congr ?_
  filter_upwards [glow_fit hu hm ha,glow_fit hu hm ht] with _ hf hg
  filter_upwards [hf,hg] with y hy gy
  rw [train_eq gy,glow,glow,glow,synth_sub hy gy]
  exact congrArg _ (funext fun _ => (smul_sub ..).symm)

lemma train_cone {a : Hy (ℝ × X → E)} (hm : Radial b m)
    (hr : Ev (0 < r)) (hx : ‖x‖ ≲[b] 1)
    (hz : Ev (OnCone h r z)) (hp : Looks b r 1 z q x)
    (ha : ∀ l : Hy ℝ, Ev (l ∈ m.band) → AllJetAt b A a (l,x)) (n : ℕ) :
    AllJetAt b (A * (r/d r z)^n) (train m r (fun y => s h (q y)) a) x := by
  have hs := sizes hr z
  refine train_decay hm hr (positive_d hr z) (by ugrow [hs]) hx (hp.normal hz) ?_ ha n
  have e : Ev (d r z ≤ 3 * (|r| + |s h (q x)|)) := by
    filter_upwards [hr,hp.center] with _ hr he
    rw [he]
    exact (d_le_s hr h z).trans (mul_le_mul_of_nonneg_left (soft_le ..) (by norm_num))
  ugrow [hs,e]

lemma glow_decay (hu : Carrier b r z q x u) (hm : Radial b m) (ha : Level b m A a x)
    (hp : Looks b r 1 z q x) (n : ℕ) :
    AllJetAt b (A * (r/R r z) * (r/d r z)^n) (glow m r u a) x := by
  have h : r/R r z ≲[b] r/d r z := by ugrow [sizes hu.pos z]
  have e : A * (r/R r z)^(n+1) ≲[b] A * (r/R r z) * (r/d r z)^n := by
    simp only [pow_succ]
    ugrow [h.pow n]
  rcases cone_cases r z with ⟨h,hz⟩|off
  · have cap := train_cone hm hu.pos hu.bounded hz hp (fun _ => envelope_jet hu hm ha hz) n
    simpa only [sub_add_cancel] using ((glow_split hu hm ha hz (n+1)).mono e).add cap
  · refine (leak hu hm ha (fun h hh => ?_) (n+1)).mono e
    obtain ⟨_,ho,hc⟩ := (off.and hh).exists_point
    exact (ho h hc).elim

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse.WKB
