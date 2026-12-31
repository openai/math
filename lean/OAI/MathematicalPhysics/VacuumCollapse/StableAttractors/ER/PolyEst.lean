module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinPolyRaw
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.Tame.CalcEstTame

/-!
# Estimate tactic through Einstein polynomials

`polyest [facts]` on an estimate of an array (codomain nested functions ending
in the scalar ring), proving entrywise estimates by syntax-directed
homogeneity with respect to a single weight. Uses `polyrel` and its rule set,
especially effective for `ER.Raw` contractions. See tactic doc for usage.

### How

The core of a bound here (`Model`) is a predicate on scalar families, with size
indexed by a degree. Sums need equal degree; products add degrees; fixed scalars
are degree zero; zero is any degree. Thus the predicate gives a graded `PolyRel`.
We must also support negative degrees there; allow only zero in negative degrees.

* Value bounds (`Dom`, `Bd`): family parameter `Cur`.
* Field bounds (`Sym`, `Tame`): family parameter `Cur × E`, with `E` the field domain.
* Grading via `powCost w` (d-th power of weight w); in exponent-based bounds
  `Bd`, `Tame`, via `linCost w` (d times w).
* Only the left (family) side of the relation is meaningful. Provide a parallel
  right side by dummy evaluation (`atPt`), so `polyrel` can apply its rules.

After converting array estimates to entries, use `hint` for inputs and `root`
for the goal to reduce to this relation. Now `polyrel` can propagate estimates
and infer intermediate weights, e.g. in an Einstein polynomial with inputs
of different degrees depending on syntactic slot.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyEst

set_option autoImplicit false

section
@[expose] public section
noncomputable section

/-- An estimate on scalar families, with size represented in degrees. -/
structure Model (Y R S : Type) [CommRing R] where
  bound : S → (Y → R) → Prop
  atPt : Y
  size : ℕ → S
  fixed (r : R) : bound (size 0) (fun _ => r)
  zero d : bound (size d) (fun _ => 0)
  add {d f g} : bound (size d) f → bound (size d) g → bound (size d) (f+g)
  mul {d e f g} : bound (size d) f → bound (size e) g → bound (size (d+e)) (f*g)

section
variable {Y R S : Type} [CommRing R] [Algebra ℚ R] (m : Model Y R S)

/-- Estimates are graded for natural degrees; extend by zero in negative degrees. -/
def family : PolyRel Y R R where
  rel d f _ := m.bound (m.size d.toNat) f ∧ (d < 0 → f = 0)
  zero _ := ⟨m.zero _, fun _ => rfl⟩
  rat _ := ⟨m.fixed _, fun h => (lt_irrefl _ h).elim⟩
  add {d f g} _ _ hf hg :=
    ⟨m.add hf.1 hg.1, fun h => show f+g = 0 by rw [hf.2 h, hg.2 h, add_zero]⟩
  mul {d e f g} _ _ hf hg := by
    change m.bound _ (f*g) ∧ (_ → f*g = 0)
    rcases lt_or_ge d 0 with h | h
    · rw [hf.2 h, zero_mul]
      exact ⟨m.zero _, fun _ => rfl⟩
    rcases lt_or_ge e 0 with i | i
    · rw [hg.2 i, mul_zero]
      exact ⟨m.zero _, fun _ => rfl⟩
    rw [Int.toNat_add h i]
    exact ⟨m.mul hf.1 hg.1, fun p => ((add_nonneg h i).not_gt p).elim⟩

theorem hint (s : S) (d : ℕ) (f : Y → R) (cost : m.size d = s)
    (h : m.bound s f) (b : R) : (family m).rel d f b := by
  refine ⟨?_, by omega⟩
  rwa [Int.toNat_natCast, cost]

theorem root (s : S) (d : ℕ) (f : Y → R) (cost : m.size d = s)
    (h : (family m).rel d f (f m.atPt)) : m.bound s f := by
  rw [← cost]
  simpa only [Int.toNat_natCast] using h.1

theorem fixed {a b : R} : (family m).rel 0 (fun _ => a) b :=
  hint m _ 0 _ rfl (m.fixed _) b

end

abbrev powCost (s : ℋ ℝ) (d : ℕ) : ℋ ℝ := s ^ d
abbrev linCost (s : ℝ) (d : ℕ) := d * s

section

variable (R : Type) [NormedCommRing R]

def dom (G : Gauge) (w : ℋ ℝ) : Model Cur R (ℋ ℝ) where
  bound s f := G.Dom (f inferInstance) s
  atPt := ⟨0⟩
  size := powCost w
  fixed a := by simp only [powCost, pow_zero]; exact .const a
  zero _ := .zero
  add := Gauge.Dom.add
  mul hf hg := by
    simp only [powCost, pow_add]
    exact hf.mul hg

def bd (K : Scale) (w : ℝ) : Model Cur R ℝ where
  bound s f := K.Bd s (f inferInstance)
  atPt := ⟨0⟩
  size := linCost w
  fixed a := by simp only [linCost, Nat.cast_zero, zero_mul]; exact K.const_bd a
  zero _ := .zero
  add := Scale.Bd.add
  mul hf hg := by
    simp only [linCost, Nat.cast_add, add_mul]
    exact hf.mul hg

variable [NormedAlgebra ℝ R] {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]

def sym (G : Gauge) (n : ℕ∞) (x : ℋ E) (c : ℋ (ι → ℝ)) (m : Mask ι) (w : ℋ ℝ) :
    Model (Cur × E) R (ℋ ℝ) where
  bound s f := G.Sym n (fun y => f (inferInstance, y)) x c s m
  atPt := (⟨0⟩, 0)
  size := powCost w
  fixed a := by simp only [powCost, pow_zero]; exact .fixed a
  zero _ := .zero
  add hf hg := hf.add hg
  mul hf hg := by simp only [powCost, pow_add]; exact hf.mul hg

def tame (K : Scale) (x : ℋ E) (σ w : ℝ) : Model (Cur × E) R ℝ where
  bound s f := K.Tame x σ s (fun y => f (inferInstance, y))
  atPt := (⟨0⟩, 0)
  size := linCost w
  fixed a := by simp only [linCost, Nat.cast_zero, zero_mul]; exact .fixed a
  zero _ := .zero
  add hf hg := hf.add hg
  mul hf hg := by
    simp only [linCost, Nat.cast_add, add_mul]
    exact hf.mul hg

end

section
variable {ι F : Type} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {v : ℋ (ι → F)}

theorem domEntry {G : Gauge} {s : ℋ ℝ} (h : G.Dom v s) (i : ι) : G.Dom (v i) s :=
  h.clm (ContinuousLinearMap.proj i)

theorem bdEntry {K : Scale} {b : ℝ} (h : K.Bd b v) (i : ι) : K.Bd b (v i) :=
  .of_dom (domEntry h.dom i)

omit [NormedSpace ℝ F] in
theorem bdPi {K : Scale} {b : ℝ} (h : ∀ i : ι, K.Bd b (v i)) : K.Bd b v :=
  .of_dom (.pi fun i => (h i).dom)
end

theorem pow0 (w : ℋ ℝ) : (powCost w 0 : ℋ ℝ) = (1 : ℋ ℝ) := by simp [powCost]
theorem pow1 (w : ℋ ℝ) : (powCost w 1 : ℋ ℝ) = (w : ℋ ℝ) := by simp [powCost]
theorem lin0 (w : ℝ) : linCost w 0 = 0 := by simp [linCost]
theorem lin1 (w : ℝ) : linCost w 1 = w := by simp [linCost]

end
end

public meta section

open Lean Meta Elab Tactic

/-- Estimate language and its model constructor, array descent lemmas, size convention. -/
private structure Kind where
  model : Name
  descend : Name
  entry : Name
  additive : Bool

private structure View where
  kind : Kind
  space : Option Expr -- none for values, some E for fields
  params : Array Expr
  size : Expr
  f : Expr

private def view (e : Expr) : MetaM View := do
  match_expr e.consumeMData with
  | Gauge.Dom _ _ g f s =>
    return ⟨⟨``dom, ``Gauge.Dom.pi, ``domEntry, false⟩, none, #[g], s, f⟩
  | Scale.Bd _ _ k s f =>
    return ⟨⟨``bd, ``bdPi, ``bdEntry, true⟩, none, #[k], s, f⟩
  | Gauge.Sym e _ _ _ _ _ _ _ g n f x c s m =>
    return ⟨⟨``sym, ``Gauge.Sym.pi, ``Gauge.Sym.apply, false⟩, some e, #[g, n, x, c, m], s, f⟩
  | Scale.Tame e _ _ _ _ _ _ _ k x a s f =>
    return ⟨⟨``tame, ``Scale.Tame.pi, ``Scale.Tame.apply, true⟩, some e, #[k, x, a], s, f⟩
  | _ => throwError "expected Dom, Bd, Sym or Tame; got {e}"

private def resultType (v : View) : MetaM Expr := do
  forallBoundedTelescope (← inferType v.f) (some (if v.space.isSome then 2 else 1)) fun xs r => do
    let r ← Core.betaReduce r
    if xs.any (fun x => r.containsFVar x.fvarId!) then
      throwError "dependent codomain not supported"
    return r

/-- Is there an array index to peel off? -/
private def isArray (v : View) : MetaM Bool := do
  let r ← withReducible (whnf (← resultType v))
  return r.isForall

private def mkModel (v : View) (w : Expr) : MetaM Expr := do
  mkAppM v.kind.model ((#[← resultType v] ++ v.params).push w)

private def mkField (v : View) : MetaM Expr := do
  let some E := v.space | return (← Core.betaReduce v.f)
  withLocalDeclD `z (← mkAppM ``Prod #[mkConst ``Cur, E]) fun z => do
    let i ← mkAppM ``Prod.fst #[z]
    let y ← mkAppM ``Prod.snd #[z]
    mkLambdaFVars #[z] (← Core.betaReduce (mkApp2 v.f i y))

/-- Syntactic numeral. -/
private def numeral? (e : Expr) : Option Nat := do
  let_expr OfNat.ofNat _ n _ := e | none
  getRawNatValue? n

/-- Propose a degree d and size equation witness.
In particular, for power syntax we just parse the exponent, expecting the equation
to be definitional; caller checks via `mkAppM`. -/
private def cost (v : View) (w : Expr) : MetaM (Expr × Expr) := do
  let lin := v.kind.additive
  let et ← Core.betaReduce v.size
  -- For multiplicative sizes, inspect syntax under a Cur binder (loose bvar).
  let s := (if lin then et else (mkApp et (.bvar 0)).headBeta).consumeMData
  if numeral? s == some (if lin then 0 else 1) then
    return (mkNatLit 0, ← mkAppM (if lin then ``lin0 else ``pow0) #[w])
  if ← withReducible (isDefEq et w) then
    return (mkNatLit 1, ← mkAppM (if lin then ``lin1 else ``pow1) #[w])
  if lin then
    let_expr HMul.hMul _ _ _ _ l _ := s | fail
    let d ←
      if let some n := numeral? l then
        if n < 2 then fail else pure (mkNatLit n)
      else do
        let_expr Nat.cast _ _ d := l | fail
        pure d
    return (d, ← mkEqRefl et)
  else
    let_expr HPow.hPow _ _ _ _ _ d := s | fail
    if d.hasLooseBVars then fail
    unless ← isDefEq (← inferType d) (mkConst ``Nat) do fail
    return (d, ← mkEqRefl et)
where
  fail {α : Type} : MetaM α := throwError "cannot read degree from {v.size} (unit {w})"

/-- Convert a fact (possibly a function) to a hint. -/
private partial def factHint (model w p : Expr) : MetaM Expr := withIncRecDepth do
  forallTelescope (← instantiateMVars (← inferType p)) fun xs type => do
    let v ← view type
    let p := mkAppN p xs
    let proof ←
      if ← isArray v then
        factHint model w (← mkAppM v.kind.entry #[p])
      else do
        let (d, eq) ← cost v w
        mkAppM ``hint #[model, v.size, d, ← mkField v, eq, p]
    mkLambdaFVars xs proof

/-- Descend goal to an entry. -/
private partial def descend (m : MVarId) : MetaM MVarId := withIncRecDepth <| m.withContext do
  let v ← view (← instantiateMVars (← m.getType))
  unless ← isArray v do return m
  let [sub] ← m.applyConst v.kind.descend | throwError "pi descent failed"
  descend (← sub.intro1P).2

private def fixedHint (f _ : Expr) : MetaM (Option Name) :=
  if f.consumeMData.isLambda && !f.consumeMData.bindingBody!.hasLooseBVars then
    pure (some ``fixed)
  else pure none

private def closeGoal (m : MVarId) (w : Expr) (facts : Array Expr) :
    MetaM Unit := commitIfNoEx do
  let m ← descend m
  m.withContext do
    let ty ← instantiateMVars (← m.getType)
    let v ← view ty
    let model ← mkModel v w
    let (d, eq) ← cost v w
    let pf ← mkAppM ``root #[model, v.size, d, ← mkField v, eq]
    let .forallE _ lhs tgt _ ← inferType pf | throwError "internal: expected forall"
    unless ← isDefEq tgt ty do throwError "cannot unify {ty} with {tgt}"
    let sub ← mkFreshExprSyntheticOpaqueMVar (← Core.betaReduce lhs)
    unless ← m.checkedAssign (mkApp pf sub) do
      throwError "internal: assignment failed"
    let hints ← facts.mapM fun p => do
      let h ← factHint model w p
      let type ← Core.betaReduce (← inferType h)
      return { userName := `hint, type, value := h : Hypothesis }
    let (_, sub) ← sub.mvarId!.assertHypotheses hints
    if let bad :: _ ← PolyRel.Tactic.runCore { last := fixedHint } sub then
      bad.withContext do
        throwError "polyrel failed on {← instantiateMVars (← bad.getType)}"

/-- Estimate homogeneous arrays by polynomial propagation.

* Literal goal `G.Dom f s`, `G.Sym n f x c s`, `K.Bd s f` or `K.Tame x σ s f`
  (Sym may also have a mask).
* `polyest [fact, ...]`: `s` is also the weight; facts same estimate predicate
  with size either neutral or a power of weight. Estimates can concern
  arrays (functions), converted automatically to component hints.
  Facts may be universal (e.g., estimates on entries).
* `polyest [fact, ...] at w`: specify weight explicitly.
* Sizes: Dom/Sym use `1`, weight `w`, or `w ^ d` (d natural); Bd/Tame
  use `0`, `w`, or `d * w` with d cast from natural or literal ≥2.
  Degrees are 0 / 1 / d respectively (in priority order).
  Neutral element: use a literal numeral.
* Keep expressions syntactically clean as for `polyrel`; no metavariables.
  Use non-dependent arrays with a common leaf type ℝ or ℂ; assumes canonical
  instances. May need to pre-simplify (`Pi.add_apply`, `Finset.sum_apply`, etc.).
  See examples below.
-/
scoped syntax "polyest" " [" term,* "]" (" at " term)? : tactic

elab_rules : tactic
| `(tactic| polyest [$ps,*] $[at $unit]?) => do
  let m ← getMainGoal
  m.withContext do
    let v ← view (← instantiateMVars (← m.getType))
    let w ←
      if let some unit := unit then
        elabTermEnsuringType unit (some (← inferType v.size))
      else pure v.size
    let facts ← ps.getElems.mapM fun p => elabTerm p none
    let facts ← facts.mapM instantiateMVars
    let w ← instantiateMVars w
    if facts.any (·.hasExprMVar) || w.hasExprMVar ||
        (← instantiateMVars (← m.getType)).hasExprMVar then
      throwError "polyest: expected no metavariables"
    closeGoal m w facts
    replaceMainGoal []

end
end

example (P : Gauge) (x : ℋ (X 4)) (g : ℋ TenF) (ξ : ℋ (X 4 → X 4))
    (h : ℋ TenF) (w : ℋ ℝ)
    (hg : P.Sym 2 g x 1 1) (hx : P.Sym 2 ξ x 1 1) (hh : P.Sym 2 h x 1 w) :
    P.Sym 2 (fun y => Raw.symC (g y) (ξ y) (h y)) x 1 w := by
  polyest [hg, hx, hh]

example (K : Scale) (g : ℋ (Ten ℝ)) (p : ℋ (Four (Ten ℝ))) (a : ℋ (Aux ℝ)) (s : ℝ)
    (hg : K.Bd 0 g) (hp : K.Bd s p) (ha : K.Bd s a) :
    K.Bd s (Raw.eFirst g g p a (Pi.single 0 (Pi.single s(0, 0) 1))) := by
  polyest [hg, hp, ha]

example (P : Gauge) (g : ℋ (Ten ℝ)) (p : ℋ (Four (Ten ℝ))) (a : ℋ (Aux ℝ)) (s : ℋ ℝ)
    (hg : P.Dom g 1) (hp : P.Dom p s) (ha : P.Dom a s) :
    P.Dom (Raw.eFirst g g p a p) (s ^ 2) := by
  polyest [hg, hp, ha] at s

example (K : Scale) (e : ℋ (Basis2 ℂ)) (h : ℋ (Ten ℂ)) (s : ℝ)
    (he : K.Bd s e) (hh : K.Bd s h) :
    K.Bd (3*s) (Raw.readTT e h) := by
  polyest [he, hh] at s

example (K : Scale) (x : ℋ (X 4)) (j : ℋ (X 4 → Inp ℝ))
    (u : ℋ TenF) (w : ℝ) (σ : ℝ)
    (hj : ∀ i : IdI, K.Tame x σ (i.weight * w) (fun y => j y i))
    (hu : K.Tame x σ 0 u) :
    K.Tame x σ (2*w) (fun y => (j y).linF (u y) 1 (Inp.mk (Pi.single s(0, 0) 1) 0 0 0)) := by
  polyest [hj, hu] at w

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyEst
