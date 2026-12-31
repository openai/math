module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeDefs
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction.Price
public meta import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction.Price

/-!
# Growth arithmetic for finite standard jets

* Here: `ajprice [hu,hv,...]`.
* `jprice [hu,hv,...]`.

For `JetAt b k ...` (order k syntactically standard)
or `AllJetAt b ...` estimates on expressions built by arithmetic.
E.g., combine bounds using product rules, also in composition with
bounded-cost paths. Like `jgrow` (see `SmoothBranching.Ultra.JGrow`)
but for these finite orders and using the price tactics.
Small examples at end of file.

* Solves `JetAt b k a f x`, or `AllJetAt` by introducing k.
  Pass explicit proof terms: jet estimates for some functions,
  and pricing hints, intermixed. Fully elaborated. Like `linarith only`.
* Infers the jet bound for the function **bottom up**.
  No backtracking: if there's a jet hint for that function at the
  right point, use it (first match); else try to combine by rules.
* Uses `aprice` (`price` in case of `jprice`) for comparison obligations.
  E.g. does the final bound fit? Nondegeneracy for an inverse?
  Also to allow jet hints at higher order or with a stricter budget.
  Pass explicit pricing hints; these can include e.g. the value bound
  from a jet (`hu.val`) if needed.

Matching jets:
* Jet hints and goals should be `JetAt` or `AllJetAt`, possibly
  through short chains of definitions (exposed, just unfold heads).
  Stick to natural syntax for operations, standard instances as
  usual. As in `price`, a standard quantity should *look* standard
  (not mentioning the index).
* Matches functions and points by definitional equality at instances
  transparency (after βζ-reduction and unfolding `Function.comp`).
  Prefer identical spelling, manually unfolding things as needed.
* Optional syntax `ajprice [hu,...] via [hx,...]` (similarly `jprice`)
  also allows matching a point via given proofs like
  `hx : Ev (x = y)`. Either orientation; no chains.

Rules:
* If constant w.r.t. differentiation variable (even a compound
  expression), stop here and pay its norm (so if it isn't syntactically
  standard, give `price` a hint to bound this, especially in the vector
  case). Optimization: standard constants charged at 1 (even if they
  might vanish!), except literal 0 at 0. For more control, provide
  manual jet hints as always. The identity costs 1 + norm of basepoint
  (1 at a standard point).
* Linear / bilinear ops: +, -, • (real), pairs, projections,
  CLM application, sp, tx; * (real and matrix product); dot product,
  transpose, trace, mulVec, vecMul, vecMulVec. Real division
  (as multiplication by inverse). Standard natural powers (real).
  `bil` and `pull` by unfolding.
* `rad` and `dir`, if radius eventually positive and input jet cost ≲
  this radius (budget b). Likewise for inverse or log (eventual nonzero)
  or square root (eventual positive), input cost ≲ input value.
  Exp if input cost ≲ 1. See bare lemmas for precise costs.
* Falls back to application at a standard argument (coordinates of
  vectors, matrices; also submatrix supported); or to composition when
  outer function given as jet hint at right point and inner has cost ≲ 1.
  Also tries some pointwise binary operations applied once.

Don't overburden it (large formulas or price problems);
intermediate estimates are also helpful for readability.
Watch out especially for exponential reductions or expensive
definitional equality tests.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JPrice

open scoped Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

sb_fix_matrix

@[expose] public section

open scoped Auction

open Filter
open scoped Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

/-- Combine two jet costs additively. -/
def Merge (a b c : Hy ℝ) : Prop := a ≲ c ∧ b ≲ c

/-- Combine two jet costs multiplicatively. -/
def Times (a b c : Hy ℝ) : Prop := a * b ≲ c

section
variable (a b : Hy ℝ)

theorem merge (a b : Hy ℝ) : Merge a b (|a| + |b|) := by
  change a ≲ |a| + |b| ∧ b ≲ |a| + |b|
  aprice []

theorem merge_same : Merge a a a := ⟨.rfl, .rfl⟩
theorem merge_zero : Merge a 0 a := ⟨.rfl, .zero⟩
theorem zero_merge : Merge 0 a a := ⟨.zero, .rfl⟩

theorem times : Times a b (a * b) := Bound.rfl
theorem times_zero : Times a 0 0 := by unfold Times; simpa only [mul_zero] using (Bound.refl 0)
theorem zero_times : Times 0 a 0 := by unfold Times; simpa only [zero_mul] using (Bound.refl 0)
theorem times_one : Times a 1 a := by unfold Times; simpa only [mul_one] using (Bound.refl a)
theorem one_times : Times 1 a a := by unfold Times; simpa only [one_mul] using (Bound.refl a)
end

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

section
variable (b : Budget) (k : ℕ) (x : Hy E)

theorem const (c : Hy F) : JetAt b k ‖c‖ (fun _ => c) x := .const .rfl
theorem constReal (c : Hy ℝ) : JetAt b k c (fun _ => c) x := .const (by aprice [])
theorem stdConst (c : F) : JetAt b k 1 (fun _ => c) x := .const (.const _)
theorem zeroConst (c : F) (h : c = 0) : JetAt b k 0 (fun _ => c) x := h ▸ JetAt.zero

theorem var : JetAt b k (1 + ‖x‖) (fun y => y) x :=
  .of_clm (L := ContinuousLinearMap.id ℝ E) (by aprice []) (by simp; aprice [])

theorem stdVar (x : E) : JetAt b k 1 (fun y => y) x := .id (.const _)
end

variable {b : Budget} {k : ℕ} {A B C : Hy ℝ} {x : Hy E}

section
variable {f g : Hy (E → F)}

theorem add (hf : JetAt b k A f x) (hg : JetAt b k B g x) (m : Merge A B C) :
    JetAt b k C (fun y => f y + g y) x :=
  (hf.mono (b.of_bound m.1)).add (hg.mono (b.of_bound m.2))

theorem sub (hf : JetAt b k A f x) (hg : JetAt b k B g x) (m : Merge A B C) :
    JetAt b k C (fun y => f y - g y) x :=
  (hf.mono (b.of_bound m.1)).sub (hg.mono (b.of_bound m.2))

theorem pair {g : Hy (E → G)}
    (hf : JetAt b k A f x) (hg : JetAt b k B g x) (m : Merge A B C) :
    JetAt b k C (fun y => (f y, g y)) x :=
  (hf.mono (b.of_bound m.1)).prodMk (hg.mono (b.of_bound m.2))

theorem clm {f : Hy (E → F →L[ℝ] G)}
    (hf : JetAt b k A f x) (hg : JetAt b k B g x) (m : Times A B C) :
    JetAt b k C (fun y => f y (g y)) x :=
  (hf.clm_apply hg (.const k)).mono (b.of_bound m)

theorem mul {f g : Hy (E → ℝ)}
    (hf : JetAt b k A f x) (hg : JetAt b k B g x) (m : Times A B C) :
    JetAt b k C (fun y => f y * g y) x :=
  (hf.mul hg (.const k)).mono (b.of_bound m)

theorem pow {f : Hy (E → ℝ)} (hf : JetAt b k A f x) (n : ℕ) :
    JetAt b k (A ^ n) (fun y => (f y) ^ n) x := by
  induction n with
  | zero => simp only [pow_zero]; exact .const (.const _)
  | succ n ih => simp only [pow_succ]; exact ih.mul hf (.const k)

theorem smul {f : Hy (E → ℝ)}
    (hf : JetAt b k A f x) (hg : JetAt b k B g x) (m : Times A B C) :
    JetAt b k C (fun y => f y • g y) x :=
  (hf.smul hg (.const k)).mono (b.of_bound m)
end

section
variable {n : ℕ}

theorem mkTx {f : Hy (E → ℝ)} {g : Hy (E → V n)}
    (hf : JetAt b k A f x) (hg : JetAt b k B g x) (m : Merge A B C) :
    JetAt b k C (fun y => tx (f y) (g y)) x :=
  (pair hf hg m).map (txCLE n).toContinuousLinearMap

theorem space {f : Hy (E → V (n + 1))} (hf : JetAt b k A f x) :
    JetAt b k A (fun y => sp (f y)) x :=
  hf.map (spCLM n)
end

section
variable {m n l : Type*} [Fintype m] [Fintype n] [Fintype l]

theorem row {f : Hy (E → Matrix m n ℝ)}
    (hf : JetAt b k A f x) (i : m) :
    JetAt b k A (fun y => f y i) x :=
  JetAt.apply (W := fun _ : m => n → ℝ) hf i

theorem mat {f : Hy (E → Matrix m n ℝ)}
    (h : ∀ (i : m) (j : n), JetAt b k A (fun y => f y i j) x) :
    JetAt b k A f x :=
  JetAt.pi (W := fun _ : m => n → ℝ) fun i => JetAt.pi (h i)

theorem dot {f g : Hy (E → m → ℝ)}
    (hf : JetAt b k A f x) (hg : JetAt b k B g x) (p : Times A B C) :
    JetAt b k C (fun y => f y ⬝ᵥ g y) x :=
  .sum (f := fun i y => f y i * g y i) fun i _ => mul (hf.apply i) (hg.apply i) p

theorem outer {f : Hy (E → m → ℝ)} {g : Hy (E → n → ℝ)}
    (hf : JetAt b k A f x) (hg : JetAt b k B g x) (p : Times A B C) :
    JetAt b k C (fun y => Matrix.vecMulVec (f y) (g y)) x :=
  mat fun i j => mul (hf.apply i) (hg.apply j) p

theorem mVec {f : Hy (E → Matrix m n ℝ)} {g : Hy (E → n → ℝ)}
    (hf : JetAt b k A f x) (hg : JetAt b k B g x) (p : Times A B C) :
    JetAt b k C (fun y => f y *ᵥ g y) x :=
  .pi fun i => dot (row hf i) hg p

theorem vecM {f : Hy (E → m → ℝ)} {g : Hy (E → Matrix m n ℝ)}
    (hf : JetAt b k A f x) (hg : JetAt b k B g x) (p : Times A B C) :
    JetAt b k C (fun y => f y ᵥ* g y) x :=
  .pi fun j => dot hf (.pi fun i => (row hg i).apply j) p

theorem mm {f : Hy (E → Matrix m n ℝ)} {g : Hy (E → Matrix n l ℝ)}
    (hf : JetAt b k A f x) (hg : JetAt b k B g x) (p : Times A B C) :
    JetAt b k C (fun y => f y * g y) x :=
  mat fun i j => dot (row hf i) (.pi fun h => (row hg h).apply j) p

theorem submatrix {i j : Type*} [Fintype i] [Fintype j]
    {f : Hy (E → Matrix m n ℝ)} (hf : JetAt b k A f x) (r : i → m) (c : j → n) :
    JetAt b k A (fun y => (f y).submatrix r c) x :=
  mat fun a b => (row hf (r a)).apply (c b)

theorem transpose {f : Hy (E → Matrix m n ℝ)}
    (hf : JetAt b k A f x) :
    JetAt b k A (fun y => (f y)ᵀ) x :=
  mat fun i j => (row hf j).apply i

theorem tr {f : Hy (E → Matrix m m ℝ)} (hf : JetAt b k A f x) :
    JetAt b k A (fun y => (f y).trace) x :=
  .sum (f := fun i y => f y i i) fun i _ => (row hf i).apply i
end

section
variable {f : Hy (E → ℝ)}

private def AroundOne (g : ℝ → ℝ) (k : ℕ) := ContDiffAt ℝ k g 1

private theorem normalized (hf : JetAt b k A f x)
    (h : Ev (f x ≠ 0) ∧ A ≲[b] f x) {g : ℝ → ℝ} (hg : AroundOne g k) :
    JetAt b k 1 (fun y => g (f y * (f x)⁻¹)) x := by
  have hc : JetAt b k (f x)⁻¹ (fun _ => (f x)⁻¹) x := .const (by aprice [])
  have hf' : JetAt b k 1 (fun y => f y * (f x)⁻¹) x :=
    (hf.mul hc (.const k)).mono (by aprice [h])
  exact hf'.comp_left (.of_compact isCompact_singleton
    (by rintro _ rfl; exact hg) (h.1.mono fun h => mul_inv_cancel₀ h)) (.const k)

theorem inv (hf : JetAt b k A f x)
    (h : Ev (f x ≠ 0) ∧ A ≲[b] f x) :
    JetAt b k A⁻¹ (fun y => (f y)⁻¹) x := by
  have hc : JetAt b k A⁻¹ (fun _ => (f x)⁻¹) x := .const (by aprice [h, hf.val])
  have hi := normalized hf h (g := (·⁻¹)) (contDiffAt_inv ℝ one_ne_zero)
  refine (mul hi hc (one_times _)).congr ?_
  exact h.1.mono fun h => Eventually.of_forall (by
    intro; simp only [mul_inv, inv_inv, mul_assoc, mul_inv_cancel₀ h, mul_one])

theorem sqrt (hf : JetAt b k A f x)
    (h : Ev (0 < f x) ∧ A ≲[b] f x) :
    JetAt b k (Real.sqrt |A|) (fun y => Real.sqrt (f y)) x := by
  have hc : JetAt b k (Real.sqrt |A|) (fun _ => Real.sqrt (f x)) x :=
    .const (by aprice [h, hf.val])
  have hi := normalized hf ⟨h.1.mono fun h => h.ne', h.2⟩ (g := Real.sqrt)
    (Real.contDiffAt_sqrt one_ne_zero)
  refine (mul hi hc (one_times _)).congr ?_
  exact h.1.mono fun h => Eventually.of_forall (by
    intro; dsimp only; rw [← Real.sqrt_mul' _ h.le, inv_mul_cancel_right₀ h.ne'])

theorem log (hf : JetAt b k A f x)
    (h : Ev (f x ≠ 0) ∧ A ≲[b] f x) :
    JetAt b k (1 + |Real.log (f x)|) (fun y => Real.log (f y)) x := by
  have hi := normalized hf h (g := Real.log) (Real.contDiffAt_log.mpr one_ne_zero)
  have hc : JetAt b k (1 + |Real.log (f x)|) (fun _ => Real.log (f x)) x :=
    .const (by aprice [])
  refine ((hi.mono (by aprice [])).add hc).congr ?_
  exact h.1.mp (hf.cd.mono fun hx h =>
    (hx.continuousAt.eventually (eventually_ne_nhds h)).mono fun y hy => by
      dsimp only
      rw [Real.log_mul hy (inv_ne_zero h), Real.log_inv, ← sub_eq_add_neg, sub_add_cancel])

theorem exp (hf : JetAt b k A f x) (h : A ≲[b] 1) :
    JetAt b k (Real.exp (f x)) (fun y => Real.exp (f y)) x := by
  have ha : JetAt b k 1 (fun y => f y - f x) x :=
    (hf.sub (.const hf.val)).mono h
  have he : JetAt b k 1 (fun y => Real.exp (f y - f x)) x :=
    ha.comp_left (.of_compact (isCompact_singleton (x := (0 : ℝ)))
      (fun _ _ => Real.contDiff_exp.contDiffAt) (.of_forall (sub_self _))) (.const k)
  have hc : JetAt b k (Real.exp (f x)) (fun _ => Real.exp (f x)) x :=
    .const (by aprice [])
  exact (mul he hc (one_times _)).congr
    (.of_forall (Eventually.of_forall fun y => by dsimp only; rw [← Real.exp_add, sub_add_cancel]))
end

section
variable {n : ℕ} {f : Hy (E → V n)}

theorem radJet (hf : JetAt b k A f x)
    (h : Ev (0 < rad (f x)) ∧ A ≲[b] rad (f x)) :
    JetAt b k A (fun y => rad (f y)) x := by
  have he : Ev (rad (f x)^2 = f x ⬝ᵥ f x) := .of_forall (rad_sq _)
  have hr := sqrt (dot hf hf (times _ _)) (by aprice [h, he])
  exact hr.mono (by aprice [])

theorem dirJet (hf : JetAt b k A f x)
    (h : Ev (0 < rad (f x)) ∧ A ≲[b] rad (f x)) :
    JetAt b k 1 (fun y => dir (f y)) x := by
  have hi := inv (radJet hf h) ⟨h.1.mono fun h => h.ne', h.2⟩
  exact (smul hi hf (times _ _)).mono (by aprice [])
end

theorem adjust {f : Hy (E → F)} (a : Hy ℝ) (p : JetAt b k A f x)
    (h : A ≲[b] a) : JetAt b k a f x :=
  p.mono h

theorem lower {f : Hy (E → F)} {n : Hy ℕ} (k : ℕ) (p : JetAt b n A f x) (h : Ev (k ≤ n)) :
    JetAt b k A f x :=
  p.of_le h

-- Ascribe the function and point so a price obligation uses that spelling.

theorem retype (f : Hy (E → F)) (x : Hy E) (p : JetAt b k A f x) : JetAt b k A f x := p

theorem compose {f : Hy (E → F)} {g : Hy (F → G)}
    (pf : JetAt b k 1 f x) (pg : JetAt b k A g (f x)) :
    JetAt b k A (fun y => g (f y)) x :=
  pf.comp_left pg (.const k)

theorem shift {f : Hy (E → F)} (y : Hy E) (p : JetAt b k A f x)
    (h : Ev (x = y)) : JetAt b k A f y :=
  p.congr_point h

theorem shift' {f : Hy (E → F)} (y : Hy E) (p : JetAt b k A f x)
    (h : Ev (y = x)) : JetAt b k A f y :=
  p.congr_point (h.mono fun g => g.symm)

end

meta section

open Lean Meta

/-- beta-zeta head step -/
def step (e : Expr) : Option Expr :=
  match e.getAppFn with
  | .letE _ _ v b _ => some (mkAppN (b.instantiate1 v) e.getAppArgs)
  | .mdata _ b => some (mkAppN b e.getAppArgs)
  | .lam .. => if e.isApp then some e.headBeta else none
  | _ => none

partial def head (e : Expr) : CoreM Expr :=
  if let some b := step e then withIncRecDepth (head b)
  else pure e

def normExpr (e : Expr) : CoreM Expr :=
  Core.transform e (post := fun e => do
    if e.isAppOf ``Function.comp then
      if let some b ← delta? e then return .visit b
    return if let some b := step e then .visit b else .done e)

def wrap (e : Expr) := mkLambda `i .instImplicit (mkConst ``UIdx) e

def run (e : Expr) : CoreM Expr := head (mkApp e (.bvar 0))

def fit (a b : Expr) : MetaM Bool :=
  withImplicit (isDefEqGuarded a b)

/-! Read goal and hints -/

structure Target where
  domain : Expr
  codomain : Expr
  budget : Expr
  order : Option Expr
  scale : Expr
  f : Expr
  x : Expr

-- Normalize the function and point for matching jets.

def Target.normalize (t : Target) : CoreM Target := do
  return { t with f := ← normExpr t.f, x := ← normExpr t.x }

def parse? (prop : Expr) : CoreM (Option Target) := do
  let mut p := prop
  for _ in [:5] do
    let p₀ ← head p
    match_expr (meta := false) p₀ with
    | JetAt d r _ _ _ _ b k a f x => return some ⟨d, r, b, k, a, f, x⟩
    | AllJetAt d r _ _ _ _ b a f x => return some ⟨d, r, b, none, a, f, x⟩
    | _ =>
      let some q ← delta? p₀ | return none
      p := q
  return none

/-- Parse a jet proof. -/
def read (proof : Expr) : MetaM Target := do
  let type ← inferType proof
  let some t ← parse? type | throwError "expected JetAt at {type}"
  return t

structure SamePoint where
  lhs : Expr
  rhs : Expr
  proof : Expr

def readPoint (e : Expr) : MetaM SamePoint := do
  let type ← head (← inferType e)
  if type.isAppOfArity ``Ev 1 then
    match_expr (meta := false) ← run type.appArg! with
    | Eq _ x y => return ⟨wrap (← normExpr x), wrap (← normExpr y), e⟩
    | _ => pure ()
  throwError "expected Ev of equality: {e}"

structure Query where
  target : Target
  k : Expr  -- standard order
  options : Auction.Options
  jets : Array (Target × Expr) := #[]
  hints : Array Expr := #[]
  points : Array SamePoint

def Query.fn (c : Query) (body : Expr) :=
  wrap (mkLambda `y .default c.target.domain body)

structure Cache where
  price : Std.HashMap Expr Expr := {}
  visit : Std.HashMap Expr Expr := {}

abbrev M := StateRefT Cache MetaM

/-! Comparison obligations -/

def solve (c : Query) (prop : Expr) : M Expr := do
  let t ← normExpr prop
  if let some p := (← get).price[t]? then return p
  let p ← try Auction.prove t c.hints c.options
    catch ex => throwError "price obligation {t}\n{ex.toMessageData}"
  modify fun s => {s with price := s.price.insert t p}
  return p

def side (c : Query) (pf : Expr) : M Expr := do
  let .forallE _ d _ _ ← inferType pf | throwError "expected side condition"
  return mkApp pf (← solve c d)

def resize (c : Query) (p a : Expr) : M Expr := do
  if ← fit (← read p).scale a then return p
  side c (← mkAppM ``adjust #[a, p])

/-! Use known jets -/

def adapt (c : Query) (t : Target) (pf : Expr) : M Expr := do
  let mut p := pf
  if let some k := t.order then
    unless ← fit k (wrap c.k) do
      p ← side c (← mkAppM ``lower #[c.k, p])
  else
    p := mkApp p c.k
  let b := c.target.budget
  unless ← fit t.budget b do
    let h ← if ← fit t.budget (mkConst ``Budget.base) then
        pure (mkApp (mkConst ``Budget.base_le) b)
      else solve c (← mkLe t.budget b)
    p ← mkAppM ``JetAt.mono_budget #[p, h]
  return p

def known? (c : Query) (f x : Expr) : M (Option Expr) := do
  for (t, p) in c.jets do
    if ← fit t.f f then
      if ← fit t.x x then return some (← adapt c t p)
      for h in c.points do
        if (← fit t.x h.lhs) && (← fit x h.rhs) then
          return some (← mkAppM ``shift #[x, ← adapt c t p, h.proof])
        if (← fit t.x h.rhs) && (← fit x h.lhs) then
          return some (← mkAppM ``shift' #[x, ← adapt c t p, h.proof])
  return none

/-! Operation rules -/

def literal? (e : Expr) : Option Nat := do
  match_expr (meta := false) e with
  | OfNat.ofNat _ n _ => n.rawNatLit?
  | _ => none

/-- Additive (or multiplicative) combination proof,
simplifying in cases to keep price obligations smaller. -/
def combine (a b : Expr) (additive : Bool) : CoreM Expr := do
  let xa ← run a
  let xb ← run b
  let ma := literal? xa
  let mb := literal? xb
  return if additive then
    if xa == xb then mkApp (mkConst ``merge_same) a
    else if ma == some 0 then mkApp (mkConst ``zero_merge) b
    else if mb == some 0 then mkApp (mkConst ``merge_zero) a
    else mkApp2 (mkConst ``merge) a b
  else
    if ma == some 0 then mkApp (mkConst ``zero_times) b
    else if mb == some 0 then mkApp (mkConst ``times_zero) a
    else if ma == some 1 then mkApp (mkConst ``one_times) b
    else if mb == some 1 then mkApp (mkConst ``times_one) a
    else mkApp2 (mkConst ``times) a b

def isMat (type : Expr) : CoreM Bool := do
  let mut t ← head type
  for _ in [:4] do
    if t.isAppOf ``Mat || t.isAppOf ``Matrix then return true
    let some s ← delta? t | return false
    t ← head s
  return false

def binary (rule : Name) (additive : Bool) (p q : Expr) : MetaM Expr := do
  let t ← read p
  let proof ← combine t.scale (← read q).scale additive
  let rule := if rule == ``mul && (← isMat t.codomain) then ``mm else rule
  mkAppM rule #[p, q, proof]

def coord (p i : Expr) : MetaM Expr := do
  let rule := if ← isMat (← read p).codomain then ``row else ``JetAt.apply
  mkAppM rule #[p, i]

def variableJet (c : Query) : MetaM Expr := do
  let x := c.target.x
  let y ← run x
  if y.hasLooseBVars then mkAppM ``var #[c.target.budget, c.k, x]
  else mkAppM ``stdVar #[c.target.budget, c.k, y]

def constantJet (c : Query) (e : Expr) : MetaM Expr := do
  let args := #[c.target.budget, c.k, c.target.x]
  if e.hasLooseBVars then
    let a := wrap (e.lowerLooseBVars 1 1)
    let rule := if (← inferType a).bindingBody!.isConstOf ``Real then ``constReal else ``const
    mkAppM rule (args.push a)
  else if literal? e == some 0 then
    mkAppM ``zeroConst ((args.push e).push (← mkEqRefl e))
  else mkAppM ``stdConst (args.push e)

inductive Action where
  | unary (rule : Name)
  | side (rule : Name)
  | add (rule : Name)
  | mul (rule : Name)

def ops : Array (Name × Nat × Action) := #[
  (``HAdd.hAdd, 6, .add ``add),
  (``HSub.hSub, 6, .add ``sub),
  (``Neg.neg, 3, .unary ``JetAt.neg),
  (``HMul.hMul, 6, .mul ``mul),
  (``HSMul.hSMul, 6, .mul ``smul),
  (``Inv.inv, 3, .side ``inv),
  (``Real.sqrt, 1, .side ``sqrt),
  (``Real.exp, 1, .side ``exp),
  (``Real.log, 1, .side ``log),
  (``Prod.mk, 4, .add ``pair),
  (``Prod.fst, 3, .unary ``JetAt.fst),
  (``Prod.snd, 3, .unary ``JetAt.snd),
  (``DFunLike.coe, 6, .mul ``clm),
  (``dotProduct, 7, .mul ``dot),
  (``Matrix.vecMulVec, 6, .mul ``outer),
  (``Matrix.mulVec, 7, .mul ``mVec),
  (``Matrix.vecMul, 7, .mul ``vecM),
  (``Matrix.transpose, 4, .unary ``transpose),
  (``Matrix.trace, 5, .unary ``tr),
  (``sp, 2, .unary ``space),
  (``tx, 3, .add ``mkTx),
  (``rad, 2, .side ``radJet),
  (``dir, 2, .side ``dirJet)]

def realInverse (e : Expr) : MetaM Expr := do
  let f ← withLocalDeclD `x (mkConst ``Real) fun x => do
    let app ← mkAppM ``Inv.inv #[x]
    mkLambdaFVars #[x] app
  return mkApp f e

/-! Recursion on the function expression -/

def extra (c : Query) (visit : Expr → M Expr) (g f : Expr) : M Expr := do
  -- Application at fixed index
  unless f.hasLooseBVars do return ← coord (← visit g) f
  -- Composition with known jet
  unless g.hasLooseBVar 0 do
    let x := f.instantiate1 (mkApp c.target.x (.bvar 0))
    if let some p ← known? c (wrap (g.lowerLooseBVars 1 1)) (wrap x) then
      let one := wrap (← mkNumeral (mkConst ``Real) 1)
      let q ← resize c (← visit f) one
      return ← mkAppM ``compose #[q, p]
  -- Pointwise +/- applied at one argument
  match_expr (meta := false) g with
  | HAdd.hAdd a b d _ l r =>
    if a == d && b == d then return ← plus ``add l r
  | HSub.hSub a b d _ l r =>
    if a == d && b == d then return ← plus ``sub l r
  | HMul.hMul a b d _ l r =>
    if a == d && b == d then
      return ← binary ``mul false (← visit (mkApp l f)) (← visit (mkApp r f))
  | HSMul.hSMul a b d _ l r =>
    if a.isConstOf ``Real && b == d then
      return ← binary ``smul false (← visit l) (← visit (mkApp r f))
  | Neg.neg _ _ l =>
    return ← mkAppM ``JetAt.neg #[← visit (mkApp l f)]
  | _ => pure ()
  throwError "need jet for {c.fn (mkApp g f)}"
where
  plus (rule : Name) (l r : Expr) : M Expr := do
    binary rule true (← visit (mkApp l f)) (← visit (mkApp r f))

def visitOne (c : Query) (visit : Expr → M Expr) (e : Expr) : M Expr := do
  if let some p ← known? c (c.fn e) c.target.x then return p
  unless e.hasLooseBVar 0 do return ← constantJet c e
  if e.isBVar then return ← variableJet c
  let .app g f := e | throwError "need jet for {c.fn e}"
  if let some (_, _, act) := ops.find? (fun (n, r, _) => e.isAppOfArity n r) then
    match act with
    | .unary rule => return ← mkAppM rule #[← visit f]
    | .side rule =>
      let p ← mkAppM ``retype #[c.fn f, c.target.x, ← visit f]
      return ← side c (← mkAppM rule #[p])
    | .add rule => return ← binary rule true (← visit g.appArg!) (← visit f)
    | .mul rule => return ← binary rule false (← visit g.appArg!) (← visit f)
  match_expr (meta := false) e with
  | Matrix.submatrix _ _ _ _ _ a r s =>
    unless r.hasLooseBVars || s.hasLooseBVars do
      return ← mkAppM ``submatrix #[← visit a, r, s]
  | HPow.hPow _ _ _ _ x n =>
    if n.hasLooseBVars then throwError "expected standard exponent"
    return ← mkAppM ``pow #[← visit x, n]
  | HDiv.hDiv _ β _ _ x y =>
    if β.isConstOf ``Real then
      return ← binary ``mul false (← visit x) (← visit (← realInverse y))
  | _ => pure ()
  if e.isAppOfArity ``bil 4 || e.isAppOfArity ``id 2 || e.isAppOfArity ``pull 4 then
    if let some r ← delta? e then return ← visit r
  extra c visit g f

partial def visit (c : Query) (expr : Expr) : M Expr := withIncRecDepth do
  checkSystem "jprice"
  let e ← head expr
  if let some p := (← get).visit[e]? then return p
  let p ← visitOne c (visit c) e
  modify fun s => {s with visit := s.visit.insert e p}
  return p

/-! Solver -/

def solveAt (c : Query) : M Expr := do
  let body ← head (mkApp2 c.target.f (.bvar 1) (.bvar 0))
  resize c (← visit c body) c.target.scale

/-- `goal` a JetAt or AllJetAt proposition, `hs` hint proofs,
`eqs` proofs of Ev of point equality. Fully elaborated. -/
public def prove (goal : Expr) (hs eqs : Array Expr) (options : Auction.Options) :
    MetaM Expr := do
  let some target ← parse? goal | throwError "expected JetAt or AllJetAt at {goal}"
  let target ← target.normalize
  let points ← eqs.mapM readPoint
  let runAt (k : Expr) : MetaM Expr := do
    let mut c : Query := {target, k, options, points}
    for h in hs do
      let t ← instantiateMVars (← inferType h)
      unless ← isProp t do throwError "expected proof at {h}"
      if let some j ← parse? t then
        c := {c with jets := c.jets.push (← j.normalize, h)}
      else
        -- Use reduced spelling consistently in the arithmetic obligations.
        let t' ← normExpr t
        let h' := if t == t' then h else mkExpectedTypeHintCore h t' .zero
        c := {c with hints := c.hints.push h'}
    (solveAt c).run' {}
  let p ←
    if let some k := target.order then
      let n ← normExpr (← run k)
      if n.hasLooseBVars then throwError "expected standard order at {k}"
      runAt n
    else
      withLocalDeclD `k (mkConst ``Nat) fun k => do mkLambdaFVars #[k] (← runAt k)
  let type ← inferType p
  unless ← isDefEq type goal do throwError "jet mismatch: got {type} instead of {goal}"
  return p

open Elab Tactic

public def evalWith (options : Auction.Options) (hs eqs : Array Term) : TacticM Unit :=
  closeMainGoalUsing `ajprice fun goal _ => do
    let hs ← hs.mapM fun h => elabTerm h none
    let eqs ← eqs.mapM fun e => elabTerm e none
    withNewMCtxDepth do
      prove (← instantiateMVars goal) (← hs.mapM instantiateMVars)
        (← eqs.mapM instantiateMVars) options

/-- Arithmetic for standard-order jet estimates. See module doc. -/
scoped syntax &"ajprice" ppSpace "[" term,* "]" (&" via " "[" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| ajprice [$hs,*] $[via [$eqs,*]]?) =>
    evalWith {} hs.getElems ((eqs.map (·.getElems)).getD #[])

end

section

open SmoothBranching SmoothBranching.Ultra
open scoped Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

variable {b : Budget} {k : ℕ} {a : Hy ℝ} {u v : Hy (ℝ → ℝ)}

example (n : ℕ) (hu : JetAt b (k + 1) a u 0) (hv : AllJetAt b a v 0) :
    JetAt b k (a ^ n) (fun y => ((u - v) y + (-v) y) ^ n) 0 := by
  ajprice [hu, hv]

example (hu : AllJetAt b a u 0) (h : Ev (u 0 ≠ 0)) (h' : a ≲[b] u 0) :
    AllJetAt b a⁻¹ (fun y => 2 / u y) 0 := by
  ajprice [hu, h, h']

example (hu : JetAt b k 1 u 0) (hv : JetAt b k a v 0) (h : Ev (u 0 = 0)) :
    JetAt b k a (v ∘ u) 0 := by
  ajprice [hu, hv] via [h]

example {F : Hy (V 4 → Mat 4 4)} (h : JetAt b k a F 0) :
    JetAt b k a (fun y => y ᵥ* F y + (F y) *ᵥ y) 0 := by
  ajprice [h]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JPrice
