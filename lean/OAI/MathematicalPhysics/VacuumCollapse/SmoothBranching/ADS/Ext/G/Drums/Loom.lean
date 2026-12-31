module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.DrumsAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory

/-!
# Ring and filtrations for the Drums calculation

We work over a commutative ring of scalar fields, with commuting
coordinate derivatives. This way we can do tensor calculations over
that ring (as well as at individual points); the differentiation laws
are unconditional, and we needn't deal with equality of germs.
Each calculation can choose a `Site` (any family of discs) for
its field domain. Fields are holomorphic in the sense of the
zoom calculus, on each disc.

We include tools for our filtrations: nonnegative weights,
ideals of errors with weights attached, and the wall filtration
(minus the vanishing order). A small tactic `billing` calculates
costs. We also include the bookkeeping for extracting the wave
coefficients from cost calculations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Drums

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Cal
open scoped Matrix

/-! ## Field site -/

section Ring
variable [Zoom]

/-- A family of discs -/
structure Site where
  Obj : Type
  center : Obj → KV 4
  width : Obj → ℝ

namespace Site

open Filter

variable (S : Site)

def discAt (o : S.Obj) : Set (KV 4) := disc (S.width o) (S.center o)

structure Point where
  obj : S.Obj
  x : KV 4
  mem : x ∈ S.discAt obj

/-- Holomorphic scalar fields on this family -/
def sections : Subalgebra ℚ (S.Point → K) where
  carrier := {u | ∀ o, ∃ f, Hol f (S.discAt o) ∧ ∀ x hx, u ⟨o,x,hx⟩ = f x}
  algebraMap_mem' q _ := ⟨fun _ => algebraMap ℚ K q, .const _, fun _ _ => rfl⟩
  add_mem' hu hv o :=
    let ⟨_, hf, ef⟩ := hu o
    let ⟨_, hg, eg⟩ := hv o
    ⟨_, hf.add hg, fun x hx => congrArg₂ (· + ·) (ef x hx) (eg x hx)⟩
  mul_mem' hu hv o :=
    let ⟨_, hf, ef⟩ := hu o
    let ⟨_, hg, eg⟩ := hv o
    ⟨_, hf.mul hg, fun x hx => congrArg₂ (· * ·) (ef x hx) (eg x hx)⟩

-- Package the algebra as a black box so tactic proofs over it needn't
-- compute in a subtype or reduce the private implementation of K.

structure Model where
  carrier : Type
  [ring : CommRing carrier]
  [algebra : Algebra ℚ carrier]
  iso : carrier ≃ₐ[ℚ] S.sections

opaque model : Model S :=
  { carrier := S.sections
    iso := AlgEquiv.refl }

def R : Type := S.model.carrier

instance : CommRing S.R := S.model.ring

instance : Algebra ℚ S.R := S.model.algebra

def iso : S.R ≃ₐ[ℚ] S.sections := S.model.iso

def lift (f : S.Obj → KV 4 → K) (h : ∀ o, Hol (f o) (S.discAt o)) : S.R :=
  S.iso.symm ⟨fun p => f p.obj p.x, fun o => ⟨_, h o, fun _ _ => rfl⟩⟩

variable {S}

def Point.ev (p : S.Point) : S.R →ₐ[ℚ] K :=
  (Pi.evalAlgHom ℚ (fun _ : S.Point => K) p).comp
    (S.sections.val.comp S.iso.toAlgHom)

theorem ev_lift (p : S.Point) (f h) : p.ev (S.lift f h) = f p.obj p.x := by
  change (S.iso (S.lift f h)).val p = _
  rw [lift, AlgEquiv.apply_symm_apply]

variable {o : S.Obj}

theorem ext {u v : S.R} (h : ∀ p : S.Point, p.ev u = p.ev v) : u = v :=
  S.iso.injective (Subtype.ext (funext h))

/-- Field u represents f on one of the discs. -/
def Rep (o : S.Obj) (u : S.R) (f : KV 4 → K) : Prop :=
  ∀ ⦃x⦄ (hx : x ∈ S.discAt o), (Point.mk o x hx).ev u = f x

theorem rep_lift (o : S.Obj) (f h) : Rep o (S.lift f h) (f o) :=
  fun _ _ => ev_lift ..

def R.raw (u : S.R) (o : S.Obj) : KV 4 → K :=
  ((S.iso u).2 o).choose

theorem R.hol (u : S.R) (o) : Hol (u.raw o) (S.discAt o) :=
  ((S.iso u).2 o).choose_spec.1

theorem R.rep (u : S.R) (o) : Rep o u (u.raw o) :=
  ((S.iso u).2 o).choose_spec.2

theorem mem_nhds {x} (hx : x ∈ S.discAt o) : S.discAt o ∈ nhdsZ x := by
  rw [discAt, ← disc_eq hx]
  exact disc_mem_nhdsZ _

theorem holAt_of_hol {A : Type} [Arcs A] {f : KV 4 → A} (h : Hol f (S.discAt o))
    {x} (hx : x ∈ S.discAt o) : HolAt f x := by
  rw [discAt, ← disc_eq hx] at h
  exact ⟨_, h⟩

namespace Rep

variable {u v : S.R} {f g : KV 4 → K} (h : Rep o u f) (k : Rep o v g)

include h

theorem congr (e : (S.discAt o).EqOn f g) : Rep o u g :=
  fun _ hx => (h hx).trans (e hx)

theorem eqOn (k : Rep o u g) : (S.discAt o).EqOn f g :=
  fun _ hx => (h hx).symm.trans (k hx)

theorem hol : Hol f (S.discAt o) := (u.hol o).congr ((u.rep o).eqOn h)

theorem holAt {x} (hx : x ∈ S.discAt o) : HolAt f x := holAt_of_hol h.hol hx

theorem neg : Rep o (-u) (fun x => -f x) :=
  fun _ hx => by rw [map_neg, h hx]

include k

theorem add : Rep o (u+v) (fun x => f x + g x) :=
  fun _ hx => by rw [map_add, h hx, k hx]

theorem sub : Rep o (u-v) (fun x => f x - g x) :=
  fun _ hx => by rw [map_sub, h hx, k hx]

theorem mul : Rep o (u*v) (fun x => f x * g x) :=
  fun _ hx => by rw [map_mul, h hx, k hx]

omit h k

theorem sum {ι : Type} [Fintype ι] {u : ι → S.R} {f : ι → KV 4 → K}
    (h : ∀ i, Rep o (u i) (f i)) : Rep o (∑ i, u i) (fun x => ∑ i, f i x) := by
  intro x hx
  rw [map_sum]
  exact Finset.sum_congr rfl (fun i _ => h i hx)

theorem coeff (q : ℚ) : Rep o (algebraMap ℚ _ q) (fun _ => (q : K)) := by
  intro x hx
  rw [AlgHom.commutes, eq_ratCast]

theorem zero : Rep o 0 (fun _ => 0) := fun _ _ => map_zero _
theorem one : Rep o 1 (fun _ => 1) := fun _ _ => map_one _

end Rep

/-! ### Derivatives -/

variable [ArcTheory]

def diff (i : Fin 4) (u : S.R) : S.R :=
  S.lift (fun o => D i (u.raw o)) (fun o => (u.hol o).hol_difZ_const (.disc ..) _)

theorem Rep.diff {u f} (h : Rep o u f) (i) : Rep o (diff i u) (D i f) :=
  fun _ hx => (ev_lift ..).trans <|
    difZ_congr (((u.rep o).eqOn h).eventuallyEq_of_mem (mem_nhds hx)) _

omit [ArcTheory] in
theorem eq_key {u v : S.R}
    (h : ∀ o, ∃ f, Rep o u f ∧ Rep o v f) : u = v := by
  apply ext
  intro p
  obtain ⟨_, h₁, h₂⟩ := h p.obj
  exact (h₁ p.mem).trans (h₂ p.mem).symm

section
variable (i : Fin 4) (u v : S.R)

theorem diff_coeff (q : ℚ) : diff i (algebraMap ℚ S.R q) = 0 :=
  eq_key fun _ => ⟨_, ((Rep.coeff q).diff i).congr (fun _ _ => (HasDifZ.const _).difZ), .zero⟩

theorem diff_add : diff i (u+v) = diff i u + diff i v :=
  eq_key fun o =>
    let h := u.rep o
    let k := v.rep o
    ⟨_, ((h.add k).diff i).congr (fun _ hx => (h.holAt hx).difZ_add (k.holAt hx) _),
      (h.diff i).add (k.diff i)⟩

theorem diff_mul : diff i (u*v) = diff i u * v + u * diff i v :=
  eq_key fun o =>
    let h := u.rep o
    let k := v.rep o
    ⟨_, ((h.mul k).diff i).congr (fun _ hx => (h.holAt hx).difZ_mul (k.holAt hx) _),
      ((h.diff i).mul k).add (h.mul (k.diff i))⟩

theorem diff_comm [ZoomTheory] (j : Fin 4) :
    diff i (diff j u) = diff j (diff i u) :=
  eq_key fun o =>
    let h := u.rep o
    ⟨_, ((h.diff j).diff i).congr (fun _ hx => Cal.Laws.D_comm (h.holAt hx) _ _),
      (h.diff i).diff j⟩

theorem diff_zero : diff i (0 : S.R) = 0 := by
  simpa only [map_zero] using diff_coeff (S := S) i 0

theorem diff_one : diff i (1 : S.R) = 0 := by
  simpa only [map_one] using diff_coeff (S := S) i 1

theorem diff_ofNat (n : ℕ) [n.AtLeastTwo] : diff i (ofNat(n) : S.R) = 0 := by
  simpa only [map_ofNat] using diff_coeff (S := S) i ofNat(n)

def diffHom : S.R →+ S.R :=
  ⟨⟨diff i, diff_zero i⟩, diff_add i⟩

theorem diff_neg : diff i (-u) = -diff i u := (diffHom i).map_neg u

theorem diff_sub : diff i (u-v) = diff i u - diff i v := (diffHom i).map_sub u v

theorem diff_sum {ι : Type} (s : Finset ι) (f : ι → S.R) :
    diff i (∑ j ∈ s, f j) = ∑ j ∈ s, diff i (f j) := map_sum (diffHom i) _ _

theorem diff_delta {α : Type} [DecidableEq α] (j k : α) :
    diff i (if j = k then (1 : S.R) else 0) = 0 := by
  split
  · exact diff_one i
  · exact diff_zero i

end

theorem rep_diff_linear {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {f : KV 4 → A} (hf : Hol f (S.discAt o)) (L : A →ₗ[K] K)
    {u} (h : Rep o u (fun x => L (f x))) (a) :
    Rep o (diff a u) (fun x => L (D a f x)) :=
  (h.diff a).congr (fun _ hx => (holAt_of_hol hf hx).difZ_linear L _)

variable {ι κ ν : Type} [Finite ι] [Finite κ] [Finite ν]

theorem rep_diff1 (f : KV 4 → ι → K) {u : ι → S.R}
    (h : ∀ i, Rep o (u i) (fun x => f x i)) (a i) :
    Rep o (diff a (u i)) (fun x => D a f x i) :=
  rep_diff_linear (f := f) (fun _ p q i => (h i).hol p q) (LinearMap.proj i) (h i) _

theorem rep_diff2 (f : KV 4 → ι → κ → K) {u : ι → κ → S.R}
    (h : ∀ i j, Rep o (u i j) (fun x => f x i j)) (a i j) :
    Rep o (diff a (u i j)) (fun x => D a f x i j) :=
  rep_diff_linear (f := f) (fun _ p q i j => (h i j).hol p q)
    ⟨⟨fun m => m i j, fun _ _ => rfl⟩, fun _ _ => rfl⟩ (h i j) _

theorem rep_diff3 (f : KV 4 → ι → κ → ν → K) {u : ι → κ → ν → S.R}
    (h : ∀ i j k, Rep o (u i j k) (fun x => f x i j k)) (a i j k) :
    Rep o (diff a (u i j k)) (fun x => D a f x i j k) :=
  rep_diff_linear (f := f) (fun _ p q i j k => (h i j k).hol p q)
    ⟨⟨fun m => m i j k, fun _ _ => rfl⟩, fun _ _ => rfl⟩ (h i j k) _

end Site
end Ring

/-! ## Filtrations -/

section
variable {G R : Type} [AddCommMonoid G] [LinearOrder G] [CommRing R] [Algebra ℚ R]

/-- An additive filtration -/
structure Bill (G R : Type) [AddCommMonoid G] [LinearOrder G] [CommRing R] where
  cost : G → R → Prop
  zero {n} : cost n 0
  add {n u v} : cost n u → cost n v → cost n (u+v)
  neg {n u} : cost n u → cost n (-u)
  mono {n u m} : cost n u → n ≤ m → cost m u

/-- A ring filtration -/
structure Scale (G R : Type) [AddCommMonoid G] [LinearOrder G] [CommRing R] [Algebra ℚ R]
    extends Bill G R where
  mul {n u m v} : cost n u → cost m v → cost (n+m) (u*v)
  rat (q : ℚ) : cost 0 (algebraMap ℚ R q)

/-- A module filtration over a scale -/
structure Claim (s : Scale G R) extends Bill G R where
  mul {n u m v} : s.cost n u → cost m v → cost (n+m) (u*v)

variable {n m : G} {u v : R}

namespace Bill
omit [Algebra ℚ R]

variable (b : Bill G R)

theorem free_zero : b.cost 0 0 := b.zero

theorem add_max (h : b.cost n u) (k : b.cost m v) : b.cost (max n m) (u+v) :=
  b.add (b.mono h (le_max_left ..)) (b.mono k (le_max_right ..))

theorem sub_max (h : b.cost n u) (k : b.cost m v) : b.cost (max n m) (u-v) := by
  rw [sub_eq_add_neg]
  exact b.add_max h (b.neg k)

theorem sum {ι : Type} (s : Finset ι) {f : ι → R} (h : ∀ i, b.cost n (f i)) :
    b.cost n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact b.zero
  | insert i _ hi ih => rw [Finset.sum_insert hi]; exact b.add (h i) ih

theorem ite (p : Prop) [Decidable p] (h : b.cost n u) (k : b.cost m v) :
    b.cost (max n m) (if p then u else v) := by
  split
  · exact b.mono h (le_max_left ..)
  · exact b.mono k (le_max_right ..)

end Bill

namespace Scale
variable (s : Scale G R)

theorem one : s.cost 0 1 := by simpa only [map_one] using s.rat 1

theorem numeral (i : ℕ) [i.AtLeastTwo] : s.cost 0 (ofNat(i)) := by
  simpa only [map_ofNat] using s.rat ofNat(i)

theorem pow (h : s.cost n u) (i : ℕ) : s.cost (i • n) (u^i) := by
  induction i with
  | zero => rw [pow_zero, zero_smul]; exact s.one
  | succ i ih => rw [pow_succ, succ_nsmul]; exact s.mul ih h

end Scale

theorem Claim.mul_right {s : Scale G R} (c : Claim s)
    (h : c.cost n u) (k : s.cost m v) : c.cost (n+m) (u*v) := by
  rw [add_comm, mul_comm]
  exact c.mul k h

end

end
end

/-! ## Cost accounting tactic

On a goal `s.cost n x`, `billing [h,...]` computes the cost of the
expression x in the scale s (or claim over a scale). Bottom-up on
syntax + some user rules; at each node keep a cheapest proof found.
No backtracking through the choices. Example rules:

* `∀ i j, s.cost 0 (u i j)`
* `∀ i {u n}, s.cost n u → n < 2 → s.cost (n+1) (diff i u)`
* `∀ x, t.cost 0 x`.

The cost comparisons and side conditions should be small closed
integer arithmetic (`decide`). The tactics here are for a limited
purpose (the ring calculations). Costs should be natural or integer;
goals syntactically `Bill.cost` (like `s.cost`), or `∀` with such a
conclusion. Supply rules as terms (avoid unresolved implicit arguments).
Any premises for recursive solution should have conclusion also a
cost. The tactic first unifies the bill and expression (not the cost
itself); this should determine the bills and expressions in those
premises. Their cost parameters can be fresh variables. Finally,
provable closed numerical side conditions are OK. Keep rules simple
and recursion well founded.
-/

section
namespace Accounting

open Lean Meta Elab

meta section

structure Item where
  bill : Expr
  cost : Expr
  body : Expr

def parse? (e : Expr) : Option Item :=
  let e := e.headBeta.cleanupAnnotations
  if e.isAppOf ``Bill.cost then
    some ⟨e.appFn!.appFn!.appArg!, e.appFn!.appArg!, e.appArg!.headBeta.cleanupAnnotations⟩
  else none

def need (e : Expr) : MetaM Item := do
  if let some i := parse? e then return i
  throwError "expected cost: {e}"

structure Fact where
  cost : Expr
  proof : Expr

structure Rule where
  proof : Expr
  type : Expr
  bodyHead? : Option Name
  billHead? : Option Name

def headName? (e : Expr) : Option Name := e.getAppFn.constName?

def closed (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  if e.hasMVar then throwError "unresolved metavariables in {e}"
  return e

def ruleOf (proof : Expr) : MetaM Rule := do
  let proof ← closed proof
  let type ← closed (← inferType proof)
  forallTelescope type fun _ e => do
    let i ← need e
    return ⟨proof, type, headName? i.body, headName? i.bill⟩

def Rule.accept (r : Rule) (bill body : Expr) : Bool :=
  (r.billHead?.isNone || r.billHead? == headName? bill) &&
    (r.bodyHead?.isNone || r.bodyHead? == headName? body)

def yes (p : Expr) : MetaM Bool :=
  withTransparency .all do
    return (← whnf (← mkDecide p)).isConstOf ``Bool.true

def cheaper (x y : Fact) : MetaM Fact := do
  if x.cost == y.cost then return x
  if ← yes (← mkLE x.cost y.cost) then return x else return y

abbrev Memo := Std.HashMap (Expr × Expr) (Option Fact)
abbrev M := StateRefT Memo MetaM
abbrev Solver := Expr → Expr → M (Option Fact)

/-- Finish instantiating a rule that matches. For each remaining
hypothesis which is a cost itself, take the cheapest proof found
recursively. Normally the argument here is a fresh cost variable,
which we unify with the cost in that proof. -/
def finishCosts (recFn : Solver) (args : Array Expr) : M Bool := do
  for arg in args do
    let m := arg.mvarId!
    unless (← instantiateMVars arg).isMVar do continue
    let type ← m.getType
    unless (parse? type.getForallBody).isSome do continue
    let memo ← get
    let proof? ← forallTelescope type fun xs e => do
      let i ← need (← instantiateMVars e)
      if i.bill.hasMVar || i.body.hasMVar then return none
      let some proof ← recFn i.bill i.body | return none
      unless ← isDefEq i.cost proof.cost do return none
      return some (← mkLambdaFVars xs proof.proof)
    if type.isForall then set memo
    let some proof := proof? | return false
    unless ← isDefEq arg proof do return false
  return true

def tryRule (recFn : Solver) (r : Rule) (bill body : Expr) : M (Option Fact) := do
  let (args, _, e) ← forallMetaTelescope r.type
  let i ← need e
  unless ← isDefEq i.bill bill <&&> isDefEq i.body body do return none
  unless ← finishCosts recFn args do return none
  -- Last, side conditions.
  for arg in args do
    let v ← instantiateMVars arg
    if v.isMVar then
      let p ← instantiateMVars (← v.mvarId!.getType)
      if p.hasFVar || p.hasMVar then return none
      unless ← isProp p <&&> yes p do return none
      unless ← isDefEq v (← mkDecideProof p) do return none
  let cost ← instantiateMVars i.cost
  let proof ← instantiateMVars (mkAppN r.proof args)
  if proof.hasMVar || cost.hasMVar then return none
  return some ⟨cost, proof⟩

partial def search (rules : Array Rule) (bill body : Expr) : M (Option Fact) :=
  withIncRecDepth do
    let key := (bill,body)
    if let some result := (← get)[key]? then return result
    modify (·.insert key none)
    let mut best : Option Fact := none
    for r in rules do
      unless r.accept bill body do continue
      let some f ← tryRule (search rules) r bill body | continue
      match best with
      | none => best := some f
      | some g => best := some (← cheaper f g)
    modify (·.insert key best)
    return best

def defaults : Array Name :=
  #[``Bill.free_zero, ``Bill.add_max, ``Bill.sub_max, ``Bill.neg, ``Bill.sum, ``Bill.ite,
    ``Scale.one, ``Scale.numeral, ``Scale.rat, ``Scale.mul, ``Scale.pow,
    ``Claim.mul, ``Claim.mul_right]

def prove (rules : Array Rule) (goal : Expr) : MetaM Expr :=
  forallTelescope goal fun xs e => do
    let i ← need e
    let f? ← withTransparency .implicit <| (search rules i.bill i.body).run' {}
    let some f := f? | throwError "cost not found: {e}"
    let mut pf := f.proof
    if f.cost != i.cost then
      let le ← mkLE f.cost i.cost
      unless ← yes le do throwError "too costly: wanted {le}"
      pf ← mkAppM ``Bill.mono #[i.bill, f.proof, ← mkDecideProof le]
    mkLambdaFVars xs pf

open Tactic

public section

scoped syntax (name := billing) &"billing" (" [" term,* "]")? : tactic

elab_rules : tactic
| `(tactic| billing $[[$rules,*]]?) => withMainContext do
    let pf ← withNewMCtxDepth do
      let builtins ← defaults.mapM fun n => ruleOf (mkConst n)
      let extra ← (rules.map (·.getElems)).getD #[] |>.mapM fun r => do
        ruleOf (← elabTerm r none)
      prove (extra ++ builtins) (← closed (← getMainTarget))
    closeMainGoal ``billing pf

end
end
end Accounting
end

/-! ## Differentiating a tensor rule -/

section
namespace Site

open Lean Meta Elab

meta section

def diffContext : MetaM Simp.Context := do
  let names := #[``diff_zero, ``diff_one, ``diff_ofNat, ``diff_coeff, ``diff_neg,
    ``diff_add, ``diff_sub, ``diff_mul, ``diff_sum, ``diff_delta]
  let lemmas ← names.foldlM (fun s n => s.addConst n) ({} : SimpTheorems)
  Simp.mkContext (simpTheorems := #[lemmas])

def differentiate (proof : Expr) : MetaM Expr := do
  let type ← instantiateMVars (← inferType proof)
  forallTelescope type fun xs eq => do
    let some (_, x, _) := eq.eq? | throwError "expected equality: {eq}"
    withLocalDeclD `i (mkApp (mkConst ``Fin) (mkNatLit 4)) fun i => do
      let u ← mkAppM ``diff #[i,x]
      let p ← mkCongrArg u.appFn! (mkAppN proof xs)
      let ctx ← diffContext
      let p ← simpType (fun e => Prod.fst <$> simp e ctx) p
      mkLambdaFVars (xs.push i) p

public section

/-- Differentiate an equality of fields, possibly with parameters. -/
scoped syntax (name := dRule) "dd% " term : term

elab_rules : term
| `(dd% $proof) => do
  let p ← Term.withSynthesize <| Term.elabTerm proof none
  differentiate (← instantiateMVars p)

/-- For a definition of a field or tensor, obtain its unfolding
as a rule (fully applied and lambda-reduced). -/
scoped syntax (name := formula) "formula% " term : term

elab_rules : term
| `(formula% $stx) => do
  let f ← Term.withSynthesize <| Term.elabTerm stx none
  let f ← instantiateMVars f
  forallTelescopeReducing (← inferType f) fun xs _ => do
    let x := mkAppN f xs
    let y ← unfoldDefinition x
    mkLambdaFVars xs (← mkExpectedTypeHint (← mkEqRefl x) (← mkEq x y.headBeta))

end
end
end Site
end

/-! ## Extracting coefficients

A field of cost n in our polynomial scale has a polynomial
formula accurate on all the samples under consideration. We will
argue that certain expressions lie in the module generated by
a wave variable (cost 1) and its derivatives (cost 2), modulo
some allowed errors. Hence we can extract polynomial coefficients,
the same polynomials for every sample, for example to obtain the
system of homogeneous waves on that variable. Here we set up the
bookkeeping once for all these arguments.
-/

noncomputable section

open ZoomCalc Cal

@[expose] public section

section
variable {G R S : Type} [AddCommMonoid G] [LinearOrder G]
  [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]

def Scale.pull (t : Scale G S) (f : R →ₐ[ℚ] S) : Scale G R where
  cost n u := t.cost n (f u)
  zero := by rw [map_zero]; exact t.zero
  add h k := by rw [map_add]; exact t.add h k
  neg h := by rw [map_neg]; exact t.neg h
  mono := t.mono
  mul h k := by rw [map_mul]; exact t.mul h k
  rat q := by rw [AlgHom.commutes]; exact t.rat q

def Claim.pull (s : Scale G R) {t : Scale G S} (c : Claim t)
    (f : R →ₐ[ℚ] S) (hf : ∀ {n u}, s.cost n u → t.cost n (f u)) : Claim s where
  cost n u := c.cost n (f u)
  zero := by rw [map_zero]; exact c.zero
  add h k := by rw [map_add]; exact c.add h k
  neg h := by rw [map_neg]; exact c.neg h
  mono := c.mono
  mul h k := by rw [map_mul]; exact c.mul (hf h) k

end

variable [Zoom]

def polyScale : Scale ℕ Scalar where
  cost := Poly
  zero {n} := ((Poly.rat 0).mono (Nat.zero_le n)).congr fun _ _ _ => Rat.cast_zero
  add := Poly.add
  neg h := (h.mul (Poly.rat (-1))).congr fun _ _ _ => by simp
  mono := Poly.mono
  mul := Poly.mul
  rat q := (Poly.rat q).congr fun _ _ _ => by simp

variable {ι : Type}

/-- The sampled polynomial scale (on all indices; we use this only
after passing to a sample with full domain) -/
def Sample.scale (d : Sample ι) : Scale ℕ (ι → K) where
  cost n v := ∃ f, Poly n f ∧ d.read f = v
  zero := ⟨0, polyScale.zero, rfl⟩
  add := by
    rintro _ _ _ ⟨f,h,rfl⟩ ⟨g,k,rfl⟩
    exact ⟨f+g, h.add k, rfl⟩
  neg := by rintro _ _ ⟨f,h,rfl⟩; exact ⟨-f, polyScale.neg h, rfl⟩
  mono := by rintro _ _ _ ⟨f,h,rfl⟩ le; exact ⟨f, h.mono le, rfl⟩
  mul := by
    rintro _ _ _ _ ⟨f,h,rfl⟩ ⟨g,k,rfl⟩
    exact ⟨f*g, h.mul k, rfl⟩
  rat q := ⟨_, polyScale.rat q, rfl⟩

namespace Test

variable {d : Sample ι} (E : Test d)

theorem minus {v} (h : E.vanishes v) : E.vanishes (-v) :=
  E.congr (E.mul (Poly.rat (-1)) h) fun _ _ => by simp [Sample.read]

def claim : Claim d.scale where
  cost _ := E.vanishes
  zero := E.zero
  add := E.add
  neg := E.minus
  mono h _ := h
  mul := by rintro _ _ _ _ ⟨f,h,rfl⟩; exact E.mul h

end Test

def Sample.trim (d : Sample ι) : Sample d.domain where
  kit i := d.kit i
  pt i := d.pt i
  domain := Set.univ

namespace Test

variable {d : Sample ι} (E : Test d)

def trim : Test d.trim where
  vanishes u := ∃ v, E.vanishes v ∧ ∀ i, v i.val = u i
  zero := ⟨_, E.zero, fun _ => rfl⟩
  add := by
    rintro _ _ ⟨u,h,hu⟩ ⟨v,k,hv⟩
    exact ⟨_, E.add h k, fun i => congrArg₂ (· + ·) (hu i) (hv i)⟩
  mul := by
    rintro _ f _ hf ⟨v,h,hv⟩
    exact ⟨_, E.mul hf h, fun i => congrArg (_ * ·) (hv i)⟩
  congr := by rintro _ _ ⟨v,h,hv⟩ e; exact ⟨_, h, fun i => (hv i).trans (e trivial)⟩

theorem trim_iff (u) : E.trim.vanishes (fun i => u i.val) ↔ E.vanishes u := by
  constructor
  · rintro ⟨v,h,hv⟩
    exact E.congr h fun i hi => hv ⟨i,hi⟩
  · exact fun h => ⟨u,h,fun _ => rfl⟩

theorem trim_zero (f) : E.trim.Zero f ↔ E.Zero f :=
  E.trim_iff (d.read f)

theorem trim_one {f} (h : E.One f) : E.trim.One f :=
  ⟨(E.trim_zero _).2 h.value, fun a => (E.trim_zero _).2 (h.dif a)⟩

end Test

def Kit.principal (s : Kit) (u : KV 4 → K) (x : KV 4) : K :=
  ∑ a, ∑ b, s.u x a b * D a (D b u) x

def Coeff.lower {J : Type} (c : Coeff J) (s : Kit) (v : J → KV 4 → K) (i : J) (x : KV 4) : K :=
  (∑ a, ∑ᶠ l, c.first s a i l x * D a (v l) x) +
    (∑ᶠ l, c.zero s i l x * v l x)

theorem Coeff.op_eq {J : Type} (c : Coeff J) (s v i x) :
    c.op s v i x = s.principal (v i) x + c.lower s v i x :=
  add_assoc ..

end

namespace Extraction

variable [Zoom]

/-- The allowed coefficient for a slot of weight r when the total
budget is n. -/
def allowance (r : ℕ) : Claim polyScale where
  cost n f := Poly (n-r) f ∧ (n < r → f = 0)
  zero := ⟨polyScale.zero, fun _ => rfl⟩
  add h k := ⟨h.1.add k.1, fun e => by rw [h.2 e, k.2 e, add_zero]⟩
  neg h := ⟨polyScale.neg h.1, fun e => by rw [h.2 e, neg_zero]⟩
  mono h le := ⟨h.1.mono (by omega), fun e => h.2 (le.trans_lt e)⟩
  mul {n f m g} h k := by
    by_cases e : m < r
    · rw [k.2 e, mul_zero]; exact ⟨polyScale.zero, fun _ => rfl⟩
    · exact ⟨polyScale.mono (polyScale.mul h k.1) (by omega), by omega⟩

variable {ι α : Type} {d : Sample ι}

section Span

variable [Fintype α] (E : Test d) (w : α → ℕ) (v : α → ι → K)

/-- Sum of a linear combination of slots (budgeted) and an error -/
def span : Claim d.scale where
  cost n a := ∃ f : α → Scalar, (∀ j, (allowance (w j)).cost n (f j)) ∧
    E.vanishes (a + ∑ j, d.read (f j) * v j)
  zero := by
    refine ⟨fun _ => 0, fun _ => (allowance _).zero, ?_⟩
    change E.vanishes (0 + ∑ j, 0 * v j)
    simpa using E.zero
  add := by
    rintro _ a b ⟨f,hf,ef⟩ ⟨g,hg,eg⟩
    refine ⟨f+g, fun j => (allowance _).add (hf j) (hg j), ?_⟩
    change E.vanishes (a+b + ∑ j, (d.read (f j) + d.read (g j)) * v j)
    simp_rw [add_mul, Finset.sum_add_distrib]
    rw [add_add_add_comm]
    exact E.add ef eg
  neg := by
    rintro _ a ⟨f,hf,ef⟩
    refine ⟨-f, fun j => (allowance _).neg (hf j), ?_⟩
    change E.vanishes (-a + ∑ j, (-d.read (f j)) * v j)
    simpa only [neg_mul, Finset.sum_neg_distrib, neg_add] using E.minus ef
  mono := by
    rintro _ _ _ ⟨f,hf,ef⟩ e
    exact ⟨f, fun j => (allowance _).mono (hf j) e, ef⟩
  mul := by
    rintro _ _ _ a ⟨g,hg,rfl⟩ ⟨f,hf,ef⟩
    refine ⟨fun j => g * f j, fun j => (allowance _).mul hg (hf j), ?_⟩
    change E.vanishes (d.read g * a + ∑ j, d.read g * d.read (f j) * v j)
    simpa only [mul_add, Finset.mul_sum, mul_assoc] using E.mul hg ef

theorem span_error {a} (h : E.vanishes a) (n) : (span E w v).cost n a := by
  refine ⟨fun _ => 0, fun _ => (allowance _).zero, ?_⟩
  change E.vanishes (a + ∑ j, 0 * v j)
  simpa using h

theorem span_slot (i) : (span E w v).cost (w i) (v i) := by
  classical
  refine ⟨fun j => if i = j then -1 else 0, ?_, ?_⟩
  · intro j
    dsimp only
    split
    · subst j; exact ⟨polyScale.mono (polyScale.neg polyScale.one) (Nat.zero_le _), by omega⟩
    · exact (allowance _).zero
  · have e (j) : d.read (if i = j then -1 else 0) = if i = j then -1 else 0 := by split <;> rfl
    simpa [e, ite_mul] using E.zero

end Span

variable {J : Type} [Fintype J]

/-- Turn a cost-3 module calculation into the lower-order coefficients. -/
public theorem lower (E : Test d) (v : ι → J → KV 4 → K) (target : J → ι → K)
    (h : ∀ c : Claim d.scale,
      (∀ u, E.vanishes u → ∀ n, c.cost n u) →
      (∀ j, c.cost 1 (fun k => v k j (d.pt k))) →
      (∀ a j, c.cost 2 (fun k => D a (v k j) (d.pt k))) →
      ∀ j, c.cost 3 (target j)) :
    ∃ b : Coeff J, b.Polynomial ∧
      ∀ j, E.vanishes (fun k => target j k + b.lower (d.kit k) (v k) j (d.pt k)) := by
  let w : ((Fin 4 × J) ⊕ J) → ℕ := Sum.elim (fun _ => 2) (fun _ => 1)
  let slot : ((Fin 4 × J) ⊕ J) → ι → K :=
    Sum.elim (fun i k => D i.1 (v k i.2) (d.pt k)) (fun j k => v k j (d.pt k))
  have hb := h (span E w slot) (fun _ => span_error E _ _)
    (fun j => span_slot E w slot (.inr j)) (fun a j => span_slot E w slot (.inl (a,j)))
  unfold span at hb
  choose f hf ef using hb
  let b : Coeff J :=
    ⟨fun s a i j => f i (.inl (a,j)) s, fun s i j => f i (.inr j) s⟩
  refine ⟨b, ⟨fun a i j => (hf i (.inl (a,j))).1, fun i j => (hf i (.inr j)).1⟩, fun i => ?_⟩
  apply E.congr (ef i)
  intro k _
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Pi.add_apply, Finset.sum_apply, Coeff.lower, finsum_eq_sum_of_fintype]
  rfl

/-! ### The universal error test -/

structure Scene where
  s : Kit
  x : KV 4
  good : s.SoundAt x

def full : Sample Scene := ⟨Scene.s, Scene.x, Set.univ⟩

def select (h : ∀ i, (d.kit i).SoundAt (d.pt i)) (i : ι) : Scene :=
  ⟨_, _, h i⟩

variable (err : α → Scalar)

/-- A quantity vanishes if it vanishes under every test on which the
designated errors vanish through one jet. -/
def universal : Test full where
  vanishes u := ∀ (ι : Type) (d : Sample ι) (h : ∀ i, (d.kit i).SoundAt (d.pt i)) (E : Test d),
    (∀ i, E.One (err i)) → E.vanishes (fun i => u (select h i))
  zero _ _ _ E _ := E.zero
  add h k _ _ _ E e := E.add (h _ _ _ _ e) (k _ _ _ _ e)
  mul h k _ _ _ E e := E.mul h (k _ _ _ _ e)
  congr h f _ _ s E e := E.congr (h _ _ s _ e) fun _ _ => f trivial

theorem universal_err (i) : (universal err).One (err i) where
  value _ _ _ _ e := (e i).value
  dif _ _ _ _ _ e := (e i).dif _

theorem specializeError (h : d.Sound) (E : Test d) (e : ∀ i, E.One (err i)) {v}
    (hv : (universal err).Zero v) : E.Zero v :=
  (E.trim_zero v).mp <| hv _ d.trim (fun i => h _ i.property) E.trim (fun i => E.trim_one (e i))

@[expose] public def Priced (d : Sample ι) (c : Claim d.scale) (n : ℕ) (v : Scalar) : Prop :=
  c.cost n (d.read v) ∧ ∀ a, c.cost (n+1) (d.read (fun s => D a (v s)))

/-- The wave principal-part estimate modulo first-order terms. -/
@[expose] public def Criterion (v : J → Scalar) : Prop :=
  ∀ (ι : Type) (d : Sample ι), (∀ i, (d.kit i).SoundAt (d.pt i)) →
    ∀ c : Claim d.scale,
    (∀ j, Priced d c 1 (v j)) →
    (∀ i, Priced d c 2 (err i)) →
    ∀ j, c.cost 3 (d.read (fun s => s.principal (v j s)))

public theorem subsidiary (v : J → Scalar) (p : Criterion err v) :
    ∃ b : Coeff J, b.Polynomial ∧
      ∀ (ι : Type) (d : Sample ι), d.Sound → ∀ E : Test d,
      (∀ i, E.One (err i)) → ∀ j, E.Zero (fun s => b.op s (fun k => v k s) j) := by
  obtain ⟨b,hb,h⟩ := lower (universal err) (fun k j => v j k.s)
    (fun j k => k.s.principal (v j k.s) k.x) fun c e hv hd =>
      p _ full (fun k => k.good) c (fun j => ⟨hv j, fun a => hd a j⟩)
        (fun i => ⟨e _ (universal_err err i).value _, fun a => e _ ((universal_err err i).dif a) _⟩)
  refine ⟨b,hb,fun _ _ hs E he j => specializeError err hs E he ?_⟩
  exact (universal err).congr (h j) (fun k _ => (b.op_eq k.s (fun i => v i k.s) j k.x).symm)

end Extraction

/-! ## Scales on a site -/

@[expose] public section

variable [Zoom]
namespace Site
variable {S : Site}

/-- u represents f on every disc (with respect to the kit assignment k). -/
def Codes (k : S.Obj → Kit) (u : S.R) (f : Scalar) : Prop :=
  ∀ o, Rep o u (f (k o))

theorem eq_of_codes {k : S.Obj → Kit} {u v f} (h : Codes k u f) (l : Codes k v f) : u = v :=
  eq_key fun o => ⟨_, h o, l o⟩

/-- The scale of sections which represent a formula of cost n in F. -/
def represented (k : S.Obj → Kit) (F : Scale ℕ Scalar) : Scale ℕ S.R where
  cost n u := ∃ f, F.cost n f ∧ Codes k u f
  zero := ⟨_, F.zero, fun _ => .zero⟩
  add := by
    rintro _ _ _ ⟨_,h,eh⟩ ⟨_,g,eg⟩
    exact ⟨_, F.add h g, fun o => (eh o).add (eg o)⟩
  neg := by
    rintro _ _ ⟨_,h,eh⟩
    exact ⟨_, F.neg h, fun o => (eh o).neg⟩
  mono := by
    rintro _ _ _ ⟨_,h,eh⟩ l
    exact ⟨_, F.mono h l, eh⟩
  mul := by
    rintro _ _ _ _ ⟨_,h,eh⟩ ⟨_,g,eg⟩
    exact ⟨_, F.mul h g, fun o => (eh o).mul (eg o)⟩
  rat q := ⟨_, F.rat q, fun _ _ _ => AlgHom.commutes _ _⟩

def weight (k : S.Obj → Kit) : Scale ℕ S.R :=
  represented k polyScale

variable {ι : Type}

/-- Sample points presented in a site -/
structure Session (k : S.Obj → Kit) (d : Sample ι) where
  p : ι → S.Point
  kit (i : ι) : k (p i).obj = d.kit i
  pt (i : ι) : (p i).x = d.pt i

namespace Session

variable {k : S.Obj → Kit} {d : Sample ι} (b : Session k d)

def eval : S.R →ₐ[ℚ] (ι → K) where
  toFun u i := (b.p i).ev u
  map_zero' := funext fun i => map_zero (b.p i).ev
  map_one' := funext fun i => map_one (b.p i).ev
  map_add' _ _ := funext fun i => map_add (b.p i).ev _ _
  map_mul' _ _ := funext fun i => map_mul (b.p i).ev _ _
  commutes' _ := funext fun i => (b.p i).ev.commutes _

theorem read {u f} (h : Codes k u f) : b.eval u = d.read f := by
  funext i
  simp only [Sample.read, ← b.kit, ← b.pt]
  exact h _ (b.p i).mem

theorem priced {n u} (h : (weight k).cost n u) : d.scale.cost n (b.eval u) :=
  let ⟨_, hf, e⟩ := h
  ⟨_, hf, (b.read e).symm⟩

def claim (c : Claim d.scale) : Claim (weight k) :=
  c.pull _ b.eval (fun h => b.priced h)

theorem claim_iff (c : Claim d.scale) (n) {u f} (h : Codes k u f) :
    (b.claim c).cost n u ↔ c.cost n (d.read f) := by
  rw [← b.read h]
  rfl

theorem priced_iff [ArcTheory] (c : Claim d.scale) (n) {u f} (h : Codes k u f) :
    Extraction.Priced d c n f ↔
      (b.claim c).cost n u ∧ ∀ a, (b.claim c).cost (n+1) (diff a u) :=
  and_congr (b.claim_iff c n h).symm <| forall_congr' fun a =>
    (b.claim_iff c (n+1) (f := fun s => D a (f s)) (fun o => (h o).diff a)).symm

end Session

end Site

/-! ### The light scale

Generated by formulas of cost 0 and 1, and d(target). No use of
second derivatives of A. Appropriate to capture the lower-order
part of the reduced equation.
-/

inductive Light : ℕ → Scalar → Prop
  | poly {n f} : Poly n f → n ≤ 1 → Light n f
  | target (a i) : Light 2 (fun s => D a (fun x => gaugeRow i (s.target x)))
  | add {n f g} : Light n f → Light n g → Light n (f+g)
  | neg {n f} : Light n f → Light n (-f)
  | mul {n f m g} : Light n f → Light m g → Light (n+m) (f*g)
  | mono {n f m} : Light n f → n ≤ m → Light m f

def lightRecipes : Scale ℕ Scalar where
  cost := Light
  zero := .mono (.poly (polyScale.zero (n := 0)) (by decide)) (Nat.zero_le _)
  add := Light.add
  neg := Light.neg
  mul := Light.mul
  mono := Light.mono
  rat q := .poly (polyScale.rat q) (by decide)

theorem Light.toPoly {n f} (h : Light n f) : Poly n f := by
  induction h with
  | poly h => exact h
  | target a i => exact .dtarget a i
  | add _ _ h g => exact .add h g
  | neg _ h => exact polyScale.neg h
  | mul _ _ h g => exact .mul h g
  | mono _ e h => exact .mono h e

namespace Site
variable {S : Site}

def light (k : S.Obj → Kit) : Scale ℕ S.R :=
  represented k lightRecipes

theorem light_of_weight (k : S.Obj → Kit) (n u)
    (h : (weight k).cost n u) (le : n ≤ 1) : (light k).cost n u :=
  let ⟨_, hf, e⟩ := h
  ⟨_, Light.poly hf le, e⟩

end Site

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Drums
