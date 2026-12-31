module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcLimits

/-!
# Reeling off nested integrals

`zreel` tactic to save on repetitive Fubini etc. Expects
`[GenericTheory] [IntegrationTheory]`. Works with nests
```
∫ᶻ x₁, (∫ᶻ x₂, ... ∂μ₂) ∂μ₁
```
in the goal (explicit `integralZ`, no metavariables, constant measures).
Uses ONE joint lifting and ONE joint support hypothesis, on the flat
product (associated right). The support goal is pointwise on the product of
the measure domains; show, for nonzero value of the integrand, a specified
predicate on each variable.

`zreel [p₁,p₂,...]` specifies the axes, outer to inner.
Parameters are ordinary real expressions. Each stands for:
* On a **volume** axis (literal `volumeZ`): support limit,
  requiring `Price p` of that variable.
* Otherwise: require a **finite** measure (`MeasureZ.Finite`). No support
  constraint on that variable (predicate `True`); the parameter is simply a
  price of the measure's mass, ignored (write 0) except in a Price problem.

Modes and resulting goals (use `zmove` in module ZMove if desired):
* **Fubini**: `zreel [p₁,p₂,...] => [i₁,i₂,...]` on equality with the
  nest on the left. After lifts and support, the equality with **left side**
  reordered (indices from 1; unmentioned axes remain at the end in order).
* Optionally `zreel [...] => [...] valid`: same as Fubini (or use `=> []`
  to keep the order), but receive an additional hypothesis in that goal
  about the **new** nest. This hypothesis says inductively:
  `IntegrableZ` for the outer integral, AND (if more than one axis)
  `∀ x ∈ μ.set` on that axis, the same on the rest at x.
  Use e.g. for changes of variable.
* **IntegrableZ** at the outermost axis (i.e. goal formed just as the
  nest but asking integrability there): lift and support.
* **Price** of the nest: after lifts and support, a goal for the mass prices,
  then pointwise price of the integrand (`target - ∑ costs`, costs
  `dimension * p` on volume axes, `p` on finite axes).
* **LiftsOn** (`fun y => ...`): joint lift, support, including
  the extra variable.
* **Arc** (`fun y => ...`): lift at each y, support, pointwise Arc.
* **HasDifZ** of that arc at any point in delta in any direction,
  derivative specified as a nest with the same axes: like Arc, then
  membership, then pointwise HasDifZ. (Use after rescaling your variation to
  meet Arc.)

Avoid expensive defeq; use consistent instances/zoom parameters etc. Goal
printer tries reducing the internal machinery as well as uncurrying and
pair projections. For a custom axis (e.g., translated support limit), use
`via term` for a term expected to have type `Meter ...`, specifying the
**same** measure.

Implementation: each axis represented as a `Meter`. Reify the list of axes
as a `Reel` (integral job with a specified support cut and price cost);
the key closure property is preservation of joint support and joint lifting
when doing inner integrals first. Adjacent swaps are thus Fubini, and work
even on long nests (we compose the certificates as `Shuffle`). All of
this evaluates to ordinary nested integrals on the user side.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZReel

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

open Set
@[expose] public section
noncomputable section

variable [Zoom]

/-- Bundle a cartesian target for reuse in the reified proof. -/
structure Target where
  B : Type
  R : Type
  [g : AddCommGroup B]
  [m : Module K B]
  [p : Prices B]
  [a : Arcs B]
  [c : Cart B]
  [r : Reps B R]
  [g' : AddCommGroup R]
  [m' : Module ℝ R]
  [rc : RepsCart B R]

attribute [local instance] Target.g Target.m Target.p Target.a Target.c Target.r
  Target.g' Target.m' Target.rc

/-- An integration job. `zone` is for liftability, `cut` for support,
`cost` for price estimates valid under condition `paid`. -/
structure Reel (T : Target) where
  X : Type
  U : Type
  [rep : Reps X U]
  zone : Set X
  cut : X → Prop
  cost : X → ℝ
  paid : Prop
  valid : (X → T.B) → Prop
  sound (f) : LiftsOn f zone → (∀ x ∈ zone, f x ≠ 0 → cut x) → valid f
  run : (X → T.B) → T.B
  cong {f g} : EqOn f g zone → run f = run g
  vanish (f) : (∀ x ∈ zone, f x = 0) → run f = 0
  price (f) (q : ℝ) :
    LiftsOn f zone → (∀ x ∈ zone, f x ≠ 0 → cut x) →
    paid → (∀ x ∈ zone, Price (q - cost x) (f x)) →
    Price q (run f)
  lifts {Y R : Type} [Reps Y R] {s : Set Y} (f : Y → X → T.B) :
    LiftsOn (Function.uncurry f) (s ×ˢ zone) →
    (∀ y ∈ s, ∀ x ∈ zone, f y x ≠ 0 → cut x) →
    LiftsOn (fun y => run (f y)) s
  analysis (f : K → X → T.B) :
    (∀ y ∈ delta, LiftsOn (f y) zone) →
    (∀ y ∈ delta, ∀ x ∈ zone, f y x ≠ 0 → cut x) →
    (∀ x ∈ zone, Arc (fun y => f y x)) →
    Arc (fun y => run (f y)) ∧
    ∀ (y v : K), y ∈ delta → ∀ g, (∀ x ∈ zone, HasDifZ (fun t => f t x) y v (g x)) →
    HasDifZ (fun t => run (f t)) y v (run g)

attribute [local instance] Reel.rep

namespace Reel

variable {T : Target}

variable (a b : Reel T)

structure Good (f : a.X → T.B) : Prop where
  lift : LiftsOn f a.zone
  supp : ∀ x ∈ a.zone, f x ≠ 0 → a.cut x

theorem witness (f) (hne : a.run f ≠ 0) : ∃ x ∈ a.zone, f x ≠ 0 := by
  by_contra! h
  exact hne (a.vanish f h)

theorem part {f : a.X × b.X → T.B} (hl : LiftsOn f (a.zone ×ˢ b.zone))
    (hc : ∀ x ∈ a.zone ×ˢ b.zone, f x ≠ 0 → a.cut x.1 ∧ b.cut x.2) :
    a.Good (fun x => b.run fun y => f (x,y)) ∧
    ∀ x ∈ a.zone, b.Good (fun y => f (x,y)) := by
  refine ⟨⟨b.lifts _ hl (fun x hx y hy h => (hc _ ⟨hx,hy⟩ h).2), ?_⟩, ?_⟩
  · intro x hx h
    have ⟨y, hy, h⟩ := b.witness _ h
    exact (hc _ ⟨hx,hy⟩ h).1
  · exact fun x hx =>
      ⟨hl.comp (.pair (.const _) .id) (fun _ h => ⟨hx,h⟩),
       fun y hy h => (hc _ ⟨hx,hy⟩ h).2⟩

def pair : Reel T where
  X := a.X × b.X
  U := a.U × b.U
  zone := a.zone ×ˢ b.zone
  cut x := a.cut x.1 ∧ b.cut x.2
  cost x := a.cost x.1 + b.cost x.2
  paid := a.paid ∧ b.paid
  valid f := (a.valid fun x => b.run fun y => f (x,y)) ∧
             (∀ x ∈ a.zone, b.valid fun y => f (x,y))
  sound _ hl hc :=
    have g := part a b hl hc
    ⟨a.sound _ g.1.lift g.1.supp, fun x hx => b.sound _ (g.2 x hx).lift (g.2 x hx).supp⟩
  run f := a.run fun x => b.run fun y => f (x,y)
  cong e := a.cong fun _ hx => b.cong fun _ hy => e ⟨hx,hy⟩
  vanish _ h := a.vanish _ fun _ hx => b.vanish _ fun _ hy => h _ ⟨hx,hy⟩
  price f q hl hc hp hv :=
    have g := part a b hl hc
    a.price _ _ g.1.lift g.1.supp hp.1 fun x hx =>
      b.price _ _ (g.2 x hx).lift (g.2 x hx).supp hp.2 fun y hy =>
        by rw [← sub_add_eq_sub_sub]; exact hv (x,y) ⟨hx,hy⟩
  lifts f hl hc := by
    apply a.lifts
    · exact b.lifts _
        (hl.comp (.pair (.fst (.fst .id)) (.pair (.snd (.fst .id)) (.snd .id)))
          (fun _ hz => ⟨hz.1.1,hz.1.2,hz.2⟩))
        (fun z hz y hy h => (hc _ hz.1 _ ⟨hz.2,hy⟩ h).2)
    · intro z hz x hx h
      have ⟨y, hy, h⟩ := b.witness _ h
      exact (hc _ hz _ ⟨hx,hy⟩ h).1
  analysis f hl hc ha := by
    have g := fun t ht => part a b (hl t ht) (hc t ht)
    have right := fun x hx =>
      b.analysis _ (fun _ h => ((g _ h).2 x hx).lift) (fun _ h => ((g _ h).2 x hx).supp)
        (fun _ hy => ha _ ⟨hx,hy⟩)
    have left := a.analysis _ (fun _ h => (g _ h).1.lift) (fun _ h => (g _ h).1.supp)
      (fun _ hx => (right _ hx).1)
    exact ⟨left.1, fun _ _ ht _ hd => left.2 _ _ ht _ fun _ hx =>
      (right _ hx).2 _ _ ht _ fun _ hy => hd _ ⟨hx,hy⟩⟩

/-- A certified permutation. -/
structure Shuffle where
  back : b.X → a.X
  lift : LiftsOn back b.zone
  zone : MapsTo back b.zone a.zone
  cut (x) : a.cut (back x) → b.cut x
  rule (f) : a.Good f → a.run f = b.run (fun x => f (back x))

def refl : Shuffle a a where
  back x := x
  lift := .id
  zone _ h := h
  cut _ h := h
  rule _ _ := rfl

variable {a b} {c : Reel T}

def chain (s : Shuffle a b) (t : Shuffle b c) : Shuffle a c where
  back x := s.back (t.back x)
  lift := s.lift.comp t.lift t.zone
  zone := fun _ h => s.zone (t.zone h)
  cut _ h := t.cut _ (s.cut _ h)
  rule _ hf := (s.rule _ hf).trans (t.rule _
    ⟨hf.lift.comp s.lift s.zone, fun _ h ne => s.cut _ (hf.supp _ (s.zone h) ne)⟩)

def cons (a : Reel T) (s : Shuffle b c) : Shuffle (pair a b) (pair a c) where
  back x := (x.1, s.back x.2)
  lift := .pair (.fst .id) (s.lift.comp (.snd .id) fun _ h => h.2)
  zone := fun _ h => ⟨h.1, s.zone h.2⟩
  cut _ h := ⟨h.1, s.cut _ h.2⟩
  rule _ hf := a.cong fun _ h => s.rule _ ((part a b hf.lift hf.supp).2 _ h)

end Reel

variable {T : Target}

/-- Single slot template. -/
structure Meter (T : Target) where
  X : Type
  U : Type
  [rep : Reps X U]
  μ : MeasureZ X
  [loc : μ.Local]
  [exh : μ.Exhaust]
  cut : X → Prop
  cost : X → ℝ
  paid : Prop
  small : ∃ s, CompactZ s ∧ s ⊆ μ.set ∧ ∀ x ∈ μ.set, cut x → x ∈ s
  price (f : X → T.B) (q : ℝ) :
    LiftsOn f μ.set → (∀ x ∈ μ.set, f x ≠ 0 → cut x) →
    paid → (∀ x ∈ μ.set, Price (q - cost x) (f x)) →
    Price q (integralZ μ f)

attribute [local instance] Meter.rep Meter.loc Meter.exh

namespace Meter

variable (a b : Meter T)

theorem integrable (f : a.X → T.B) (hl : LiftsOn f a.μ.set)
    (hc : ∀ x ∈ a.μ.set, f x ≠ 0 → a.cut x) : IntegrableZ f a.μ :=
  let ⟨_, c, h, g⟩ := a.small
  ⟨hl, _, c, h, fun _ hx ne => g _ hx (hc _ hx ne)⟩

variable [GenericTheory] [IntegrationTheory]

def reel (a : Meter T) : Reel T where
  X := a.X
  U := a.U
  zone := a.μ.set
  cut := a.cut
  cost := a.cost
  paid := a.paid
  valid f := IntegrableZ f a.μ
  sound := a.integrable
  run := integralZ a.μ
  cong h := integralZ_congr h
  vanish f h := (integralZ_congr' h).trans (integralZ_zero _)
  price := a.price
  lifts _ hl hc := .integralZ hl (
    let ⟨_, c, h, g⟩ := a.small
    ⟨_,c,h, fun _ hy _ hx ne => g _ hx (hc _ hy _ hx ne)⟩)
  analysis f hl hc ha := by
    have hi := fun t h => a.integrable _ (hl t h) (hc t h)
    refine ⟨arc_integralZ ha hi, fun y v h g hd => ?_⟩
    have he := integralZ_congr' (μ := a.μ) (fun x hx => (hd x hx).difZ)
    rw [← he]
    exact hasDifZ_integralZ_arc v ha hi h

open Reel

theorem integrable_pair (b : Reel T) (f : a.X × b.X → T.B)
    (hl : LiftsOn f (a.μ.set ×ˢ b.zone))
    (hs : ∀ x ∈ a.μ.set ×ˢ b.zone, f x ≠ 0 → a.cut x.1 ∧ b.cut x.2) :
    IntegrableZ (fun x => b.run fun y => f (x,y)) a.μ :=
  ((pair a.reel b).sound _ hl hs).1

theorem swap (f) (hf : (pair a.reel b.reel).Good f) :
    (pair a.reel b.reel).run f = (pair b.reel a.reel).run (fun x => f (x.2,x.1)) :=
  integralZ_swap (μ := a.μ) (ν := b.μ) (f := fun x y => f (x,y)) hf.lift (
    let ⟨_, c, s, g⟩ := a.small
    let ⟨_, d, t, k⟩ := b.small
    ⟨_, c.prod d, prod_mono s t, fun _ h ne =>
      ⟨g _ h.1 (hf.supp _ h ne).1, k _ h.2 (hf.supp _ h ne).2⟩⟩)

def finalSwap (a b : Meter T) : Shuffle (pair a.reel b.reel) (pair b.reel a.reel) where
  back x := (x.2,x.1)
  lift := .pair (.snd .id) (.fst .id)
  zone := fun _ h => ⟨h.2,h.1⟩
  cut _ h := ⟨h.2,h.1⟩
  rule := a.swap b

def adj (c : Reel T) :
    Shuffle (pair a.reel (pair b.reel c)) (pair b.reel (pair a.reel c)) where
  back x := (x.2.1,x.1,x.2.2)
  lift := .pair (.fst (.snd .id)) (.pair (.fst .id) (.snd (.snd .id)))
  zone := fun _ h => ⟨h.2.1,h.1,h.2.2⟩
  cut _ h := ⟨h.2.1,h.1,h.2.2⟩
  rule f hf :=
    have g : (pair (pair a.reel b.reel) c).Good (fun x => f (x.1.1,x.1.2,x.2)) :=
      ⟨hf.lift.comp (.pair (.fst (.fst .id)) (.pair (.snd (.fst .id)) (.snd .id)))
        (fun _ h => ⟨h.1.1,h.1.2,h.2⟩), fun _ h ne =>
        let p := hf.supp _ ⟨h.1.1,h.1.2,h.2⟩ ne
        ⟨⟨p.1,p.2.1⟩,p.2.2⟩⟩
    a.swap b _ (part _ _ g.lift g.supp).1

variable (T)

def compact {X R : Type} [Reps X R] (μ : MeasureZ X) [μ.Finite] (m : ℝ) : Meter T where
  X := X
  U := R
  μ := μ
  cut _ := True
  cost _ := m
  paid := Price m μ.mass
  small := ⟨_, μ.compact_set, .rfl, fun _ h _ => h⟩
  price _ _ hl _ hp hv := by
    simpa only [add_sub_cancel] using price_integralZ_finite hp hl hv

def volume (A : Type) {R : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A]
    [Cart A] [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R] (p : ℝ) : Meter T where
  X := A
  U := R
  μ := volumeZ
  cut := Price p
  cost _ := Nat.card (Cart.Index A) * p
  paid := True
  small := by
    classical
    let f (x : A) := if Price p x then (1:ℕ) else 0
    have h (x) : f x ≠ 0 ↔ Price p x := by simp [f]
    have ⟨_,c,s,g⟩ := IntegrationTheory.hasCompactSupportZ_iff_bound.mpr
      ⟨p, fun x => (h x).mp⟩
    exact ⟨_,c,s, fun x hx h' => g x hx ((h x).mpr h')⟩
  price _ _ hl hc _ hv := by
    simpa only [sub_add_cancel] using IntegrationTheory.price_volumeZ hl
      (fun _ => hv _ trivial) (fun _ => hc _ trivial)

end Meter

namespace Reel

variable (a : Reel T)

theorem turn {a b : Reel T} (r : Shuffle a b) (f) (z : T.B)
    (hl : LiftsOn f a.zone) (hs : ∀ x ∈ a.zone, f x ≠ 0 → a.cut x)
    (h : b.run (fun x => f (r.back x)) = z) :
    a.run f = z :=
  (r.rule _ ⟨hl, hs⟩).trans h

theorem turnValid {a b : Reel T} (r : Shuffle a b) (f) (z : T.B)
    (hl : LiftsOn f a.zone) (hs : ∀ x ∈ a.zone, f x ≠ 0 → a.cut x)
    (h : b.valid (fun x => f (r.back x)) → b.run (fun x => f (r.back x)) = z) :
    a.run f = z :=
  turn r f z hl hs (h (b.sound _ (hl.comp r.lift r.zone)
    (fun _ i n => r.cut _ (hs _ (r.zone i) n))))

theorem arc (f : K → a.X → T.B)
    (hl : ∀ y ∈ delta, LiftsOn (f y) a.zone)
    (hs : ∀ y ∈ delta, ∀ x ∈ a.zone, f y x ≠ 0 → a.cut x)
    (ha : ∀ x ∈ a.zone, Arc (fun y => f y x)) :
    Arc (fun y => a.run (f y)) :=
  (a.analysis f hl hs ha).1

theorem dif (f : K → a.X → T.B) (y v : K) (g : a.X → T.B)
    (hl : ∀ y ∈ delta, LiftsOn (f y) a.zone)
    (hs : ∀ y ∈ delta, ∀ x ∈ a.zone, f y x ≠ 0 → a.cut x)
    (ha : ∀ x ∈ a.zone, Arc (fun y => f y x))
    (hy : y ∈ delta)
    (hd : ∀ x ∈ a.zone, HasDifZ (fun t => f t x) y v (g x)) :
    HasDifZ (fun t => a.run (f t)) y v (a.run g) :=
  (a.analysis f hl hs ha).2 y v hy g hd

end Reel

end
end

meta section
open Lean Meta Elab Tactic

private structure Axis where
  meter : Expr
  reel : Expr
  index : Nat
  deriving Inhabited

private def bind : List Axis → MetaM Expr
 | [] => throwError "no axes"
 | [a] => pure a.reel
 | a::b::l => do mkAppM ``Reel.pair #[a.reel, ← bind (b::l)]

/-- Shuffle moving one axis to the front. -/
private def bring (n : Nat) : List Axis → MetaM (Axis × List Axis × Expr)
 | [] => throwError "axis {n} not found"
 | a::l => do
    if n == a.index then
      return (a, l, ← mkAppM ``Reel.refl #[← bind (a::l)])
    let (b,l',s) ← bring n l
    let mut t ← if l'.isEmpty then
      mkAppM ``Meter.finalSwap #[a.meter,b.meter]
    else
      mkAppM ``Meter.adj #[a.meter,b.meter, ← bind l']
    unless s.isAppOf ``Reel.refl do
      t ← mkAppM ``Reel.chain #[← mkAppM ``Reel.cons #[a.reel,s], t]
    return (b,a::l',t)

private def shuffle (l : List Axis) : List Nat → MetaM Expr
 | [] => do mkAppM ``Reel.refl #[← bind l]
 | n::ns => do
    let (b,l',s) ← bring n l
    if ns.isEmpty then return s
    let t ← shuffle l' ns
    if t.isAppOf ``Reel.refl then return s
    let t ← mkAppM ``Reel.cons #[b.reel,t]
    if s.isAppOf ``Reel.refl then return t
    mkAppM ``Reel.chain #[s,t]

private structure Nest where
  vars : Array (Expr × Expr) := #[]
  flat : Expr
  zoom : Expr
  carrier : Expr

private def parseNest (expr : Expr) (n : Nat) : MetaM Nest := do
  if n == 0 then throwError "empty list"
  let mut vars := #[]
  let mut u := expr
  let mut z := default
  let mut c := default
  for _ in [:n] do
    let e := u.headBeta.consumeMData
    unless e.isAppOfArity ``integralZ 10 do
      throwError "expected nest of integralZ (use explicit lambdas as needed)"
    let X := e.getArg! 0
    let μ := e.getArg! 8
    if X.hasLooseBVars || μ.hasLooseBVars then
      throwError "measures must be constant"
    z := e.getArg! 2
    c := e.getArg! 1
    if z.hasLooseBVars || c.hasLooseBVars then throwError "dependent nest"
    vars := vars.push (X, μ)
    u := mkApp (e.appArg!.liftLooseBVars 0 1) (.bvar 0)
  let prods := vars.foldr (init := []) fun (X,_) l =>
    match l with
    | [] => [X]
    | Y :: _ => mkApp2 (mkConst ``Prod [0,0]) X Y :: l
  let mut args := #[]
  let mut x := mkBVar 0
  for (X,_) in vars, Y in prods.tail do
    args := args.push (mkApp3 (mkConst ``Prod.fst [0,0]) X Y x)
    x := mkApp3 (mkConst ``Prod.snd [0,0]) X Y x
  let body := (u.headBeta.liftLooseBVars n 1).instantiateRev (args.push x)
  return ⟨vars, .lam `x prods.head! body .default, z, c⟩

public syntax reelArg := (&"via" ppSpace term) <|> term

private def makeAxes (us : Array (TSyntax ``reelArg)) (e : Nest) : TacticM (List Axis) := do
  let T ← mkAppOptM ``Target.mk
    (#[some e.zoom, some e.carrier] ++ Array.replicate 10 none)
  let mut axes := #[]
  for (X,μ) in e.vars, u in us do
    let m ← match u with
    | `(reelArg| via $m:term) => elabTermEnsuringType m (some (← mkAppM ``Meter #[T]))
    | `(reelArg| $q:term) =>
      let q ← elabTermEnsuringType q (some (mkConst ``Real))
      if μ.isAppOf ``volumeZ then mkAppM ``Meter.volume #[T,X,q]
      else mkAppM ``Meter.compact #[T,μ,q]
    | _ => throwUnsupportedSyntax
    if m.hasMVar then throwError "unresolved meter metavariables"
    axes := axes.push ⟨m, ← mkAppM ``Meter.reel #[m], axes.size + 1⟩
  return axes.toList

private def proofFor (ty : Expr) (us : Array (TSyntax ``reelArg))
    (perm : Option (List Nat × Bool)) : TacticM (Expr × Nat) := do
  if let some (p,v) := perm then
    let some (_,lhs,rhs) := ty.eq? | throwError "expected equality"
    let e ← parseNest lhs us.size
    let r ← shuffle (← makeAxes us e) p
    return (← mkAppM (if v then ``Reel.turnValid else ``Reel.turn) #[r,e.flat,rhs], 3)
  let reel (e : Nest) := do bind (← makeAxes us e)
  if ty.isAppOfArity ``Price 4 then
    let e ← parseNest ty.appArg! us.size
    return (← mkAppM ``Reel.price #[← reel e,e.flat,ty.getArg! 2], 4)
  if ty.isAppOfArity ``IntegrableZ 10 then
    let e ← parseNest (← mkAppM ``integralZ #[ty.appArg!,ty.getArg! 8]) us.size
    let a::l ← makeAxes us e | throwError "empty nest"
    if l.isEmpty then
      return (← mkAppM ``Meter.integrable #[a.meter,e.flat], 2)
    return (← mkAppM ``Meter.integrable_pair #[a.meter, ← bind l,e.flat], 2)
  let fam (f A : Expr) : TacticM (Expr × Expr) := do
    let e ← parseNest (mkApp f (mkBVar 0)) us.size
    return (← reel e, .lam `y A e.flat .default)
  if ty.isAppOfArity ``LiftsOn 8 then
    let (r,f) ← fam (ty.getArg! 6) (ty.getArg! 0)
    return (← mkAppOptM ``Reel.lifts
      #[none, none, r, none, ty.getArg! 2, ty.getArg! 4, ty.getArg! 7, f], 2)
  if ty.isAppOfArity ``Arc 4 then
    let (r,f) ← fam ty.appArg! (mkApp (mkConst ``K) (ty.getArg! 0))
    return (← mkAppM ``Reel.arc #[r,f], 3)
  if ty.isAppOfArity ``HasDifZ 12 then
    let (r,f) ← fam (ty.getArg! 8) (ty.getArg! 1)
    let e ← parseNest ty.appArg! us.size
    return (← mkAppM ``Reel.dif #[r,f,ty.getArg! 9,ty.getArg! 10,e.flat], 5)
  throwError "expected Price, IntegrableZ, LiftsOn, Arc or HasDifZ"

/-- Reduce the DSL projections (without processing whole proof programs),
beta redexes, uncurry, and Projections from constructed tuples. -/
private def display (t : Expr) : MetaM Expr :=
  Meta.transform t
    (pre := fun e => do
      if e.isApp && e.getAppFn.isLambda then
        return .visit e.headBeta
      if e.isAppOf ``Function.uncurry then
        if let some e ← unfoldDefinition? e then return .visit e
      if let some n := e.getAppFn.constName? then
        if #[``Reel,``Target,``Meter].any (·.isPrefixOf n) then
          if let some p := (← getEnv).getProjectionFnInfo? n then
            if e.getAppNumArgs > p.numParams then
              if let some v ← Meta.project? (e.getArg! p.numParams) p.i then
                return .visit (mkAppN v (e.getAppArgs.extract (p.numParams+1)))
      return .continue)
    (post := fun e => do
      let isFst := e.isAppOf ``Prod.fst
      if isFst || e.isAppOf ``Prod.snd then
        if e.getAppNumArgs ≥ 3 then
          let p := e.getArg! 2
          if p.isAppOfArity ``Prod.mk 4 then
            return .visit (mkAppN (p.getArg! (if isFst then 2 else 3)) (e.getAppArgs.extract 3))
      return .done e)

private def dispatch (us : Array (TSyntax ``reelArg)) (perm : Option (List Nat × Bool)) :
    TacticM Unit := withMainContext do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  if ty.hasMVar then throwError "goal must have no metavariables"
  let (p,n) ← proofFor ty us perm
  let mut goals := #[]
  let mut u ← display (← inferType p)
  for _ in [:n] do
    let .forallE _ d b _ := u | throwError "too few binders"
    let m ← mkFreshExprSyntheticOpaqueMVar d
    u := b.instantiate1 m
    goals := goals.push m
  unless (← isDefEq u ty) do throwError "type mismatch (check measures/meters)"
  g.checkNotAssigned `zreel
  g.assign (mkAppN p goals)
  replaceMainGoal (goals.toList.map Expr.mvarId!)

/-- Nested integral rules; see module docstring. -/
scoped syntax &"zreel" " [" reelArg,+ "]" (" => " "[" num,* "]")? : tactic

/-- Fubini retaining slice integrability facts for changes of variable. -/
scoped syntax &"zreel" " [" reelArg,+ "]" " => " "[" num,* "]" &" valid" : tactic

elab_rules : tactic
 | `(tactic| zreel [$slots,*] => [$perm,*] valid) =>
  dispatch slots.getElems (some ((perm.getElems.map TSyntax.getNat).toList, true))
 | `(tactic| zreel [$slots,*] $[ => [$perm,*] ]?) =>
  dispatch slots.getElems (perm.map (fun p => ((p.getElems.map TSyntax.getNat).toList, false)))

end
/-! Example -/

variable [Zoom] [GenericTheory] [IntegrationTheory]

example (f : K × K × K → KC) (h : LiftsOn f (unitZ.set ×ˢ unitZ.set ×ˢ unitZ.set)) :
    (∫ᶻ x, (∫ᶻ y, (∫ᶻ z, f (x,y,z) ∂unitZ) ∂unitZ) ∂unitZ) =
      (∫ᶻ z, (∫ᶻ y, (∫ᶻ x, f (x,y,z) ∂unitZ) ∂unitZ) ∂unitZ) := by
  zreel [0,0,0] => [3,2]
  · exact h
  · exact fun _ _ _ => ⟨trivial,trivial,trivial⟩
  · rfl

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZReel
