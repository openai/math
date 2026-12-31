module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseSection
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
meta import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# `kgrow`: growth-rate arithmetic on K

A proof tactic, syntax `kgrow [h, g, ...]` with explicit proof terms as hints.
Combines inequalities of both kinds: the exact order on K, and comparison of
growth rates (several budgets allowed), including pricing. Uses the section
`reprK` and price solver.

```lean
open Ultra ADS ADS.ZoomCalc

variable [Zoom] (x y z : K) (w u : KC) (p : ℝ) (a : Hy ℝ)

example (h : Price p x) (g : x ≠ 0) : mon (-p) ≲ₖ[thin] x⁻¹ := by
  kgrow [h, g]

example (h : x ≺ₖ y) : y ≐ₖ x+y := by kgrow [h]

example (h : x ≲ₖ[ksubpow K.logSize] y) (g : y ≠ 0) :
    x ≺ₖ y * K.logSize.sqrt := by kgrow [h, g]

example (h : High p x) (g : Low p y) : |x-y| ≥ |y|/2 := by
  have t : x ≺ₖ y := by kgrow [h, g]
  kgrow [t]

example (h : Low p w) (g : High p u) : Low p (w+u) := by kgrow [h, g]

example (h : Reads x a) (g : Price p x) : a ≲[thin] stepR p := by kgrow [h, g]

example (h : x ≤ y) : ksubpow x ≤ ksubpow y := by kgrow +cuts [h]

example : Price p (x-y) → Price p (y-z) → Price p (x-z) := by
  kgrow +compare []
```

## Language

Extends that of `eprice` (including menu slots and desk). Adds (not under `Ev`):

* K comparisons, e.g. `x ≤ y`, `x ≲ₖ[b] y`, `x ≺ₖ[b] y` etc.
* Price, High, Low, ExactPrice for K and KC; membership in their discs or in delta.
* Some semantic knowledge of the level-zero budgets from a given scale:
  `Budget.poly 0`, `Budget.subpow 0`, in particular `kpoly`, `ksubpow`,
  thin, wide. Also `KHuge`, `Huge 0`. Budget comparisons as in `price`,
  also budget equality.
* K arithmetic, real constants (`K.real`), monomials (`mon`), numerals,
  decimals, nat and int casts; nat and int powers; absolute value, min, max,
  sqrt. Some bounds (`K.pi`, sin, cos; floor; knows `K.logSize` is positive
  huge but fits the thin budget).
* Absolute value of KC quantities: arithmetic of these (including scalar
  multiplication, `KC.phase`, `KC.wave`, triangle inequality). Real and
  imaginary parts bounded by absolute value. KC equality via difference
  or comparison to zero, using only absolute value.
* `Reads` for K (treated by the growth of the difference, via `wide` as
  in the definition of negligible quantities). Sometimes useful for
  crossing between K and real arithmetic.

## Tips and limitations

* Use if the reasoning combines inequalities, pricing and/or budgets;
  especially for budgets beyond pricing. Try `zprice` / `ezprice` instead for
  valuation estimates (including vector valued, more operations, etc.);
  `zread` for purely compositional readings.
* This is a **heuristic**. Same caveats as with `price`: use ordinary
  syntax and exact types (`K`, `KC`, `ℝ`, etc.), conventional instances,
  consistent spellings, no metavariables. Prefer a single ambient `Zoom`.
  Don't use large closed arithmetic or expressions with expensive definitional
  equality.
* Syntax driven; doesn't unfold arbitrary definitions (abbreviations
  and `price_def` to unfold at head of propositions / K operations).
  Budget names should be consistent: especially, if aliasing e.g.
  `ksubpow H`, use an **abbreviation** (`abbrev`); and keep syntax consistent
  in the arguments too.
* As with `price`, prefers syntactically the same operands in growth
  comparisons (e.g. aligning orientation of differences, associativity).
  Some cancellation is automatic (like dominance in a sum), but it
  can struggle with the interaction of growth and exact algebra. Give
  explicit growth comparisons at intermediate steps as needed: e.g.,
  `x ≺ₖ y` in the fourth example above is a strategically useful fact;
  the two subgoals can be solved separately.
* `Reads` is particularly limited since the representative isn't exact
  and cancellation often matters. Also, raw occurrences of `reprK` itself
  don't in general get rewritten (rather, there's an automatic equality
  hint).
* Efficiency: normally similar to `price` itself. As there,
  avoid large calls, especially with many hints or many case splits.
  Cost can be exponential or resource limits can be reached.

Two options for more search (`kgrow +cuts +compare [...]`, either optional):

* `+cuts` strengthens budget facts; e.g., it can use the extremality
  of subpower budgets. Adds pairwise rules between budgets.
* `+compare` is for when some exact arithmetic (say, an exact linear
  dependence of three terms) should imply a growth relation, or vice versa.
  It can help e.g. with growth bounds on differences as in the last example
  above. This is more speculative and potentially expensive. It offers
  case splits comparing **pairs** of operands of growth comparisons; the
  resulting dominance inequalities can interact with the exact arithmetic.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

open Ultra

/-! ## Translating K-arithmetic to real sequences

The parser maps K expressions to real sequences, certifying that these agree
eventually with the outputs of the section `reprK`. We can then view K inequalities
and growth comparisons as the same predicates on real sequences. This includes
pricing (using the thin budget). It is important that `reprK` preserves real
constants and monomials, including their exact representatives.
-/

public section
section
variable [Zoom]

@[expose] def View (a : K) (x : Hy ℝ) : Prop := Ev (reprK a = x)

variable (a b : K) (x y : Hy ℝ)

theorem leaf : View a (reprK a) := Ev.of_forall rfl

theorem ofEq (h : a = b) (g : View b x) : View a x := h ▸ g

private theorem reads (h : View a x) : Reads a x :=
  (reads_reprK a).congr h

theorem real (c : ℝ) : View (K.real c) c := reprK_real _

theorem pi : View K.pi Real.pi := real _

theorem reread : View a x → Ev (reprK a = x) := id

theorem mono (p : ℝ) : View (mon p) (Zoom.eps ^ p) :=
  (reprK_mon p).mono fun h => h.trans (stepR_eq p)

theorem zero : View 0 0 := reprK_zero
theorem one : View 1 1 := reprK_one

theorem nat (n : ℕ) : View n (fun [UIdx] => (n : ℝ)) := reprK_natCast _

theorem int (n : ℤ) : View n (fun [UIdx] => (n : ℝ)) := reprK_intCast _

open OfScientific in
theorem scientific (m : ℕ) (s : Bool) (e : ℕ) :
    View (ofScientific m s e) (ofScientific m s e) := reprK_ofScientific ..

private theorem un {a b : K} {x : Hy ℝ} {f : ℝ → ℝ}
    (h : Ev (reprK b = f (reprK a))) (g : View a x) : View b (f x) :=
  (h.and g).mono fun e => e.1.trans (congrArg _ e.2)

private theorem bin {a b c : K} {x y : Hy ℝ} {f : ℝ → ℝ → ℝ}
    (h : Ev (reprK c = f (reprK a) (reprK b))) (g : View a x) (k : View b y) :
    View c (f x y) :=
  (h.and (Ev.and g k)).mono fun e => e.1.trans (congrArg₂ _ e.2.1 e.2.2)

theorem neg : View a x → View (-a) (-x) := un (reprK_neg a)

theorem inv : View a x → View (a⁻¹) (x⁻¹) := un (reprK_inv a)

theorem pow (n : ℕ) : View a x → View (a^n) (x^n) := un (f := (· ^ n)) (reprK_pow a n)

theorem zpow (n : ℤ) : View a x → View (a^n) (x^n) := un (f := (· ^ n)) (reprK_zpow a n)

theorem smul (r : ℝ) : View a x → View (r • a) (r*x) := un (reprK_real_smul r a)

theorem mag : View a x → View |a| |x| := un (reprK_abs a)

theorem add : View a x → View b y → View (a+b) (x+y) := bin (reprK_add a b)
theorem sub : View a x → View b y → View (a-b) (x-y) := bin (reprK_sub a b)
theorem mul : View a x → View b y → View (a*b) (x*y) := bin (reprK_mul a b)
theorem div : View a x → View b y → View (a/b) (x/y) := bin (reprK_div a b)

theorem maxV : View a x → View b y → View (max a b) (max x y) := bin (reprK_max a b)
theorem minV : View a x → View b y → View (min a b) (min x y) := bin (reprK_min a b)

theorem root : View a x → View a.sqrt (Real.sqrt x) := by
  refine un ?_
  have e := reprK_pow a.sqrt 2
  rw [K.sq_sqrt'] at e
  filter_upwards [reprK_nonneg.mpr a.sqrt_nonneg, e, reprK_max a 0, reprK_zero]
      with i h he hm hz
  exact (sq_eq_sq₀ h (Real.sqrt_nonneg _)).mp (by rw [← he, hm, hz, Real.sq_sqrt'])

private theorem cmp {a b : K} {x y : Hy ℝ} {p : Prop} {r : ℝ → ℝ → Prop}
    (h : Ev (r (reprK a) (reprK b)) ↔ p) (g : View a x) (k : View b y) :
    p ↔ Ev (r x y) :=
  h.symm.trans (Filter.eventually_congr ((Ev.and g k).mono fun e => by rw [e.1, e.2]))

theorem eq : View a x → View b y → (a = b ↔ Ev (x = y)) := cmp reprK_eq
theorem le : View a x → View b y → (a ≤ b ↔ Ev (x ≤ y)) := cmp reprK_le
theorem lt : View a x → View b y → (a < b ↔ Ev (x < y)) := cmp reprK_lt

theorem reads_iff (h : View a x) : Reads a y ↔ y-x ≺[wide] 1 :=
  ⟨fun g => (g.flat_sub_iff (reads _ _ h)).mpr rfl, (reads _ _ h).of_flat⟩

theorem khuge : KHuge a ↔ 0 ≤ a ∧ 1 ≺ₖ a :=
  ⟨fun h => ⟨h.pos.le,(khuge_iff h.pos.le).mp h⟩, fun h => (khuge_iff h.1).mpr h.2⟩

-- Budget equality synthesized from both inequalities.

omit [Zoom] in
theorem budget (b c : Budget) : b = c ↔ b ≤ c ∧ c ≤ b := le_antisymm_iff

variable (z w : KC)

theorem eqC : z = w ↔ (z-w).abs = 0 := (KC.abs_eq_zero.trans sub_eq_zero).symm
theorem zeroC : z = 0 ↔ z.abs = 0 := KC.abs_eq_zero.symm

theorem pC (p : ℝ) : Price p z ↔ Price p z.abs := price_norm_iff.symm
theorem hC (p : ℝ) : High p z ↔ High p z.abs := high_norm_iff.symm
theorem lC (p : ℝ) : Low p z ↔ Low p z.abs := low_norm_iff.symm
theorem eC (p : ℝ) : ExactPrice p z ↔ ExactPrice p z.abs :=
  ⟨fun h => h.norm, fun h => ⟨price_norm_iff.mp h.price, low_norm_iff.mp h.low⟩⟩

omit [Zoom] in
theorem discV (A : Type) [Sub A] [Prices A] (p : ℝ) (o z : A) :
    z ∈ disc p o ↔ High p (z-o) := .rfl

theorem deltaV : a ∈ delta ↔ High 0 a := .rfl

/-! A few extra rules. -/

theorem logSize : KHuge K.logSize := K.real_lt_logSize

theorem floor : a.floor ≤ a ∧ a < a.floor+1 := ⟨K.floor_le a,K.lt_floor_add_one a⟩

theorem sq : KC.normSq z = z.abs ^ 2 := z.sq_abs.symm

theorem absAdd : (z+w).abs ≤ z.abs + w.abs ∧ z.abs ≤ (z+w).abs + w.abs ∧
    w.abs ≤ (z+w).abs + z.abs :=
  ⟨KC.abs_add_le ..,
   by simpa using KC.abs_add_le (z+w) (-w),
   by simpa using KC.abs_add_le (z+w) (-z)⟩

theorem absSub : (z-w).abs ≤ z.abs + w.abs ∧ z.abs ≤ (z-w).abs + w.abs ∧
    w.abs ≤ (z-w).abs + z.abs := by simpa [sub_eq_add_neg] using absAdd z (-w)

theorem absZpow (n : ℤ) : (z^n).abs = z.abs ^ n := by
  cases n with
  | ofNat n => simp only [Int.ofNat_eq_natCast, zpow_natCast, KC.abs_pow]
  | negSucc n => simp only [zpow_negSucc, KC.abs_inv, KC.abs_pow]

theorem absSMul : (a • z).abs = |a| * z.abs := by
  rw [KC.smul_def, KC.abs_mul, KC.abs_ofK]

theorem absNat (n : ℕ) : (n:KC).abs = |(n:K)| := by rw [← KC.abs_ofK, KC.ofK_natCast]
theorem absInt (n : ℤ) : (n:KC).abs = |(n:K)| := by rw [← KC.abs_ofK, KC.ofK_intCast]

open OfScientific in
theorem absSci (m : ℕ) (s : Bool) (e : ℕ) :
    (ofScientific m s e : KC).abs = |(ofScientific m s e : K)| := by
  rw [← KC.abs_ofK]
  congr 1
  simpa only [Rat.cast_ofScientific] using
    (KC.ofK_ratCast (q := ofScientific m s e)).symm

end

/-! ## Heuristics for the budgets in the problem

For a level-zero polynomial budget, its defining sequence (if huge)
fits the budget; for a subpower budget that sequence itself beats the
budget. These are the `...Facts` below. The solver can also try `...Cut`
facts saying that the polynomial budget is minimal or subpower budget
maximal subject to that comparison, among all the budgets in the problem.
This doesn't fully characterize what's possible, e.g. doesn't tell the solver
that a nontrivial polynomial budget can't equal a subpower budget. -/

section

open Ultra.Budget (base poly subpow)
variable (x : Hy ℝ) (b : Budget)

theorem huge : Huge 0 x ↔ Ev (0 ≤ x) ∧ 1 ≺ x := by
  constructor
  · intro h
    exact ⟨h.pos.mono le_of_lt,h.one_strict.strict⟩
  · rintro ⟨h,g⟩ y hy
    obtain ⟨c,e⟩ := std_zero_iff.mp hy
    have n : ¬ Ev (|x| ≤ c) := fun k => g (bound_one_iff.mpr ⟨c,k⟩)
    filter_upwards [ev_not.mpr n,h,e] with i n h e
    rw [abs_of_nonneg h] at n
    exact lt_of_eq_of_lt e (lt_of_not_ge n)

private theorem powers : b.StdPowers 0 := by
  intro d hd x hx
  obtain ⟨n,e⟩ := std_zero_iff.mp hd
  have h := hx.pow n
  simp only [one_pow] at h
  exact .trans (.of_ev_eq (e.mono fun e => by rw [e])) h

private theorem nb (h : ¬ Huge 0 x) : poly 0 x ≤ b :=
  Budget.poly_le_of_not_huge h (powers _)

theorem above (h : Huge 0 x) : ¬ subpow 0 x ≤ base :=
  fun e => h.log.one_strict.strict (Budget.bound_base.mp (h.log_subpow.mono e))

open Classical in
theorem polyFacts :
    (Huge 0 x ∧ x ≲[poly 0 x] 1) ∨ (¬Huge 0 x ∧ poly 0 x ≤ base) :=
  if h : Huge 0 x then .inl ⟨h,h.same_poly.1⟩ else .inr ⟨h,nb _ _ h⟩

theorem subFacts :
    (Ev (0 ≤ x) ∧ 1 ≺[subpow 0 x] x ∧ ¬subpow 0 x ≤ base) ∨
    (¬Huge 0 x ∧ subpow 0 x ≤ base) := by
  by_cases h : Huge 0 x
  · exact .inl ⟨h.pos.mono le_of_lt,h.one_strict,above x h⟩
  exact .inr ⟨h,(Budget.subpow_le_poly ..).trans (nb _ _ h)⟩

theorem polyCut : poly 0 x ≤ b ∨ 1 ≺[b] x := by
  by_cases h : Huge 0 x
  · rw [h.poly_le_iff (powers b)]
    exact Classical.em _
  exact .inl (nb _ _ h)

theorem subCut : b ≤ subpow 0 x ∨ x ≲[b] 1 ∨ ¬Huge 0 x := by
  by_cases h : Huge 0 x
  · rw [h.le_subpow_iff (powers b)]
    exact (Classical.em _).symm.imp_right Or.inl
  exact .inr (.inr h)

end

section
variable [Zoom]

theorem zoomThin : ¬ thin ≤ Budget.base := above _ Zoom.huge
theorem zoomWide : ¬ wide ≤ thin := Zoom.huge.subpow_lt_poly.not_ge

theorem logThin : K.logSize ≲ₖ[thin] 1 := by
  simpa only [mon_zero] using price_iff_kbound.mp ExactPrice.logSize.price

open Ultra.Grow Ultra.Auction

-- When reasoning near wide, also give moderation bounds for parsed terms.

theorem moderation (b : Budget) (eb : b = wide) (a : K) (x u : Seq)
    (h : View a @x) (e : Read.Rep Read.cR x u) :
    NZ u → Read.AtMost b Grow.one u ∧ Read.AtMost b u Grow.one := by
  subst b
  change x = u at e
  subst u
  intro nz
  have g : a ≠ 0 := by
    intro e
    rw [e] at h
    obtain ⟨_,⟨hx,hz⟩,hn⟩ := ((Ev.and h reprK_zero).and nz).exists_point
    exact hn (hx.symm.trans hz)
  have t := (ksame_raw h reprK_one).mp (ksame_wide g)
  exact ⟨t.2,t.1⟩

omit [Zoom] in
theorem compareBase (x y : Seq) :
    Read.AtMost Budget.base x y ∨ Read.Below Budget.base y x :=
  Classical.em _

end

end

meta section

open Lean Meta
open Ultra.Grow Ultra.Auction

initialize registerTraceClass `OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow

structure KView where
  raw : Expr
  proof : Expr
  deriving Inhabited

/-- Solver preprocessing state. `views` is keyed by zoom and expression
(and `seen` stores first occurrences in order). `translated` is keyed by
proposition and polarity. While translating we enqueue additional facts as
hints; these get processed after the input. -/
structure Info where
  views : PersistentHashMap (Expr × Expr) KView := {}
  seen : Array (Expr × Expr) := #[]
  translated : PersistentHashMap (Expr × Bool) Expr := {}
  hints : Array Expr := #[]

abbrev M := StateRefT Info Build.M

def expect (x y : Expr) : M Unit := do
  unless ← fitsDefEq x y do
    throwError "kgrow: instance mismatch: {x} with {y}"

/-- Lemma application. Check argument types (e.g. to catch unconventional instances). -/
def usingLemma (n : Name) (args : Array Expr) : M Expr := do
  let mut ty := (← getConstInfo n).type
  for i in [:args.size] do
    let dom := ty.bindingDomain!.instantiateRevRange 0 i args
    expect dom (← inferType args[i]!)
    ty := ty.bindingBody!
  return call n args

def suggest (n : Name) (args : Array Expr) : M Unit := do
  let h ← usingLemma n args
  modify fun s => { s with hints := s.hints.push h }

partial def head (e : Expr) : M Expr := withIncRecDepth do
  let e := Build.head e
  if let some x ← Build.reduce? e then head x else return e

def isK (a : Expr) : Bool := a.isAppOfArity ``K 1
def isC (a : Expr) : Bool := a.isAppOfArity ``KC 1

/-! ### Reification of K -/

partial def view (z a : Expr) : M KView := withIncRecDepth do
  let a ← head a
  if let some v := (← get).views.find? (z,a) then return v
  checkSystem "kgrow"
  expect (← inferType a) (call ``K #[z])
  let p ← process z a
  let t ← inferType p -- View
  expect a (t.getArg! 1)
  let v := ⟨t.appArg!, p⟩
  modify fun s => {s with views := s.views.insert (z,a) v, seen := s.seen.push (z,a)}
  return v
where
  rewriteV (z a : Expr) (n : Name) (args : Array Expr) : M Expr := do
    let e ← usingLemma n (#[z] ++ args)
    let b := (← inferType e).appArg!
    let v ← view z b
    usingLemma ``ofEq #[z,a,b,v.raw,e,v.proof]

  process (z a : Expr) : M Expr := do
    let mk (n : Name) (args : Array Expr) := usingLemma n (#[z] ++ args)
    let unary (n : Name) (x : Expr) (extra : Array Expr) : M Expr := do
      let v ← view z x
      mk n (#[x,v.raw] ++ extra ++ #[v.proof])
    let binary (n : Name) (x y : Expr) : M Expr := do
      let v ← view z x
      let w ← view z y
      mk n #[x,y,v.raw,w.raw,v.proof,w.proof]

    match_expr (meta := false) a with
    | mon _ p => return ← mk ``mono #[p]
    | K.pi _ =>
      suggest ``Real.pi_pos #[]
      suggest ``Real.two_le_pi #[]
      suggest ``Real.pi_le_four #[]
      return ← mk ``pi #[]
    | DFunLike.coe _ _ _ _ f x =>
      if (← head f).isAppOfArity ``K.real 1 then return ← mk ``real #[x]
    | OfNat.ofNat _ n _ =>
      if let some k := n.rawNatLit? then
        if k == 0 then return ← mk ``zero #[]
        if k == 1 then return ← mk ``one #[]
        return ← mk ``nat #[n]
    | Nat.cast _ _ n => return ← mk ``nat #[n]
    | Int.cast _ _ n => return ← mk ``int #[n]
    | OfScientific.ofScientific _ _ m s e => return ← mk ``scientific #[m,s,e]
    | HAdd.hAdd α β _ _ x y =>
      if isK α && isK β then return ← binary ``add x y
    | HSub.hSub α β _ _ x y =>
      if isK α && isK β then return ← binary ``sub x y
    | HMul.hMul α β _ _ x y =>
      if isK α && isK β then return ← binary ``mul x y
    | HDiv.hDiv α β _ _ x y =>
      if isK α && isK β then return ← binary ``div x y
    | Neg.neg _ _ x => return ← unary ``neg x #[]
    | Inv.inv _ _ x => return ← unary ``inv x #[]
    | Max.max _ _ x y => return ← binary ``maxV x y
    | Min.min _ _ x y => return ← binary ``minV x y
    | HPow.hPow α β _ _ x y =>
      if isK α then
        if β.isConstOf ``Nat then return ← unary ``pow x #[y]
        if β.isConstOf ``Int then return ← unary ``zpow x #[y]
    | HSMul.hSMul α β _ _ x y =>
      if isK β then
        if isK α then return ← binary ``mul x y
        if α.isConstOf ``Real then return ← unary ``smul y #[x]
    | _root_.abs _ _ _ x => return ← unary ``mag x #[]
    | K.sqrt _ x => return ← unary ``root x #[]
    | KC.normSq _ x => return ← rewriteV z a ``sq #[x]
    | KC.abs _ x => return ← complex z a (← head x)
    | KC.re _ x => suggest ``KC.abs_re_le_abs #[z,x]
    | KC.im _ x => suggest ``KC.abs_im_le_abs #[z,x]
    | K.sin _ x => suggest ``K.abs_sin_le_one #[z,x]
    | K.cos _ x => suggest ``K.abs_cos_le_one #[z,x]
    | K.floor _ x => suggest ``floor #[z,x]
    | K.logSize _ =>
      suggest ``logSize #[z]
      suggest ``logThin #[z]
    | _ => pure ()
    mk ``leaf #[a]

  -- Use the arithmetic of KC.abs (reducing back to K), rather than
  -- generating real and imaginary parts for every subexpression.
  complex (z a e : Expr) : M Expr := do
    let via := rewriteV z a
    match_expr (meta := false) e with
    | KC.ofK _ x => return ← via ``KC.abs_ofK #[x]
    | KC.phase _ x => return ← via ``KC.abs_phase #[x]
    | KC.wave _ x => return ← via ``KC.abs_wave #[x]
    | KC.I _ => return ← via ``KC.abs_I #[]
    | Neg.neg _ _ x => return ← via ``KC.abs_neg #[x]
    | DFunLike.coe _ _ _ _ f x =>
      let f ← head f
      if f.isAppOf ``KC.complex then return ← via ``KC.abs_complex #[x]
      if f.isAppOf ``starRingEnd then return ← via ``KC.abs_conj #[x]
    | Star.star _ _ x => return ← via ``KC.abs_conj #[x]
    | OfNat.ofNat _ n _ =>
      if let some k := n.rawNatLit? then
        if k == 0 then return ← via ``KC.abs_zero #[]
        if k == 1 then return ← via ``KC.abs_one #[]
        return ← via ``absNat #[n]
    | Nat.cast _ _ n => return ← via ``absNat #[n]
    | Int.cast _ _ n => return ← via ``absInt #[n]
    | OfScientific.ofScientific _ _ m s d => return ← via ``absSci #[m,s,d]
    | HMul.hMul α β _ _ x y =>
      if isC α && isC β then return ← via ``KC.abs_mul #[x,y]
    | HDiv.hDiv α β _ _ x y =>
      if isC α && isC β then return ← via ``KC.abs_div #[x,y]
    | Inv.inv _ _ x => return ← via ``KC.abs_inv #[x]
    | HPow.hPow α β _ _ x y =>
      if isC α then
        if β.isConstOf ``Nat then return ← via ``KC.abs_pow #[x,y]
        if β.isConstOf ``Int then return ← via ``absZpow #[x,y]
    | HSMul.hSMul α β _ _ x y =>
      if isK α && isC β then return ← via ``absSMul #[x,y]
      if isC α && isC β then return ← via ``KC.abs_mul #[x,y]
    | HAdd.hAdd α β _ _ x y =>
      if isC α && isC β then suggest ``absAdd #[z,x,y]
    | HSub.hSub α β _ _ x y =>
      if isC α && isC β then suggest ``absSub #[z,x,y]
    | _ => pure ()
    suggest ``KC.abs_nonneg #[z,e]
    usingLemma ``leaf #[z,a]

/-! ### Translating propositions

`translate p negative` returns the same type of map as `Auction.Build.transform`:
take a proof of p (of its negation when negative), return a proof in solver syntax.
-/

def numeral? (x : Expr) : Option Nat :=
  let x := Build.head x
  if x.isAppOfArity ``OfNat.ofNat 3 then (x.getArg! 1).rawNatLit? else x.rawNatLit?

partial def translate (p : Expr) (negative : Bool) : M Expr := withIncRecDepth do
  let p ← head p
  if let some f := (← get).translated.find? (p,negative) then return f
  checkSystem "kgrow"
  let f ← process p negative
  expect (if negative then mkNot p else p) (← inferType f).bindingDomain!
  modify fun s => { s with translated := s.translated.insert (p,negative) f }
  return f
where
  process (p : Expr) (negative : Bool) : M Expr := do
    let fallback : M Expr := Build.transform p negative
    let via (n : Name) (args : Array Expr) : M Expr := do
      let e ← usingLemma n args
      let f ← translate (← inferType e).appArg! negative
      Build.pre negative e f
    let pair (n m : Name) (x y : Expr) : M Expr := do
      let f ← translate x negative
      let g ← translate y negative
      return call (if negative then m else n) #[x,y,← Build.result f, ← Build.result g,f,g]
    let compareK (n : Name) (z : Expr) (args : Array Expr) (x y : Expr) : M Expr := do
      let v ← view z x
      let w ← view z y
      via n (#[z] ++ args ++ #[x,y,v.raw,w.raw,v.proof,w.proof])
    let order (n : Name) (α x y : Expr) : M Expr := do
      let ty ← head α
      if isK ty then compareK n ty.appArg! #[] x y else fallback
    let cost (m n : Name) (α r x : Expr) : M Expr := do
      let ty ← head α
      if isK ty then via m #[ty.appArg!,x,r]
      else if isC ty then via n #[ty.appArg!,x,r]
      else throwError "kgrow: expected price on K or KC"
    let readsK (α x y : Expr) : M Expr := do
      let ty ← head α
      unless isK ty do throwError "kgrow: expected Reads on K"
      let z := ty.appArg!
      let v ← view z x
      via ``reads_iff #[z,x,v.raw,y,v.proof]
    match_expr (meta := false) p with
    | Not x =>
      let f ← translate x (!negative)
      if negative then return call ``notNot #[x,← Build.result f,f] else return f
    | And x y => pair ``andMap ``andNot x y
    | Or x y => pair ``orMap ``orNot x y
    | Iff x y => via ``Read.equiv #[x,y]
    | Eq α x y =>
      let ty ← head α
      if isK ty then compareK ``eq ty.appArg! #[] x y
      else if isC ty then
        if numeral? y == some 0 then via ``zeroC #[ty.appArg!,x]
        else via ``eqC #[ty.appArg!,x,y]
      else if ty.isConstOf ``Budget then via ``budget #[x,y]
      else fallback
    | Ne α x y =>
      let u := [← getLevel α]
      translate (mkNot (mkApp3 (mkConst ``Eq u) α x y)) negative
    | LE.le α _ x y => order ``le α x y
    | GE.ge α _ x y => order ``le α y x
    | LT.lt α _ x y => order ``lt α x y
    | GT.gt α _ x y => order ``lt α y x
    | KBound z b x y => compareK ``kbound_raw z #[b] x y
    | KStrict z b x y => compareK ``kstrict_raw z #[b] x y
    | KSame z b x y => compareK ``ksame_raw z #[b] x y
    | KLittle z b x y => compareK ``klittle_raw z #[b] x y
    | KHuge z x => via ``khuge #[z,x]
    | Huge k x =>
      if numeral? k == some 0 then via ``huge #[x]
      else throwError "kgrow: expected Huge at level 0"
    | Price α _ r x => cost ``price_iff_kbound ``pC α r x
    | Prices.price α _ r x => cost ``price_iff_kbound ``pC α r x
    | High α _ r x => cost ``high_iff_kstrict ``hC α r x
    | Low α _ r x => cost ``low_iff_kbound ``lC α r x
    | ExactPrice α _ r x => cost ``exactPrice_iff_ksame ``eC α r x
    | Membership.mem _ _ _ s x =>
      match_expr (meta := false) ← head s with
      | disc α i j r o => via ``discV #[α,i,j,r,o,x]
      | delta z => via ``deltaV #[z,x]
      | _ => fallback
    | Reads α _ _ x y => readsK α x y
    | Reps.Reads α _ _ x y => readsK α x y
    | _ =>
      if ← Build.isArrow p then via ``Read.imply #[p.bindingDomain!, p.bindingBody!]
      else fallback

def input (p h : Expr) (negative : Bool) (priority := 0) : M Unit := do
  let f ← translate p negative
  Build.push (← Build.result f) (mkApp f h) priority

def hint (h : Expr) (priority := 0) : M Unit := do
  let h ← instantiateMVars h
  let t ← instantiateMVars (← inferType h)
  unless ← isProp t do throwError "kgrow: expected proof, not {h}"
  input t h false priority

/-! ### Filling in facts about scales and representatives -/

structure Scale where
  poly : Bool
  raw : Expr

def scale? (b : Expr) : M (Option Scale) := do
  let mk (poly : Bool) (k x : Expr) : M (Option Scale) := do
    if numeral? k == some 0 then return some ⟨poly,x⟩
    return none
  match_expr (meta := false) ← head b with
  | Budget.poly k x => mk true k x
  | Budget.subpow k x => mk false k x
  | _ => return none

/-- If a term under `UIdx` is an application at that index. -/
def asHy? (e : Expr) : Option Expr :=
  if e.isApp && Build.head e.appArg! == .bvar 0 && !e.appFn!.hasLooseBVars then
    some e.appFn!
  else none

def Scale.source? (s : Scale) : Option Expr :=
  asHy? (Build.head (mkApp s.raw (.bvar 0)))

def Scale.zoom? (s : Scale) : Option Expr := do
  let x ← s.source?
  guard (x.isAppOfArity ``Zoom.big 1)
  return x.appArg!

def budgetFacts (s : Scale) : M Unit := do
  -- MenuPrice handles the ambient zoom, including its defining inequalities
  -- for thin and wide when epsilon occurs.
  if let some z := s.zoom? then
    suggest (if s.poly then ``zoomWide else ``zoomThin) #[z]
    return
  suggest (if s.poly then ``polyFacts else ``subFacts) #[s.raw]
  if !s.poly then
    if let some x := s.source? then
      if x.isAppOfArity ``reprK 2 then suggest ``ksubpow_le_thin x.getAppArgs

def cut (s : Scale) (b : Expr) : M Unit :=
  if b.isConstOf ``Budget.base then pure ()
  else suggest (if s.poly then ``polyCut else ``subCut) #[s.raw,b]

/-- Inspect raw (price) atoms as well, e.g. when `reprK` occurs as a scale.
Supply an equality with the reified sequence as a hint. -/
def token (t : Auction.Token) : M Unit := do
  if let some e := asHy? t.body then
    match_expr (meta := false) e with
    | reprK z x =>
      let v ← view z x
      unless Build.head (mkApp v.raw (.bvar 0)) == t.body do
        suggest ``reread #[z,x,v.raw,v.proof]
    | rep α _ _ _ =>
      if isK (← head α) then suggest ``Reads.rep e.getAppArgs
    | _ => return

def moderate : M Unit := do
  for (z,x) in (← get).seen do
    let v ← view z x
    let u ← Build.operand v.raw
    let b ← Build.budget (call ``wide #[z])
    Build.rule ``moderation #[z,b, ← mkEqRefl b, x,v.raw,u.term,v.proof,u.proof]
  Build.hooks

def saturate (cuts : Bool) : M Unit := do
  let mut budgets : Array (Expr × Option Scale) := #[]
  let mut i := 0
  let mut j := 0
  let mut hasWide := false
  repeat
    checkSystem "kgrow preprocessing"
    if budgets.size + i + j > 2000 then throwError "kgrow: too many terms"
    if let some b := (← getThe Problem).budgets[budgets.size]? then
      let s ← scale? b
      if let some s := s then
        budgetFacts s
        if s.poly && s.zoom?.isSome then hasWide := true
      if cuts then
        for (b',s') in budgets do
          if let some s := s then cut s b'
          if let some s' := s' then cut s' b
      budgets := budgets.push (b,s)
    else if let some h := (← get).hints[i]? then
      hint h 3
      i := i+1
    else if let some t := (← getThe Problem).tokens[j]? then
      token t
      j := j+1
    else if !(← getThe Problem).jobs.isEmpty then
      Build.hooks
    else break
  if hasWide then moderate

/-- Collect both operands of all budget comparisons for an optional heuristic.
Traverses the conclusions of the translated input rules. -/
def arguments (rules : Array Rule) : Array Expr := Id.run do
  let mut todo := #[]
  for r in rules do
    if r.priority == 0 then todo := todo.push r.type
  let mut seen : Std.HashSet Expr := {}
  let mut out := #[]
  repeat
    let some p := todo.back? | break
    todo := todo.pop
    if seen.contains p then continue
    seen := seen.insert p
    if p.isForall then
      todo := todo.push p.bindingBody!
    else if p.isAppOfArity ``And 2 || p.isAppOfArity ``Or 2 then
      todo := (todo.push p.appArg!).push p.appFn!.appArg!
    else if p.isAppOfArity ``Read.AtMost 3 || p.isAppOfArity ``Read.Below 3 then
      for x in #[p.appFn!.appArg!,p.appArg!] do
        unless x.hasLooseBVars || out.contains x do out := out.push x
  return out

def compareArguments : M Unit := do
  for r in (← getThe Problem).rules do
    if r.priority == 0 then trace[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow] "input {r.type}"
  let xs := arguments (← getThe Problem).rules
  trace[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow] "compare {xs}"
  if xs.size > 30 then throwError "kgrow +compare: too many operands"
  for x in xs do
    for y in xs do
      if x != y then Build.rule ``compareBase #[x,y] 1

def start (p h : Expr) (hs : Array Expr) (cuts compare : Bool) : M Unit := do
  Build.register (mkConst ``Grow.nil)
  Build.register (mkConst ``Grow.one)
  input p h true
  for x in hs do hint x
  if compare then compareArguments
  saturate cuts

public def prove (p : Expr) (hs : Array Expr) (cuts := false) (compare := false) : MetaM Expr := do
  trace[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow] "cuts {cuts} compare {compare}"
  let p ← instantiateMVars p
  unless ← isProp p do throwError "kgrow: expected proposition"
  withLocalDeclD `hn (mkNot p) fun h => withNewMCtxDepth do
    let opts := Ext.menuPriceOptions
    let ((_,s),q) ← ((start p h hs cuts compare).run {}).run {settings := opts.toSettings}
    trace[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow] "{s.hints.size} hints, {s.seen.size} terms, {q.rules.size} rules"
    let pf ← opts.backend q
    return call ``Classical.byContradiction #[p,← mkLambdaFVars #[h] pf]

open Lean.Elab Lean.Elab.Tactic

public section

/-- Growth-rate arithmetic on K via the section and price solver.
See module `KGrow`. -/
scoped syntax &"kgrow" (atomic("+" &"cuts"))? ("+" &"compare")? "[" term,* "]" : tactic

elab_rules : tactic
| `(tactic| kgrow $[+ cuts%$cuts]? $[+ compare%$compare]? [$hs,*]) =>
  closeMainGoalUsing `kgrow fun p _ => do
    let hs ← hs.getElems.mapM fun h => elabTerm h none
    prove p hs cuts.isSome compare.isSome

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow
